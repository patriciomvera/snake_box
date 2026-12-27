import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s36840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 9297915701458217795608) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592305) (lf 693635709898276884) (lf 4362592305) (lf 4362592305)) (node (lf 1639378441399517228) (lf 9445624755439914237964) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9740205143286557491204) (lf 3342701) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772115117) (lf 1134992876326617116) (lf 15772115117) (lf 15772115117)) (node (lf 7449731087) (lf 1112511165563125808) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 8707556838504631844884) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525703317) (lf 1026927927893983260) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460909) (lf 864785692898099244) (lf 12953460909) (lf 12953460909)) (node (lf 6376087579) (lf 17181892736) (lf 6376087579) (lf 6376087579)) (node (lf 16980599021) (lf 107762474844186) (lf 16980599021) (lf 16980599021))) (node (node (lf 6241361933) (lf 1026927929907249210) (lf 6241361933) (lf 6241361933)) (node (lf 16711622837) (lf 138546787385416) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 8707754990291166740488) (lf 15504023779) (lf 15504023779)) (node (lf 3326217) (lf 108863462883376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3375433) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 1116976278525444120) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 12013699092) (lf 1614019) (lf 1614019)) (node (lf 61029808201775) (lf 6493920524759159963662) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218149) (lf 8412580075608140677150) (lf 15906218149) (lf 15906218149)) (node (lf 64327672045589) (lf 13154312260) (lf 64327672045589) (lf 64327672045589)) (node (lf 991351) (lf 8707655917696434176020) (lf 991351) (lf 991351))) (node (node (lf 10268893319) (lf 1144021518340046878) (lf 10268893319) (lf 10268893319)) (node (lf 64325255864341) (lf 9372062976718496792620) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057749) (lf 7231763262812585050120) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138711701987074490430) (lf 8707863086577828479002) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6375596059) (lf 6443040835) (lf 6375596059) (lf 6375596059)) (node (lf 12819325083) (lf 806221308240166920) (lf 12819325083) (lf 12819325083)) (node (lf 130307497681061) (lf 9445795890026731372552) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195157) (lf 8781541999571487998020) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 7895963154052764991516) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 891797396601225242) (lf 56630687899719) (lf 56630687899719)) (node (lf 2105581) (lf 8191093037137563779086) (lf 2105581) (lf 2105581))) (node (node (lf 1450127) (lf 3309953) (lf 1450127) (lf 1450127)) (node (lf 61027123585039) (lf 9297942731852075089960) (lf 61027123585039) (lf 61027123585039)) (node (lf 134705007206597) (lf 1112518863621029958) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 8707854076080038838292) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 963877534184423468) (lf 101715094446217) (lf 101715094446217)) (node (lf 516135) (lf 9150449850652492824628) (lf 516135) (lf 516135)) (node (lf 1135028616763703452) (lf 6493947543058389352456) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023808609) (lf 8117450188125295378468) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 999903581552459926) (lf 1135024766928781398) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980123821) (lf 990890333439754248) (lf 16980123821) (lf 16980123821)) (node (lf 13208400238163494748198) (lf 7305604284502109274124) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244321) (lf 9445804930211334963268) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1543626759) (lf 3342691) (lf 1543626759) (lf 1543626759)) (node (lf 10920724715757726105608) (lf 7822257242551085383708) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 745551) (lf 999889283538378788) (lf 745551) (lf 745551)) (node (lf 2056439) (lf 8781641049076476379150) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 107212585041944) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 1035920280117837864) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868629) (lf 14898937907) (lf 16711868629) (lf 16711868629)) (node (lf 16846250171) (lf 8117306067439661121562) (lf 16846250171) (lf 16846250171))) (node (node (lf 120409073885339) (lf 1135014320159031342) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023575) (lf 105559559307328) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 9445471630853560107016) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249050873) (lf 122056797306916) (lf 17249050873) (lf 17249050873))) (node (node (lf 1297089473536049176) (lf 1144052856904466556) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4228341791) (lf 990890333708189708) (lf 4228341791) (lf 4228341791)) (node (lf 13355992209000642732130) (lf 8117360102938608271372) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3244337) (lf 122060555403356) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 783709904489005080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8657575985) (lf 738671710735466516) (lf 8657575985) (lf 8657575985)) (node (lf 16980484331) (lf 8781641047976964751372) (lf 16980484331) (lf 16980484331))) (node (node (lf 10268778631) (lf 3309935) (lf 10268778631) (lf 10268778631)) (node (lf 128655344124076) (lf 9372062967922403770396) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698586323) (lf 16577331248) (lf 14698586323) (lf 14698586323)) (node (lf 7852433461) (lf 7231862348601457147924) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641530511650192507012) (lf 1144021518205829148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450153) (lf 1144008871808401452) (lf 1450153) (lf 1450153)) (node (lf 14832853147) (lf 6051162634893771505672) (lf 14832853147) (lf 14832853147)) (node (lf 141304224653533) (lf 8117459189826991996954) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230805) (lf 107215269199936) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416524441) (lf 1144050653250650184) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 120955406614536) (lf 15504007331) (lf 15504007331)) (node (lf 3260685) (lf 120958090969136) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 9298275989428408090648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 1112518860265586708) (lf 1613893) (lf 1613893)) (node (lf 13503584176538181550126) (lf 8707529813608332689422) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9961448981879698046982) (lf 3187075) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879686309) (lf 1116979577060327454) (lf 11879686309) (lf 11879686309)) (node (lf 12544308434414017740820) (lf 1153029265337278532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2040055) (lf 8191237155624174780436) (lf 2040055) (lf 2040055))) (node (node (lf 10671546503) (lf 878307491728326696) (lf 10671546503) (lf 10671546503)) (node (lf 11363716797751741530132) (lf 95663954657326) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839492374438441861204) (lf 9445372551661757775880) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358756543) (lf 130852219371546) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375596047) (lf 138551552344136) (lf 6375596047) (lf 6375596047)) (node (lf 12953542813) (lf 666607519627640840) (lf 12953542813) (lf 12953542813)) (node (lf 130307497435301) (lf 6051198665889813790732) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326229) (lf 8707854102468317904964) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 9371702679952213475356) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 999883785980239898) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140753462198448) (lf 96766553096206) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 96766553849992) (lf 107215269134347) (lf 96766553849992) (lf 96766553849992)) (node (lf 11879702671) (lf 8412580081105698816040) (lf 11879702671) (lf 11879702671)) (node (lf 1761367) (lf 1153030364848906310) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8707863083279293595668) (lf 8389615707) (lf 8389615707))) (node (node (lf 828746454143238280) (lf 1116999921515298860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564857) (lf 1035926877187604532) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 8191047997842755108872) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590849) (lf 8781532974780047196196) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 4362330141) (lf 136352529055840) (lf 4362330141) (lf 4362330141)) (node (lf 16980025501) (lf 999897532694511624) (lf 16980025501) (lf 16980025501)) (node (lf 131407143297191) (lf 8707556834106585333772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457315) (lf 8781641079862801956934) (lf 3457315) (lf 3457315)))) (node (node (node (lf 11208302727) (lf 3359079) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 864776896805077020) (lf 92919941079177) (lf 92919941079177)) (node (lf 876611) (lf 12013830180) (lf 876611) (lf 876611)) (node (lf 2056419) (lf 9445732842930482954254) (lf 2056419) (lf 2056419))) (node (node (lf 46732801122323) (lf 1135014318682636312) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369129474381430828) (lf 9298185926231953539112) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16644751572) (lf 1062971569863491678) (lf 16644751572) (lf 16644751572)) (node (lf 70926889607261) (lf 8781388854094412939290) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 981886983952629915) (lf 107214463893556) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639465) (lf 1026926274868412480) (lf 3825639465) (lf 3825639465)) (node (lf 139652943757470) (lf 8191147077034557440008) (lf 139652943757470) (lf 139652943757470)) (node (lf 1157564759124410560) (lf 130852890460196) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 6644080675) (lf 6862891440528599253016) (lf 6644080675) (lf 6644080675)) (node (lf 8523341855) (lf 1152998479011143692) (lf 8523341855) (lf 8523341855)) (node (lf 1941739) (lf 7305793435686459179020) (lf 1941739) (lf 1941739)) (node (lf 3391797) (lf 140752253354076) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 9150395792063801491480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559289) (lf 882803943187972116) (lf 17248559289) (lf 17248559289)) (node (lf 15906676909) (lf 8781650055176219508748) (lf 15906676909) (lf 15906676909))) (node (node (lf 756688309476966532) (lf 3391859) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 774706003769131038) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 990899676335603763) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 8707601874500905631764) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822230220957683957892) (lf 107212987498526) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 483379) (lf 1026915279752134700) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 8190984947447971807240) (lf 14698569883) (lf 14698569883)) (node (lf 16980549853) (lf 8781541976481743814682) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537312397) (lf 1026927930309902400) (lf 10537312397) (lf 10537312397)) (node (lf 1531963) (lf 1144040757645852768) (lf 1531963) (lf 1531963)) (node (lf 59930162520101) (lf 122054918258696) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211535) (lf 8707863098672456384560) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 2751782947) (lf 6862900449926877265948) (lf 2751782947) (lf 2751782947)) (node (lf 11953940565910645915652) (lf 738675004706947098) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911023) (lf 6493947546356924235790) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906218125) (lf 9372062969021915398174) (lf 15906218125) (lf 15906218125)) (node (lf 121510330785989) (lf 1112510067527876678) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 9445615752638705991700) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1026927928699289640) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 1135002771931267118) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441811996) (lf 7231790284410349322248) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445881521099734106302) (lf 9445804907121590779930) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218076311) (lf 1026937276360065108) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980074677) (lf 792708304630841352) (lf 16980074677) (lf 16980074677)) (node (lf 1062975421309026468) (lf 8191020978444014092300) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162395) (lf 8707863109667572662340) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 7822194192156302082076) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661100425350) (lf 1153057304628690970) (lf 117661100425350) (lf 117661100425350)) (node (lf 1007667) (lf 8781532962685419290638) (lf 1007667) (lf 1007667))) (node (node (lf 5570207763) (lf 878296495538143256) (lf 5570207763) (lf 5570207763)) (node (lf 12819226767) (lf 9371810772940340330536) (lf 12819226767) (lf 12819226767)) (node (lf 14967038163) (lf 14764925020) (lf 14967038163) (lf 14967038163)) (node (lf 8255266875) (lf 130851816718356) (lf 8255266875) (lf 8255266875))) (node (node (lf 85231410240267290920763402) (lf 878307492130979886) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564851) (lf 9298276004821570879540) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 9445426594857286320136) (lf 69825364418591) (lf 69825364418591)) (node (lf 14167680482238152835136) (lf 108862657576996) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 6510092319) (lf 1117018065000661092) (lf 6510092319) (lf 6510092319)) (node (lf 1135012671697354908) (lf 12013600776) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1108016365720617126) (lf 7231862344203410636812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309863) (lf 8781650087062056714310) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3506535) (lf 13355835527) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 85768350007324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925315) (lf 1062939679999754276) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 9445795893325266255886) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 878297595318222876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 9372062974519473537064) (lf 106114751783081) (lf 106114751783081)) (node (lf 16644735128) (lf 15838576691) (lf 16644735128) (lf 16644735128)) (node (lf 14020102025499227619436) (lf 8117360110635189665818) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1946378261) (lf 1026927929504596020) (lf 1946378261) (lf 1946378261)) (node (lf 4362543129) (lf 1144019866924875840) (lf 4362543129) (lf 4362543129)) (node (lf 8657838175) (lf 8117450172732132589576) (lf 8657838175) (lf 8657838175)) (node (lf 3252619) (lf 7305793455477668479024) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 9297861658262689251352) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 882783600276701198) (lf 17114341567) (lf 17114341567)) (node (lf 1925347) (lf 8707745985290935238668) (lf 1925347) (lf 1925347)) (node (lf 3522869) (lf 129757271130206) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 864774697781821464) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 891794098066341908) (lf 565315) (lf 565315)) (node (lf 69826438324327) (lf 140746884644876) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 11879686309) (lf 837756398552432670) (lf 11879686309) (lf 11879686309)) (node (lf 51132995624981) (lf 999906877402497092) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547861) (lf 7305703368091958116372) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838675991) (lf 107212987695134) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 9150611975841031946284) (lf 1532083) (lf 1532083)) (node (lf 53332555817045) (lf 9445363544462503018504) (lf 53332555817045) (lf 53332555817045)) (node (lf 70927023726687) (lf 8707854079378573721626) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 990878240020267148) (lf 1144021520621748288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325083) (lf 9372081032898448162936) (lf 12819325083) (lf 12819325083)) (node (lf 64328208785445) (lf 129751499767816) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326223) (lf 8117459212916736180292) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 6346436651858344083484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 882803943590625306) (lf 125357547602052) (lf 125357547602052)) (node (lf 1144045712696983726) (lf 8781343811501069385742) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722761) (lf 3383707) (lf 9597722761) (lf 9597722761)) (node (lf 34637904994319) (lf 9150359772062875484200) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832803989) (lf 13289021510) (lf 14832803989) (lf 14832803989)) (node (lf 1693423836756623416) (lf 8781541973183208931348) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 3825410057) (lf 878300894926897196) (lf 3825410057) (lf 3825410057)) (node (lf 9002839869819446395028) (lf 837768493180338228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717661) (lf 8707529810309797806088) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 8191147092427720228900) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 1144030866671910996) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953493677) (lf 882780301741817864) (lf 12953493677) (lf 12953493677)) (node (lf 1892455) (lf 9445399575458545303564) (lf 1892455) (lf 1892455)) (node (lf 3293467) (lf 130855037943876) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 9371720694350722990108) (lf 31338833158153) (lf 31338833158153)) (node (lf 180324806475844) (lf 891802890870874148) (lf 180324806475844) (lf 180324806475844)) (node (lf 2056437) (lf 8707754993589701623822) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 954855486422417448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430036119) (lf 1071977669606621276) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 9445804903823055896596) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957989897410068490) (lf 95663954616366) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564823) (lf 1144016568389795898) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424395685918) (lf 8191093033839028895752) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304359002305) (lf 120957285662756) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6510092313) (lf 1135033563021803622) (lf 6510092313) (lf 6510092313)) (node (lf 4362592303) (lf 1112519958971924488) (lf 4362592303) (lf 4362592303)) (node (lf 7315742819) (lf 8781388846397831544844) (lf 7315742819) (lf 7315742819)) (node (lf 3457321) (lf 140750776959046) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (node (lf 828759099802173576) (lf 9150539909450900865052) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449731143) (lf 1153057305299779620) (lf 7449731143) (lf 7449731143)) (node (lf 8121131109) (lf 7305604288900155785236) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980840616371656237060) (lf 107212853280796) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953460911) (lf 6862999537914772619308) (lf 12953460911) (lf 12953460911)) (node (lf 8255152219) (lf 15972810803) (lf 8255152219) (lf 8255152219)) (node (lf 14020102025498824900700) (lf 8781442897289941483546) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 51129237069845) (lf 107214866546746) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120639513) (lf 1144030862041055304) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 8781532959386884407304) (lf 6913040483) (lf 6913040483)) (node (lf 3178761) (lf 8707746005082144538672) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 6420223625954293252120) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 16577052686) (lf 12819226783) (lf 12819226783)) (node (lf 59930565189677) (lf 8191246158425383026700) (lf 59930565189677) (lf 59930565189677)) (node (lf 3473719) (lf 9445795937305731367006) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 7084324427007554584600) (lf 55528357437477) (lf 55528357437477)) (node (lf 8657575999) (lf 806229005626982420) (lf 8657575999) (lf 8657575999)) (node (lf 13429788191944845590572) (lf 8191345237617185357836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9740205152082650513412) (lf 3162479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772115119) (lf 1144000075715575836) (lf 15772115119) (lf 15772115119)) (node (lf 5839167571) (lf 11811577904) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 8781343814799604269076) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516071190661) (lf 1035935127148740636) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450157) (lf 8412580083304722071596) (lf 1450157) (lf 1450157)) (node (lf 14967087323) (lf 1071986465699643500) (lf 14967087323) (lf 14967087323)) (node (lf 16980599005) (lf 8707745992987516633114) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237020685) (lf 1035935129162006586) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526441) (lf 139646433230920) (lf 12953526441) (lf 12953526441)) (node (lf 15772459235) (lf 8781541966586139164680) (lf 15772459235) (lf 15772459235)) (node (lf 3178765) (lf 8707755012281399296048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 1134990677303361560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 9933086740) (lf 1630403) (lf 1630403)) (node (lf 13503584176538450182222) (lf 7231790287708884205582) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11611119757) (lf 3473785) (lf 11611119757) (lf 11611119757)) (node (lf 1417357) (lf 86867861635102) (lf 1417357) (lf 1417357)) (node (lf 64327135043605) (lf 16577495108) (lf 64327135043605) (lf 64327135043605)) (node (lf 1040503) (lf 8781442893991406600212) (lf 1040503) (lf 1040503))) (node (node (lf 14429659287) (lf 878296496611885096) (lf 14429659287) (lf 14429659287)) (node (lf 64324987297813) (lf 9372080991117006307372) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555767837) (lf 8190993954647226564616) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358985951) (lf 8781650062872800903194) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2080563215) (lf 13087014984) (lf 2080563215) (lf 2080563215)) (node (lf 16845856923) (lf 1112466082901360648) (lf 16845856923) (lf 16845856923)) (node (lf 125909316706469) (lf 9445804897225986129928) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227925) (lf 9445624786226239815748) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 756690505747988508) (lf 11745419427) (lf 11745419427)) (node (lf 56629748359175) (lf 1112497969947000858) (lf 56629748359175) (lf 56629748359175)) (node (lf 17248919729) (lf 90169483231246) (lf 17248919729) (lf 17248919729))) (node (node (lf 1155209) (lf 107213926793227) (lf 1155209) (lf 1155209)) (node (lf 11142328850567662002214) (lf 7084360464600666636328) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 121510330671253) (lf 1071965574978715718) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 8781641052375011262484) (lf 2056315) (lf 2056315))) (node (node (lf 10268876937) (lf 107213927219244) (lf 10268876937) (lf 10268876937)) (node (lf 319511) (lf 98962489540660) (lf 319511) (lf 319511)) (node (lf 138553297895580) (lf 7231817306008113594376) (lf 138553297895580) (lf 138553297895580)) (node (lf 70927023808577) (lf 8191237164420267802660) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 999903581552459918) (lf 1144031966183538774) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980123805) (lf 990866692798906376) (lf 16980123805) (lf 16980123805)) (node (lf 131407143526599) (lf 8117261023746805940236) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277089) (lf 8191345269503022563398) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2617368583) (lf 3375461) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606218145800) (lf 837755299040804892) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 876623) (lf 999897534573559844) (lf 876623) (lf 876623)) (node (lf 2023651) (lf 9445723835731228196878) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 1026927927625547800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 1116985074618466344) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150809) (lf 14899634270) (lf 14430150809) (lf 14430150809)) (node (lf 16846119099) (lf 8191093043734633545754) (lf 16846119099) (lf 16846119099))) (node (node (lf 120409073901723) (lf 1144021519413788718) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 1116998268757803072) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139652943790294) (lf 7231916385199915925512) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304224751809) (lf 8707863092075386617892) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1297089473536032792) (lf 5829873772398985314328) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8523341883) (lf 1112510063635562508) (lf 8523341883) (lf 8523341883)) (node (lf 16040960235) (lf 8191147079233580695564) (lf 16040960235) (lf 16040960235)) (node (lf 3309873) (lf 8781650099156684619868) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286727) (lf 3522881) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608610) (lf 9150368770466037219352) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806492703664705568816) (lf 792714901700608020) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 139104127639781) (lf 9445723834631716569100) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11342520455) (lf 3342703) (lf 11342520455) (lf 11342520455)) (node (lf 128655344107682) (lf 9372080982320913285148) (lf 128655344107682) (lf 128655344107682)) (node (lf 14295916691) (lf 1071953475719815216) (lf 14295916691) (lf 14295916691)) (node (lf 16980582645) (lf 7305649324896429572116) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822122132367603810436) (lf 878300893987373086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581233) (lf 954857685445673004) (lf 1581233) (lf 1581233)) (node (lf 14967070931) (lf 6493884492663606050824) (lf 14967070931) (lf 14967070931)) (node (lf 17249050845) (lf 8191246166121964421146) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361549) (lf 954870336271843392) (lf 10537361549) (lf 10537361549)) (node (lf 16711622825) (lf 1144052852273938504) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 8707854069482969071624) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293453) (lf 8707854091473201627184) (lf 3293453) (lf 3293453)))) (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 9372062965723380514840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 1071955127537877012) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943847) (lf 8781316789903305113614) (lf 16040943847) (lf 16040943847))) (node (node (lf 9961593097067773902854) (lf 3219847) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11611185293) (lf 1134993975838244894) (lf 11611185293) (lf 11611185293)) (node (lf 14832804051) (lf 990900775847247923) (lf 14832804051) (lf 14832804051)) (node (lf 2089207) (lf 107762072190996) (lf 2089207) (lf 2089207))) (node (node (lf 14429708439) (lf 107213658587176) (lf 14429708439) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 1144009971320029230) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839366271999406669852) (lf 5682263782215928414216) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140204578824415) (lf 140747824168986) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6375858207) (lf 139651063988296) (lf 6375858207) (lf 6375858207)) (node (lf 16980123835) (lf 1112470480947937288) (lf 16980123835) (lf 16980123835)) (node (lf 134705543946405) (lf 6493920523659648335884) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375385) (lf 8781641078763290329156) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 6641602571436743295004) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 10335182874) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007733) (lf 8191237152325639897102) (lf 1007733) (lf 1007733))) (node (node (lf 1204243) (lf 125357412614155) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 8486367057400671240232) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 1153057307581481030) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389615675) (lf 8781650059574266019860) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 1116991671688233012) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 84671522357256) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889394241) (lf 9445615761434799013924) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6509813789) (lf 138551552344160) (lf 6509813789) (lf 6509813789)) (node (lf 16979959965) (lf 999873892053663752) (lf 16979959965) (lf 16979959965)) (node (lf 1108016365720846534) (lf 8781343810401557757964) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195173) (lf 9445723866517553774662) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3408231) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222821) (lf 8412580074508629049372) (lf 101716705222821) (lf 101716705222821)) (node (lf 876635) (lf 11006828580) (lf 876635) (lf 876635)) (node (lf 2056403) (lf 129751902421006) (lf 2056403) (lf 2056403))) (node (node (lf 29139004497941) (lf 1144021517937393688) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369129474381430824) (lf 9371972902526925963304) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14363033752) (lf 1112518865231642718) (lf 14363033752) (lf 14363033752)) (node (lf 68727732019293) (lf 9445471640749164757018) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 981886983818403986) (lf 954870335466537012) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 1035933474257371200) (lf 3825639449) (lf 3825639449)) (node (lf 1144036915530088606) (lf 96766150443016) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162371) (lf 140748495257636) (lf 3162371) (lf 3162371))) (node (node (lf 10699552943005363372067) (lf 7084252369413516525592) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575611) (lf 1152998479011700748) (lf 12953575611) (lf 12953575611)) (node (lf 16040943843) (lf 8117450174931155845132) (lf 16040943843) (lf 16040943843)) (node (lf 3424565) (lf 8781713149551467921500) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 88255274414894044227608580) (lf 837753100017549336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17248559281) (lf 882786898811584532) (lf 17248559281) (lf 17248559281)) (node (lf 16980484269) (lf 9445732841830971326476) (lf 16980484269) (lf 16980484269))) (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 59926672416805) (lf 8412490003615593103390) (lf 59926672416805) (lf 59926672416805)) (node (lf 8043744303020015894674) (lf 990899678147739716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 8781388850795878055956) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957885309060) (lf 954870333990141982) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417827) (lf 1116987273641721900) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 76974940848136) (lf 16846119067) (lf 16846119067)) (node (lf 16980484317) (lf 9445624763136495632410) (lf 16980484317) (lf 16980484317))) (node (node (lf 121506572181645) (lf 1035935129564659776) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414197357364863026) (lf 1135043453861691488) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 55531981545509) (lf 8707863076682223829000) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244303) (lf 129754184122416) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 3154452519) (lf 7084261378811794538524) (lf 3154452519) (lf 3154452519)) (node (lf 125908377182341) (lf 738675009270349850) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718383) (lf 7231817309306648477710) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671480967) (lf 3441021) (lf 10671480967) (lf 10671480967)) (node (lf 1433647) (lf 7084324435803647606824) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 999907975236206643) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756623476) (lf 8117459186528457113620) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1677910025) (lf 1116999921246863400) (lf 1677910025) (lf 1677910025)) (node (lf 12148056213) (lf 1144009971320225838) (lf 12148056213) (lf 12148056213)) (node (lf 139103053766869) (lf 8117233999950018412552) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445881521099733975230) (lf 7231916400593078714404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014032031887) (lf 1035944475614822484) (lf 105014032031887) (lf 105014032031887)) (node (lf 12550774941) (lf 1112485874110955528) (lf 12550774941) (lf 12550774941)) (node (lf 1099004218327990436) (lf 81373255860236) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195163) (lf 8781650085962545086532) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 8412490002516081475612) (lf 26940786663433) (lf 26940786663433)) (node (lf 126457193447558) (lf 792723697793630244) (lf 126457193447558) (lf 126457193447558)) (node (lf 811059) (lf 9445615749340171108366) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 878297595049787416) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 92365419773992) (lf 16040583343) (lf 16040583343)) (node (lf 14430134471) (lf 16577691740) (lf 14430134471) (lf 14430134471)) (node (lf 17114833147) (lf 140747421515796) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590831888008332066826) (lf 107214061240366) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 9372062981116543303732) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186958) (lf 6493992579054663139336) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14167680481138641207360) (lf 8707755005684329529380) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 4362313753) (lf 1135032463510175844) (lf 4362313753) (lf 4362313753)) (node (lf 1135012671697289372) (lf 16577003528) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 9076870067985174806694) (lf 7305649320498383061004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375401) (lf 9445732873716808532038) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355901063) (lf 3539303) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173604) (lf 1144000075715379228) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 1112518861339328548) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 6051225691885624573972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980732527781374738436) (lf 878300893853155356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702697) (lf 9372080988917983051816) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 15839158380) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619420) (lf 8191147086930162090010) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1946378253) (lf 1116999922052169780) (lf 1946378253) (lf 1946378253)) (node (lf 8120705081) (lf 9298276011418640646208) (lf 8120705081) (lf 8120705081)) (node (lf 8657838173) (lf 8191237149027105013768) (lf 8657838173) (lf 8657838173)) (node (lf 3326211) (lf 8117450194722365145136) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 9371648634557661675544) (lf 1368227) (lf 1368227)) (node (lf 12819325103) (lf 9529876494) (lf 12819325103) (lf 12819325103)) (node (lf 2056427) (lf 8781532961585907662860) (lf 2056427) (lf 2056427)) (node (lf 3359031) (lf 130856782774366) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 9298023787849274884120) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 990873288056397844) (lf 581699) (lf 581699)) (node (lf 61030076833839) (lf 9445795892225754628108) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1206980094170578948) (lf 3375481) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1450157) (lf 864777994706092062) (lf 1450157) (lf 1450157)) (node (lf 46734814781461) (lf 1112511166905303108) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547829) (lf 8117360107336654782484) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838725143) (lf 1026927928028200990) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 9298185928430976794668) (lf 1466531) (lf 1466531)) (node (lf 68725987057755) (lf 5682236760618164142088) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138711704186634747998) (lf 8781641055673546145818) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1302559) (lf 116561319460936) (lf 1302559) (lf 1302559)) (node (lf 1532059) (lf 135798813253640) (lf 1532059) (lf 1532059)) (node (lf 13134604257418382426148) (lf 130851011411976) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391763) (lf 8191246189211708604484) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 4630618117) (lf 4630618117)) (node (lf 11342766243) (lf 6420223628153316507676) (lf 11342766243) (lf 11342766243)) (node (lf 1026937276495052932) (lf 1112496870435356698) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958125) (lf 9445426598155821203470) (lf 1958125) (lf 1958125))) (node (node (lf 1171597) (lf 3408255) (lf 1171597) (lf 1171597)) (node (lf 61027123601455) (lf 9371720700947792756776) (lf 61027123601455) (lf 61027123601455)) (node (lf 16443416773) (lf 13288529990) (lf 16443416773) (lf 16443416773)) (node (lf 17249018101) (lf 9445624759837960749076) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428896601853558792) (lf 878307491996762156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 466983) (lf 7822284277342989189172) (lf 466983) (lf 466983)) (node (lf 138553297944788) (lf 8781316786604770230280) (lf 138553297944788) (lf 138553297944788)) (node (lf 70927023841401) (lf 96768029491236) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122608365592719) (lf 117660831187030) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953493661) (lf 891787497708085256) (lf 12953493661) (lf 12953493661)) (node (lf 61029808365639) (lf 6051225687487578062860) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326235) (lf 140750642741316) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1543577607) (lf 3342687) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061833) (lf 783712103512260636) (lf 31339370061833) (lf 31339370061833)) (node (lf 1477220814650114056) (lf 990882084149420068) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2007267) (lf 8781541969884674048014) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 107212584845336) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 9298113868637915480104) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 1112519964609069148) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816747) (lf 6493992588950267789338) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421711769747) (lf 107214061436974) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023615) (lf 1116994970223116346) (lf 2023615) (lf 2023615)) (node (lf 140202699612375) (lf 90169080578056) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249067257) (lf 8707854084876131860516) (lf 17249067257) (lf 17249067257))) (node (node (lf 1297071879068287000) (lf 1144040762276560998) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362592287) (lf 1153019920025387016) (lf 4362592287) (lf 4362592287)) (node (lf 8255283307) (lf 9445471633052583362572) (lf 8255283307) (lf 8255283307)) (node (lf 3440943) (lf 8781713137456840015942) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40134925950983) (lf 3244397) (lf 40134925950983) (lf 40134925950983)) (node (lf 828759099802157192) (lf 9298113862040845713436) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5302181903) (lf 990888681219186736) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 8117261028144852451348) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516071190675) (lf 954870333855924252) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450159) (lf 810742497369554988) (lf 1450159) (lf 1450159)) (node (lf 6241869851) (lf 15973376110) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768221) (lf 7305793443383040573466) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51129237069837) (lf 954870335869190202) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526453) (lf 1144031961552699464) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 8117459179931387346952) (lf 7181475939) (lf 7181475939)) (node (lf 3211529) (lf 8781532981377116962864) (lf 3211529) (lf 3211529))) (node (node (lf 29139809902627) (lf 6862945483724127797272) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325167) (lf 1062947927880466446) (lf 17114325167) (lf 17114325167)) (node (lf 68726792429613) (lf 108861046964236) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522871) (lf 130857722298476) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 774702705234247704) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362543153) (lf 693635714461679636) (lf 4362543153) (lf 4362543153)) (node (lf 1639378441399468076) (lf 120955675049996) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9740205152083657170950) (lf 3211631) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 102266259734690) (lf 9298185919634883772444) (lf 102266259734690) (lf 102266259734690)) (node (lf 5704933395) (lf 12013928496) (lf 5704933395) (lf 5704933395)) (node (lf 7852564565) (lf 9445426601454356086804) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136316053) (lf 1116999920441557020) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460905) (lf 94564443029548) (lf 12953460905) (lf 12953460905)) (node (lf 14832853203) (lf 5460866824533992112136) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719069) (lf 8781532969282489057306) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86322065875085) (lf 1116999922454822970) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526425) (lf 1144039658134208584) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 9445624753240890982408) (lf 15369789603) (lf 15369789603)) (node (lf 3195149) (lf 8781541988576371720240) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 1143997876692320280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 16577101844) (lf 1728707) (lf 1728707)) (node (lf 13503516619794991923246) (lf 7305577264003856629774) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 94568470126724) (lf 3506553) (lf 94568470126724) (lf 94568470126724)) (node (lf 1941677) (lf 1144001175227007006) (lf 1941677) (lf 1941677)) (node (lf 12544308438262509879364) (lf 1062957276212330564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974951) (lf 7305793440084505690132) (lf 974951) (lf 974951))) (node (node (lf 10671546515) (lf 878300894658461736) (lf 10671546515) (lf 10671546515)) (node (lf 11363446580124630417428) (lf 810743596881182766) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 68725987057693) (lf 78074452492296) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358985919) (lf 9445732849527552720922) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6375596055) (lf 126456924258376) (lf 6375596055) (lf 6375596055)) (node (lf 12953542837) (lf 666607515064238088) (lf 12953542837) (lf 12953542837)) (node (lf 134706081079493) (lf 78074720927756) (lf 134706081079493) (lf 134706081079493)) (node (lf 3277077) (lf 8191345268403510935620) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 8412471988117571960860) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848834) (lf 990876586591281178) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941681) (lf 7231916388498450808846) (lf 1941681) (lf 1941681))) (node (node (lf 1450125) (lf 107214061027339) (lf 1450125) (lf 1450125)) (node (lf 11879702695) (lf 810740298346299432) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206549) (lf 1112519963132674118) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523849851) (lf 9445723839029763080212) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416393365) (lf 1026927928967725100) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123072213014) (lf 1144013269854912564) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 7305604282303086018568) (lf 1826911) (lf 1826911)) (node (lf 70927023611969) (lf 107763145932836) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581552427150) (lf 125357412614240) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12148121757) (lf 1112510063367127048) (lf 12148121757) (lf 12148121757)) (node (lf 131407143526567) (lf 8191048000041778364428) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293473) (lf 120959567364166) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4764852231) (lf 3391845) (lf 4764852231) (lf 4764852231)) (node (lf 10920724719606218129416) (lf 9150422815860589019164) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 647179) (lf 1112511164757819428) (lf 647179) (lf 647179)) (node (lf 2023635) (lf 122055320911886) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1035935126880305176) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681343016) (lf 1134999473396383784) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711868569) (lf 14899142750) (lf 16711868569) (lf 16711868569)) (node (lf 9372081034554964132026) (lf 90170288537626) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 837756402579759250) (lf 878304193998700596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 1135012667535720512) (lf 1515577) (lf 1515577)) (node (lf 122610177982622) (lf 7305703361494888349704) (lf 122610177982622) (lf 122610177982622)) (node (lf 17249050817) (lf 8781650068370359042084) (lf 17249050817) (lf 17249050817))) (node (node (lf 1335331) (lf 6198808653873847435288) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 12013633548) (lf 4228243487) (lf 4228243487)) (node (lf 15906726115) (lf 96766418878476) (lf 15906726115) (lf 15906726115)) (node (lf 3326257) (lf 129757136912476) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 7084360455804573614104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 1112485874916261908) (lf 12953575601) (lf 12953575601)) (node (lf 139104127639725) (lf 122055186694156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268778629) (lf 3482023) (lf 10268778629) (lf 10268778629)) (node (lf 128655344124066) (lf 6346436652957855711262) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698602707) (lf 891820483057057843) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 8117306064141126238228) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230220957885309074) (lf 878304192522305566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466419) (lf 8412670155297269645356) (lf 1466419) (lf 1466419)) (node (lf 16846151899) (lf 7231754255613330292744) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527069) (lf 108861986488346) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 963877535526600768) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622809) (lf 9150621006130030886998) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 8781641045777941495816) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 8781641067768174051376) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 9372080980121890029592) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953868501719538221060) (lf 1112519959777230868) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17114718443) (lf 9445399576558056931342) (lf 17114718443) (lf 17114718443))) (node (node (lf 9961593105863866925062) (lf 3375485) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906218149) (lf 1144001175227203614) (lf 15906218149) (lf 15906218149)) (node (lf 14295916741) (lf 990900781685899334) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 8707745989688981749780) (lf 2023655) (lf 2023655))) (node (node (lf 14429642887) (lf 954870334661230632) (lf 14429642887) (lf 14429642887)) (node (lf 12416622757) (lf 1035923578652721198) (lf 12416622757) (lf 12416622757)) (node (lf 12839492374438441861148) (lf 6051198663690790535176) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140203773386943) (lf 8781713113267584204826) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52228882915343) (lf 963886881576763476) (lf 52228882915343) (lf 52228882915343)) (node (lf 12550840493) (lf 1112473779482869768) (lf 12550840493) (lf 12550840493)) (node (lf 1099008066820260036) (lf 7231790286609372577804) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408153) (lf 9445723865418042146884) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3293533) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 6862963500321660567580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 12013748250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007715) (lf 107761669537806) (lf 1007715) (lf 1007715))) (node (node (lf 1543675923) (lf 878287699444989976) (lf 1543675923) (lf 1543675923)) (node (lf 11745419407) (lf 9150449844055423057960) (lf 11745419407) (lf 11745419407)) (node (lf 12618104422856248672278) (lf 14764703795) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833435) (lf 9445732846229017837588) (lf 8523833435) (lf 8523833435))) (node (node (lf 32437673631771) (lf 1144021519279570988) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 1135006070466150452) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 8707556831907562078216) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926620958785) (lf 8117459195324550135844) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 4362330137) (lf 139651063988320) (lf 4362330137) (lf 4362330137)) (node (lf 864793395117523100) (lf 1112511162878771208) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1108016365720846502) (lf 9445426597056309575692) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227941) (lf 122059079008326) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3424615) (lf 10134610055) (lf 10134610055)) (node (lf 97318121808009) (lf 9150449837458353291292) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175328519692063621130) (lf 16577232932) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056371) (lf 130851414065166) (lf 2056371) (lf 2056371))) (node (node (lf 46732801155093) (lf 878294296783290396) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381414440) (lf 9298194933431208296488) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 136353804877976) (lf 1071978769118249054) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926889492573) (lf 7231916395095520575514) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 981886983952621714) (lf 98962489499700) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 1116998268757999680) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 8707655911099364409352) (lf 70925010329693) (lf 70925010329693)) (node (lf 3195139) (lf 8781713118765142343716) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 702645111196188696) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 1153057303689166860) (lf 12953575599) (lf 12953575599)) (node (lf 16846282987) (lf 8191237151226128269324) (lf 16846282987) (lf 16846282987)) (node (lf 3473717) (lf 9445795936206219739228) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 9150422813661565763608) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231119024) (lf 1112496870032703508) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1135037413930598572) (lf 129751768203276) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 122891) (lf 3506547) (lf 122891) (lf 122891)) (node (lf 59926672416781) (lf 783713203023888414) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 999906875724562483) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 9445471637450629873684) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910035) (lf 963877533244899358) (lf 1677910035) (lf 1677910035)) (node (lf 417811) (lf 1144008871808598060) (lf 417811) (lf 417811)) (node (lf 9224371956933029675162) (lf 8707493781512778776584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 8191345245313766752282) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345237) (lf 1116999922857476160) (lf 14832345237) (lf 14832345237)) (node (lf 11585104751532957909018) (lf 1144050653250650208) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 64328745918533) (lf 8781650052977196253192) (lf 64328745918533) (lf 64328745918533)) (node (lf 3260687) (lf 130853695766576) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 6912548903) (lf 711654509474201628) (lf 6912548903) (lf 6912548903)) (node (lf 125358554259650) (lf 792718200235491354) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407411994799) (lf 84671925010446) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11745353871) (lf 3539325) (lf 11745353871) (lf 11745353871)) (node (lf 26941189316623) (lf 774711501327269928) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832804037) (lf 1112511167039520838) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 108861583835156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677893641) (lf 1135014319756378152) (lf 1677893641) (lf 1677893641)) (node (lf 16443154581) (lf 9298276001523035996206) (lf 16443154581) (lf 16443154581)) (node (lf 121510733455517) (lf 8191020976244990836744) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445881518900173848766) (lf 7305703376888051138596) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218076303) (lf 1117009268907638868) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980074669) (lf 882780298319126536) (lf 16980074669) (lf 16980074669)) (node (lf 9003074083391570215076) (lf 8707529812508821061644) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 9445732872617296904260) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3244383) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061861) (lf 9150359765465805717532) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575395639430) (lf 882803944261713956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111830139851395718072385586) (lf 8117459183229922230286) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570256915) (lf 878300893584719896) (lf 5570256915) (lf 5570256915)) (node (lf 16040452239) (lf 1134999473396187176) (lf 16040452239) (lf 16040452239)) (node (lf 14967038151) (lf 1062970470351863900) (lf 14967038151) (lf 14967038151)) (node (lf 16980599019) (lf 8781713109969049321492) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957989897477251082) (lf 954870335063883822) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 9372080995515052818484) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 7305649318299359805448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304359002361) (lf 9445624768634053771300) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6509797401) (lf 1144039662764933220) (lf 6509797401) (lf 6509797401)) (node (lf 1135012671294636188) (lf 1062947927477813256) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1925227) (lf 8117306059743079727116) (lf 1925227) (lf 1925227)) (node (lf 3408169) (lf 129755660517446) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13356032135) (lf 3391851) (lf 13356032135) (lf 13356032135)) (node (lf 792726454291169416) (lf 954848889352650780) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15705260226) (lf 1153019921904435236) (lf 15705260226) (lf 15705260226)) (node (lf 2007157) (lf 6493947549655459119124) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237074) (lf 878304192388087836) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11879702697) (lf 783720899605282860) (lf 11879702697) (lf 11879702697)) (node (lf 6376104027) (lf 15838666860) (lf 6376104027) (lf 6376104027)) (node (lf 14020102025499227553884) (lf 96767358402586) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6241361947) (lf 1135014320561684532) (lf 6241361947) (lf 6241361947)) (node (lf 3825541145) (lf 9372062987713613070400) (lf 3825541145) (lf 3825541145)) (node (lf 1585337444088922204) (lf 107761266884616) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3547567) (lf 8191237171017337569328) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 6862900447727854010392) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 12013649934) (lf 12819325087) (lf 12819325087)) (node (lf 1941613) (lf 9445615748240659480588) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 140752387571806) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 9371810764144247308312) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 999880487445356564) (lf 680003) (lf 680003)) (node (lf 69826438324271) (lf 5682263785514463297550) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1206988890263601156) (lf 3408249) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1417381) (lf 7822284265248361283614) (lf 1417381) (lf 1417381)) (node (lf 64327672045637) (lf 13153894451) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443416757) (lf 8191147083631627206676) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893331) (lf 1116999920575774750) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 9371972904725949218860) (lf 1466515) (lf 1466515)) (node (lf 68725718605909) (lf 6051171642093026263048) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138711704186634747966) (lf 9445723842328297963546) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2080595983) (lf 117660831105096) (lf 2080595983) (lf 2080595983)) (node (lf 2056379) (lf 135800021213210) (lf 2056379) (lf 2056379)) (node (lf 13134604253569890156580) (lf 140746616209416) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522835) (lf 108864805060676) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 11745435815) (lf 6641584557038233780252) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 891797393312735258) (lf 1630279) (lf 1630279)) (node (lf 2105583) (lf 7231862345302922264590) (lf 2105583) (lf 2105583))) (node (node (lf 11879440521) (lf 3441023) (lf 11879440521) (lf 11879440521)) (node (lf 61026184060943) (lf 7084333443002902364200) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295802005) (lf 16577511494) (lf 14295802005) (lf 14295802005)) (node (lf 16712114361) (lf 8191345242015231868948) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893333) (lf 107213927022636) (lf 10268893333) (lf 10268893333)) (node (lf 466967) (lf 7896071253637961613364) (lf 466967) (lf 466967)) (node (lf 121510666338460) (lf 9445399573259522048008) (lf 121510666338460) (lf 121510666338460)) (node (lf 70927023841377) (lf 8707655926492527198244) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 855771350710796430) (lf 1026938375871692886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980123829) (lf 891787500996575240) (lf 16980123829) (lf 16980123829)) (node (lf 61029808136231) (lf 6493947545257412608012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178785) (lf 8781713136357328388164) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218145828) (lf 6862999529118679597084) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 180324806475784) (lf 990882085961695268) (lf 180324806475784) (lf 180324806475784)) (node (lf 2007251) (lf 120955809267726) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 954870333587488792) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 9371900844932887904296) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 1153042459476590643) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816731) (lf 7231862351899992031258) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 1026927929101942830) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 9298276008120105762874) (lf 1368215) (lf 1368215)) (node (lf 122610245099679) (lf 8707601867903835865096) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358969537) (lf 8781641061171104284708) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1297089471254331416) (lf 1135043458626453624) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8523358271) (lf 1153057303420731400) (lf 8523358271) (lf 8523358271)) (node (lf 7449960547) (lf 7231916387398939181068) (lf 7449960547) (lf 7449960547)) (node (lf 3178801) (lf 9445795924111591833670) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 3260781) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550791341) (lf 1026906483659112476) (lf 12550791341) (lf 12550791341)) (node (lf 7449862223) (lf 1112510066051481648) (lf 7449862223) (lf 7449862223)) (node (lf 8121131061) (lf 8191048004439824875540) (lf 8121131061) (lf 8121131061))) (node (node (lf 117108525670547) (lf 963877533110681628) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686313) (lf 9150395803058917769260) (lf 11879686313) (lf 11879686313)) (node (lf 6376087635) (lf 15972884590) (lf 6376087635) (lf 6376087635)) (node (lf 17249050875) (lf 8117450182627737239578) (lf 17249050875) (lf 17249050875))) (node (node (lf 1946329101) (lf 963877535123947578) (lf 1946329101) (lf 1946329101)) (node (lf 12416622761) (lf 125351037239368) (lf 12416622761) (lf 12416622761)) (node (lf 6778806307) (lf 8191246156226359771144) (lf 6778806307) (lf 6778806307)) (node (lf 3227913) (lf 8117459201921619902512) (lf 3227913) (lf 3227913))) (node (node (lf 55528088969251) (lf 756688306724732952) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325151) (lf 1112518859862933518) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441399517284) (lf 8707754992490189996044) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359035) (lf 140753327095916) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 55528894341157) (lf 9150359763266782461976) (lf 55528894341157) (lf 55528894341157)) (node (lf 8657575993) (lf 738671706172063764) (lf 8657575993) (lf 8657575993)) (node (lf 15906726117) (lf 8707854071681992327180) (lf 15906726117) (lf 15906726117))) (node (node (lf 9740205152083657170948) (lf 3285391) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128654538801314) (lf 9298275991627431346204) (lf 128654538801314) (lf 128654538801314)) (node (lf 14430150867) (lf 11812134960) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 6493992585651732906004) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136348821) (lf 1135014318951071772) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460905) (lf 1135001672419442732) (lf 12953460905) (lf 12953460905)) (node (lf 16846135515) (lf 5682227753418909384712) (lf 16846135515) (lf 16846135515)) (node (lf 17249050869) (lf 9445615755937240875034) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361557) (lf 1135014320964337722) (lf 10537361557) (lf 10537361557)) (node (lf 16711688377) (lf 1135043453861691464) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 8191345235418162102280) (lf 15772475619) (lf 15772475619)) (node (lf 3244301) (lf 8191345257408394657840) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 9150611964845915668504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 1062947928283119636) (lf 1859779) (lf 1859779)) (node (lf 13503584176538449985582) (lf 81373390077966) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 1026907583170740254) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262509879316) (lf 1112518863486812228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974935) (lf 8117450179329202356244) (lf 974935) (lf 974935))) (node (node (lf 14429642899) (lf 878304193193394216) (lf 14429642899) (lf 14429642899)) (node (lf 11363716797751741530148) (lf 864786792409727022) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718556701) (lf 8707502788712033533960) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358887647) (lf 129752707727386) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112399) (lf 136352529055816) (lf 4228112399) (lf 4228112399)) (node (lf 12953542829) (lf 806225706286743560) (lf 12953542829) (lf 12953542829)) (node (lf 134706081079461) (lf 5682263784414951669772) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293461) (lf 120959433146436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 3195229) (lf 11074084997) (lf 11074084997)) (node (lf 11745419399) (lf 9297915703657241051164) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 990876588403556378) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2105521) (lf 8191147080333092323342) (lf 2105521) (lf 2105521))) (node (node (lf 1450121) (lf 107214866432011) (lf 1450121) (lf 1450121)) (node (lf 12819243183) (lf 864783493874843688) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 1153030368271532102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615723) (lf 122055723565076) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393353) (lf 1035935128222482476) (lf 12416393353) (lf 12416393353)) (node (lf 1515699) (lf 1026919677798645812) (lf 1515699) (lf 1515699)) (node (lf 69825498701915) (lf 8117261021547782684680) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926889590881) (lf 8707745998485074772004) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 2080612377) (lf 126456924258400) (lf 2080612377) (lf 2080612377)) (node (lf 16980025517) (lf 999873890375589896) (lf 16980025517) (lf 16980025517)) (node (lf 127008828350631) (lf 84671790792716) (lf 127008828350631) (lf 127008828350631)) (node (lf 3326241) (lf 8707854103567829532742) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10134560903) (lf 3457381) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 864776895194464284) (lf 97318121824421) (lf 97318121824421)) (node (lf 745539) (lf 11006271524) (lf 745539) (lf 745539)) (node (lf 2023603) (lf 8781650056275731136526) (lf 2023603) (lf 2023603))) (node (node (lf 29138736029715) (lf 1116999920173121560) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369121227842879528) (lf 1144006672785342504) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711852185) (lf 16577708126) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 8707601877799440515098) (lf 2072701) (lf 2072701))) (node (node (lf 981871590655615122) (lf 878307492533633076) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 1144019866924679232) (lf 4362543157) (lf 4362543157)) (node (lf 139652943790238) (lf 8117360100739585015816) (lf 139652943790238) (lf 139652943790238)) (node (lf 17249018049) (lf 129753378816036) (lf 17249018049) (lf 17249018049))) (node (node (lf 2617548835) (lf 6641530511643681980440) (lf 2617548835) (lf 2617548835)) (node (lf 8523341871) (lf 16577036300) (lf 8523341871) (lf 8523341871)) (node (lf 16846266603) (lf 8781442889593360089100) (lf 16846266603) (lf 16846266603)) (node (lf 3375413) (lf 130856648556636) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 810731502253277208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559295) (lf 882786895388893204) (lf 17248559295) (lf 17248559295)) (node (lf 16980484325) (lf 8707863078881247084556) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342651529) (lf 3359091) (lf 11342651529) (lf 11342651529)) (node (lf 1417261) (lf 756691605259616286) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 891820486345408580) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 90169885884436) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822230218758660702340) (lf 878307491057238046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434227) (lf 9298113870836938735660) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 8117197971152999383048) (lf 14967070875) (lf 14967070875)) (node (lf 16980549869) (lf 8707755000186771390490) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832345243) (lf 107215269396544) (lf 14832345243) (lf 14832345243)) (node (lf 9150449853405299277976) (lf 1135033558256894048) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162520133) (lf 9445723832432693313544) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162383) (lf 122057602613296) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 6198817663272125448220) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 1153002877058211860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114718439) (lf 6051225688587089690638) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593105864873598986) (lf 3391869) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130303739076749) (lf 9298275992726942973982) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916693) (lf 990900777659367494) (lf 14295916693) (lf 14295916693)) (node (lf 2023639) (lf 8781532965983954173972) (lf 2023639) (lf 2023639))) (node (node (lf 7895918115861830975622) (lf 107213658783784) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622741) (lf 1116988373153349678) (lf 12416622741) (lf 12416622741)) (node (lf 12839492372788973043740) (lf 6493920521460625080328) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099734106334) (lf 9445795899922336022554) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 87421577519247) (lf 116561319559252) (lf 87421577519247) (lf 87421577519247)) (node (lf 12550840477) (lf 738665109102297096) (lf 12550840477) (lf 12550840477)) (node (lf 1099008066820260004) (lf 8117234002149041668108) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424537) (lf 122058944790596) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3342685) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 774704902646890524) (lf 1384489) (lf 1384489)) (node (lf 126458200121538) (lf 10335739930) (lf 126458200121538) (lf 126458200121538)) (node (lf 1007699) (lf 8707745986390446866446) (lf 1007699) (lf 1007699))) (node (node (lf 1812111379) (lf 878288798956634136) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 9298023796645367906344) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419007622332438) (lf 14765416540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523833403) (lf 129752305074196) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673615379) (lf 878300895061114926) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023609) (lf 1144013269855109172) (lf 2023609) (lf 2023609)) (node (lf 69825364451359) (lf 8781343808202534502408) (lf 69825364451359) (lf 69825364451359)) (node (lf 14167680482238421270592) (lf 8191246171619522560036) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 6509813785) (lf 1035953271707844708) (lf 6509813785) (lf 6509813785)) (node (lf 1135012671697354924) (lf 9127223304) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1108012517094375590) (lf 6493992581253686394892) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309861) (lf 8707863110767084290118) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 9371810766343270563868) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794243) (lf 1062947929356861476) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 140747018862606) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 9298275998224501112872) (lf 106114751783085) (lf 106114751783085)) (node (lf 16644751512) (lf 1112519964743286878) (lf 16644751512) (lf 16644751512)) (node (lf 68727329366109) (lf 7305703371390492999706) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 107214464090164) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 1135012667535917120) (lf 4362543145) (lf 4362543145)) (node (lf 6510338141) (lf 8781442887394336833544) (lf 6510338141) (lf 6510338141)) (node (lf 3227907) (lf 9445795905419894161444) (lf 3227907) (lf 3227907))) (node (node (lf 1351843) (lf 9150287705672744402968) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 882783596854009870) (lf 12953575583) (lf 12953575583)) (node (lf 1958123) (lf 107761535320076) (lf 1958123) (lf 1958123)) (node (lf 3506485) (lf 9445804943405474496604) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 864774696171208728) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 891794094777851924) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 130851279847436) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 3539315) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 810734800788160542) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 999906881429028932) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549813) (lf 7231916391796985692180) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080579607) (lf 86867861594142) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 8486529189186280128556) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 8781280757807751200776) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 120956614574106) (lf 2089087) (lf 2089087))) (node (node (lf 14832345229) (lf 1135014321366990912) (lf 14832345229) (lf 14832345229)) (node (lf 1564859) (lf 1144052852273938528) (lf 1564859) (lf 1564859)) (node (lf 59930162274341) (lf 9445732839631948070920) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293455) (lf 140749300564016) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 6912598055) (lf 8412426952121298173980) (lf 6912598055) (lf 6912598055)) (node (lf 116561454579844) (lf 1112485875318915098) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203773452463) (lf 8707556835206096961550) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95668115988614) (lf 3359103) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026184060967) (lf 8412490009113151242280) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443482325) (lf 13288128563) (lf 16443482325) (lf 16443482325)) (node (lf 1693419988264583224) (lf 8707754996888236507156) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3825410069) (lf 1144021519011135528) (lf 3825410069) (lf 3825410069)) (node (lf 134702322458773) (lf 9372062977818008420398) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103053766813) (lf 81372987424776) (lf 139103053766813) (lf 139103053766813)) (node (lf 9408965512754617893054) (lf 8117360116132747804708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365592731) (lf 1135023667417153620) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980074653) (lf 882803942382665736) (lf 16980074653) (lf 16980074653)) (node (lf 1099008066820014244) (lf 8781316788803793485836) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277083) (lf 129755526299716) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 9297933718055750565916) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 1112496871106445348) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 108861181181966) (lf 2023669) (lf 2023669))) (node (node (lf 82814444134824463330082835) (lf 878304192119652376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131404458745999) (lf 1144006672785145896) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 1112518865097424988) (lf 14967038103) (lf 14967038103)) (node (lf 16980599003) (lf 9445795896623801139220) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957988797898440714) (lf 963877534318641198) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 102261024423994) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 8117306057544056471560) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249067261) (lf 8191345250811324891172) (lf 17249067261) (lf 17249067261))) (node (node (lf 6510092317) (lf 1117019164512288870) (lf 6510092317) (lf 6510092317)) (node (lf 4362592315) (lf 1112518859460280328) (lf 4362592315) (lf 4362592315)) (node (lf 7449976939) (lf 90169349013516) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 130855172161606) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 828755251310133384) (lf 8412670146501176623132) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6375989319) (lf 1153011673151234084) (lf 6375989319) (lf 6375989319)) (node (lf 8389599349) (lf 7231817312605183361044) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980840616371454885892) (lf 878307490923020316) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953460911) (lf 8412499018511429255212) (lf 12953460911) (lf 12953460911)) (node (lf 6241869907) (lf 16577822828) (lf 6241869907) (lf 6241869907)) (node (lf 14020088513050675347548) (lf 8707655920994969059354) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944730714125) (lf 878307492936286266) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639529) (lf 9372081002112122585152) (lf 8120639529) (lf 8120639529)) (node (lf 1859683) (lf 8707745983091911983112) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 107763951239216) (lf 3383707) (lf 3383707))) (node (node (lf 1859747) (lf 711652310450946072) (lf 1859747) (lf 1859747)) (node (lf 17114325179) (lf 9530433550) (lf 17114325179) (lf 17114325179)) (node (lf 68726792478821) (lf 8117459182130410602508) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424567) (lf 8781713150650979549278) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 1143997876692123672) (lf 125906229469349) (lf 125906229469349)) (node (lf 811075) (lf 9932529684) (lf 811075) (lf 811075)) (node (lf 69826438291503) (lf 6051198666989325418510) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1206988891270258698) (lf 3424633) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11611185293) (lf 864777996316704798) (lf 11611185293) (lf 11611185293)) (node (lf 51132995510293) (lf 13154803780) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040562678857908) (lf 96766955749396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671562903) (lf 1135014319085289502) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 9298276000423524368428) (lf 1482805) (lf 1482805)) (node (lf 51133398294557) (lf 6493893499862860808200) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138711704186634616894) (lf 122056126218266) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4228112411) (lf 6443040779) (lf 4228112411) (lf 4228112411)) (node (lf 16845856923) (lf 2023475) (lf 16845856923) (lf 16845856923)) (node (lf 130307497681093) (lf 8781713103371979554824) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178773) (lf 8707755023276515573828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3473751) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 7084306414808068325404) (lf 11342766215) (lf 11342766215)) (node (lf 56630151028807) (lf 891811142845382682) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958065) (lf 7305649321597894688782) (lf 1958065) (lf 1958065))) (node (node (lf 1171593) (lf 3539327) (lf 1171593) (lf 1171593)) (node (lf 61026049777679) (lf 783718700582027304) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416725) (lf 1062958375723958342) (lf 16443416725) (lf 16443416725)) (node (lf 17249018041) (lf 120956211920916) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 954870334929666092) (lf 10268893321) (lf 10268893321)) (node (lf 417831) (lf 8412580087702768582708) (lf 417831) (lf 417831)) (node (lf 138553297944732) (lf 6051225685288554807304) (lf 138553297944732) (lf 138553297944732)) (node (lf 70927023841345) (lf 7305793448880598712356) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999886538786652302) (lf 1117010368419266646) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953428125) (lf 990866690986631176) (lf 12953428125) (lf 12953428125)) (node (lf 13208400242012121219110) (lf 7231817308207136849932) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211553) (lf 9445795923012080205892) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 10920688686960707141640) (lf 810733701276532764) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 180324806459400) (lf 1112510065246175268) (lf 180324806459400) (lf 180324806459400)) (node (lf 2007219) (lf 8707854072781503954958) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 963877532842246168) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 1026913080728879144) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 1153042459476811868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816699) (lf 7305649328194964455450) (lf 17114816699) (lf 17114816699))) (node (node (lf 120407194837147) (lf 1116999921649516590) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023591) (lf 9372062984415078187066) (lf 2023591) (lf 2023591)) (node (lf 140202699612319) (lf 8781388844198808289288) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249067201) (lf 9445723847825856102436) (lf 17249067201) (lf 17249067201))) (node (node (lf 1297089473536049180) (lf 1144050657881211000) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4228341807) (lf 1112485874379390988) (lf 4228341807) (lf 4228341807)) (node (lf 8255299691) (lf 7305703363693911605260) (lf 8255299691) (lf 8255299691)) (node (lf 3211569) (lf 9445804931310846591046) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550774947) (lf 1116978477548699676) (lf 12550774947) (lf 12550774947)) (node (lf 6375989263) (lf 999895880608145456) (lf 6375989263) (lf 6375989263)) (node (lf 8389566565) (lf 84672327663636) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516339658901) (lf 107212853477404) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 9371756731943835041836) (lf 12953460909) (lf 12953460909)) (node (lf 8255168603) (lf 17181335680) (lf 8255168603) (lf 8255168603)) (node (lf 139105067180253) (lf 8191237158922709663770) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241361941) (lf 107214866743354) (lf 6241361941) (lf 6241361941)) (node (lf 12416622745) (lf 136347495694408) (lf 12416622745) (lf 12416622745)) (node (lf 106993846205060452603936802) (lf 108860778528776) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3260681) (lf 8191246178216592326704) (lf 3260681) (lf 3260681))) (node (node (lf 55528894275619) (lf 9150341748868272947224) (lf 55528894275619) (lf 55528894275619)) (node (lf 1581121) (lf 1153057303823384590) (lf 1581121) (lf 1581121)) (node (lf 1639370194860933164) (lf 8781541968785162420236) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391803) (lf 140753461313646) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p36840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211c45587bf03bd1fee1a2880d0ff51ece45587b2a3330094087513f8be244fa8cbc36300de0b3405b51958a5a078c843d087108d464e2108436a1ab159c86a8562a3231dec3c2c8ab0f09463e2108055087146362848474a317263c4cc87411329212e42588871029462636e8732a1ff00bc87f518795de2b943a08af2a30b3b3c24f8fb6a3070b441b1518185aa02da8bfc5730a5945f616a85ef050d45ee18f810ea2f31ec407988a90f3d45de2f98672a2eb0a7c8b9c1ef051521b6450886ca2e317bc14447e5900a1f928b7c4870ce522464488654a2db007c0b6516b8042089a8a6c2d50bde45328b4d15f0ce5443e01184748f4306d4887408791561e82042c087000202128b2c42122ca14ea8b3c7890f86078a8b2c4c1096245428b1c0f70f4722643d151618f6222a4407483d914220f28afc4270be211d28aec5f30be219ca8adc1db22b31ec445487bca2af008414251558e4e159a8a9c5030a7d1f1e40287c6a2a311d48a7c5ed0bd619ca8a6c28d004202da8a5c391051920d6210804908711eb63d68834a29304d401880cf01e1451e28685ed08e945160138474a28704c4085514187220a2a89fc1f7051944960269124a27b11d489dc4270ce544e62f79134a26f140c88e5135853e417a899c1ef050944c60f78222a25f15b4296512d863e084a862c331021d11962328461218944ae00c816a89871084261511b809a07bc88d5129892a043a3c6c8050f19449e25a853ca24b0a7c05247c3910e1f0a891c8ab108d448625c853ca23f17bc146802908e944762f78474a2370a7c111511985aa445e2f7905ea0b7036c82d5115805e442a889c391222317bc146510f81b6143c0b3510d805e0272885c46321e115ae35786ab0ad5442635786ab0ac5441e0dd83fb016d44160f7802aa2070d4c33885cca2031aac35f907ea1ff026c3c18785115222ac3d8877b02a6002404150fd805e020a87dc39b02d143e60b990e5019e42fa3dbc8870f6d1c1e0f7828c8dfb1bf43838672a1ef1afc27750f5853a07bc11350f3852a43c6875809ca1df12f408550ed863a0c6c01550eba0221802874c2570411439e31987688fc721643f150bb807642ea261c053098610da872c093006e05f404d421b846a086a871c0370142438680885fe90ff216443f50df88e6159286ec62d08e941e635583f720f11cce3558732a1b7012421d478f8f1e22a43bc4831906211b23bec8990ef9425624a853a916f425445b50d98f2221e64558878a1af04040cc50d5825606f2869c4ef09d61d6c34786c0a1a30fc43af8414872b0604778414d862205341ca50cf82ea43361888394a1970d341a481bc917322e445b46c18d520e2c36050c98a0206b40a950c786b21052862c0cf02a5430e85c809ca1831e44408c8ab102142fe0a990bda02a1e0a85dc09b085a42e63c68805103142de1ae81bca16b207c44c8792a1671a9410d47eb91421faa858c0ed06511ff645c87fca15f05ec73b50ad8482173a855cdad02e639da854cdb702e63a0a853c0ed1d5542968478328a1471aa436050738d5241ca850c4d50ac9427e2558672a13b1a4c3078714a1370fbc20a50918d420db484850218d520e2c83947f184ba0d1481087d28eeb1dd43f84329861e0ca284cc6ab0da61cba84bc8b1106941ee03e907aa12b22e444d47d9911a1f62404c809113f228444f509386ee1a84187867d0402424635b8327211f1fa444e508d87fa06f20e1c4b9022106fe0df83590385422e0ee90898f0a421e45587bea10b19a438a480b8eea202a841cf1702e638123d7c8a10f5d20fe41f886f911a21ba840c5211f4d223e354869107021b023d6c8b10f591dde3bb888f0ca941fe1a583490e6219a42e6507d8c5e174283dc4411afd1fa645887e8a0f31b7c39947f38eee1fcc1a247d791421f5a434c8b910d141de1a290210f55409e813900aa0eb092431885d0a0e71a2c36050718da619ca837c69b067141b618c86ab0dbe19ca19cc317067141ae0a18090a0d30f7c833c6cb0725419643488b90fa520e645c8838a0c71b4c39850618bd2417e0f78286a0bb03cc40a87a5910e1e9282dc50902cd416633485ae8b6f1ab412285890b9916c62d8865b0b6d415e5688ac70e822b3282ac0db02cd414e34c85aca0a30e2413c504f89aa1142826c87b10272264409504b809e10e2229c42308a509ee12085d084eb09d41a5827a944f289c51485fb140d412612485810b99411e01c8291013a411617390438f0a22ac3ef4771813a1e1c3b88813085d41063c4903f910e212a81ec4190b2e10ba81dc4190b2e010421750398d2619ca81bc5e908e940d60fb8672a067205c3e7c8590f9d40c62858672a05f0af4056502d8a1e11d2807c039201e0276049809ca057010412b845700be020a056c095015940a61c28414a04f195441d90259162224240dc8a91035408e1a287e7204322e43f9501f826a077280ec029003610e280dc065015940663c1901791521e3a80ac8a90f61404e3d988ab0f21404643f88590f15403e10687870f9b22643e6500d8a421a04379485d90be21721c9c3110725402e24184cc8ba709242e94b3f86da0dcc59f500984821732803c4df024613c2802c36720070c3c1038326971b1a943538b8ca0030d9c205421b8af216fa10ac215043600aa359c6a10d65) (ReplayFast.packedGroup 6 0x1344249528380ca11ec0ce8173250302ac80c809aa36f07bc8db527f80b2020293ed259013549ee09a8080a16b112485a80aaa4f317bc8165277850e0a2c93ac23d24e70fcc16c5271850e006c052526f855e0134052526d854e0292935d0b9237d49a63d28788a4cf0a4404e526583ee162a83fd07f01ed498e0d6888ca4c3495c80d525f88fe06b4057525d82121a74085525b81b622a292cd0b9085d495e3c88785013949562f385e50ce5494e067817710c944b624a842b225a0432928c5e70bca4832927d19b0ce6179c23a524d85aa0a32925c58d085d49263fa8852a48f108423a50ef80a643ba922d1cf0f1e01fa915c47f2455490e0128226a483178c23a41138b52463a086c1130032043291fc2a1044d48f61488257221a464487e52358b4e168491a460b8c1611d291dc5110ce548e6435882f0b3548de0288227004a042a91ad19b0a7e14f437f909ea46705dc8f65231a322026a917c29120564644886522d8306127c44b522b835a02aa90fc4210872464c90f8474a4530e2c1395227893e03ca912d0192035488e24f842ca4431e443c2809ea43f14342cf920ca43b1e0c050521ba032028290cc3f70dbe1cda90bc5810b9948562cd88610ff121be4378344a39f12048e752138f6e11b2908c2c920c1483e28088310f76054a906c4ad097619ca905c4fb02ad482627a852aa40f2064902c78d0135480e3c1809aa403111c216881b101d47fe0b085110a2640d414551fd809247828fdc49501e5478e8f191f4a3a300fc8e851f98916038a8fbc7270ac547d6067817902a547ce1b18129824a04a401551f1a02e02aa8f7c7b70f2a02aa8f6c0cf02a547ae34c84c6a3d31bb430251e78d3216d28f2c5f70a5d478e8b091bea3c312f48c951df856602b28eec6990b5d476e3768600a3b313542275141819e13ec04a91d9056602b43c887b3002a440c0f29140a3b30a1c14481e507221dbc3da8156a3af46e421751d588ae10b28e9c8450a5547462ff904d237d473e02c902ea39b216443551cb8c7215a42dc84c90899472627a8830a38f01c415980b6917f13ec0aa4803900622fa8e2c183006e02828e1c46b0a5947062d185ab0ce546fe24f8430a37b1a342c085aea35722243125105a02a13ec8828152a22b1e7445e510580261f22881c4fb21f3033c0ab50e38b721c5c31150c9805e026a85fc501111942ee02c80aaa1230a54886507f83fe1daa83ec0590159402e03880b6a00f13cc3fa5001857a406a460c1ad10ca22c600480aa915f175c15e8626915701643c19017015922a60358423220922861c8914c9133140c85047f1805e1fc244bc0932175225604b90f89127024c871477180761dc2448c6af200d223601b90be91070a5488a48758cfa4242433c4192355219604b90c884371a9410d485f8d5641f2406c6ab20fd170635285c08b7f1a942df442d883210b2218c419086110be20c842e899b1a9c26646b98d4e402a350c6a10d711ad635086b48d6f1a8435b44cf8d4e133a38fc6a30e3d1c8635187208e371a8c38d471d8d461c72226c41b0899056604b815882a3025c0a84157812e055a0aac09702a9111620d84448897106c2254449883611220a9c09702a502be04a80ae864b0c3c1924327861e0c9a195c30f065502a604a80a88163025405840ab812a02aa223c41b088d20161eb90008137024c04d409f8126027a050c0930141035e40680d690072034401479d91421e723b9c8050ee51eee40287ba8f5320143d44799900a1e623fac8ab0fe9005645580148f9722ac3e5484190be210241bc85f106d07ae44681ea90c322344334825911a209242cc8b11121178645885e08edb22c43b64851916222ba417c8b110c91ffe45887fe8473216411c482d90b223023b7c8990edd207e44c881e8f9322a43e4476b91521daa415c8a9110520a645488508cab225c32a4827912a19523fcc8930ca9178643a85e08aff21842bf446d905a11b23fbc82b08d91fd6414846c8fa320bc23647c9904e11b21a2c7f906891e763fb83448f371fd41a242398fa208e20f5c7c903d5035e3ce80d68edb1e6c06b40158eda00523b9c77300291dbe3b780148ed71dac00a501b88f6025480d50db8842436a856c6ad2159418e3559062a0eb1ab483a50498d5a412213dc6ad04f511562118454889f108c227472f8d561cba39bc6ab0e6d1cc635587308927109424947358d561cd2071c31d01c5173e35685ce8ba71ab42e945cb8d5a172a802c6872009402635690088b9b1ab42e645d18d5a1742228c42308a1162e213858a886b108421a443b884210ea21cc4210871137e35784de8ccf199c88150218ec24082830c2a120c12e363508b8ca09710848254887892a14f242bc88710ad42fe0498177019e42fc050427f804a09fc0b551bb8532417a8dcc8110ef546de14c8226a337141c8cd5105808e44128dac5850055222642c8888a3670a6411251b18e32189a8d7c1fb01e146b60248437884212d421b51ab80760a5c2cb8770a353019c0348362a34f175c31347f1a1fa02041ba87f0a0cb419412e51a5a09a17fa3c0c8050f01468e264813109d5468621084b500aa10da8cfc5ef05960a1a812c05f21f908b61a28655204a1fd2112c22d003608928cec4890a2906be0d78362a337141433947b18f6222a43de81de908f)) (q (ReplayFast.packedGroup 6 0x50a623c8446a84f009400d810ea33301448cc822aa84b07bc115542389aa13a2a10c483094d507e2118474a83b04d40f1541b82e64df2a0cc07108a1505e2158fb6a28b45140b55415802e4a6aa09d08f06555046028810f004a08a2a07c4c9281b11ec9cb540b80be1daaa04c1ad2175501e38987110b5950160ca810ca80719ec35a54019c8639342cb8e6aa7ff065c05253fda3824fee02a843aa7f3016499e808283870c5c18e81c2a7d3033c01b93e902ad4f962a59096824304149f2411d8242047401553f7807602729fac2cf05a60d8a9f9c70b0a854fc62cb8dee9183405480b847f11814fbe35786a909d949f601d927ca7db049c01553eb863607dc8cd53e98f6e1e2405053e78d5a1aac31c53e58d3a0ce29f1cdd70b2e38529f0d19b0e0a12dc2a153df80b202a29eec3f907ea44429edc6c526c61bcc42888baa7b312dc8cd53d78eea1952977c67d25dd4f5636586f0a7a71dd445a53d18ffa22b29e7c03b218610b29e6c06500b235929e5c05901054f2623980a5278f006c14553c580e6114a9e1c05102111dc620c8770a7830ba4992901aa77f405c80d4cbfa4be2196809886497f72fec80d8cbea77b108c97a904f00e203228f8c05923e21e0a9ddc0c11c854ee614a8600a76f066c2b253b580e2413a9d9c8b102a54ec60bd84fb02a54ebe0c19383275b410429553ab89c211429d4c06508914e9e2eb82d51ed14e9617487df0fba1e1480b809d000202a2964c17125914b3e15e92cea74705cc14a809ea74311cc0b1828ca73f00ec99f539da07e14c29cdc7190aad4e663c6888aa1d743ac050539780ca111a9cad0a309dd47d627d91f4a7270a9c9c8c5e905154e3e425852ea71b1eec427538b8e322a0a9c4c02f00b241f405590fd01020f9408b82dd04661fc20a0c141065e04229c3c78b0f2e027400080aaa70b00941455383806e060c04d538180be111a9bfc17b26fb00ec04d51e5883200ec24f818301361e0c3c387890f92204c81f91e508614b2e09a8171019e03cc3cf9017202a4b2a140c017003e14240c6847502d60a04052537b81b64de61cd816aa6ef223c11153758cf21aca9b9c63126e309242e6536f847a09ca36bc02b21da090c1b146d58daa1b5c23a536d816a07129b5c3e70e394da600b802104554d9e2f791baa6cb19f435b53638d8a1c729b0c68106e242c29afc75707f618cc8315317a1ba1cc2897c4f5225d419604a81ad0a024c5c055503d8f0e1e14409903d20ca10ba9aec50308e94d6e01c9359852e02729abc00101354d568e685bea6a714f42a184f30dce1f2443b8600a1bf437c2b183fd0e61419602f877b103a0204041844906ea41928a1c77d22854d463ec87eca5c34b8482a534f84ba1f542cd534d8a0615929a5c5090a791f5641787d4a69311cc29e53478096064c052527b806249ea9a2c50f2687061482a5341805e4cfe0c0809aa67b47c43bc533b82f64ce627d852a8a5340fc29453378ede1e1a99ac19d01554cce41d84cc8edb1db43cd533180be48c601792308e131c2429d532fa0220272996c4fb0fe9483e067920ea65700dc04e5329a4ba19ca993c1c905d14c9680b87dca64711fc0d480aea2a3108c8a85321a02e4c1298fc01f01214c7628781c4a63712bc339531990f622043be87cd0fca0834176800b03a601fa98bc7991061430601a847b08ae42ec860842ea49b17bc92651ab828a042a3e8d1ab0fa14c560058082a057115c01a902aa62749242aa53118262043a819d0330419475e3c08082a05740ac2cb91d6a61f002403f52d18a1a4b42986c50d0a164b5a985c87f0fa14c263c08830a60f01042cb8430a60b019423d80aaa60713642285143806a10b4040849522854c0644784eca5ff140c97ec19322414bee1ae81c4a5f315542648450a5ef0af405752f580d64bce211904ea05f120481752f18dda15cc29852ef86da1ad2058c0b105660a22976c58708a94ba640a88190f4a1e0497480f2a37300fc02f845723714bae29f853d0d2a1b5433952e980120202973c0cf25494b9636f83f70e614b8e02c803f237349ec8dc9222a5c30fd40b55223807e488a96fc8510de14b762f9920ca5b701d42e6844ea52b06a42b79294a5b3144c28892d78b3e169433952d590f24afa969d20925161e6442752d18be611d2967c19d090202bc966c62511121e5a965c05908c94b26018805924f61dec3bc87b3202e1192963c19d21754b160748210a58701fc18f824f04454b062cb92bf8bae17fa09fc147027e0d8a95ec78521c944f6281853d0a7e12dc25586ff24aa44f290fc5e9243d4aee0d08894a5731a4c2d752b78a0640da95ac47d0f911ea63d4884ea56710ac4c8523f83de48fa8c1c2cd23054ac60dc81bb06c548262b79208a55f13cc23a52ad85c22ad2955c77b0f0a4322954c21700554a9e1a481c0a54b0684951c50102a546be8d7876aa46305f4918927aa18b051486252a180da01bc1b141af836606ba413c837104d4a7e92a8474a0cb08d4832821aa12f120c26684a7212e20ea8f0c05323c14a7627d819d23de054a94dc02104514a668a7902ca52f051409e8362a483108c9205295a5164a4e0ee92918f861e52835c04520d54a3e03a8362a51711fc9454465833a1194055528d819e03ca945c1a901554a2606d9287808a12e40a1810aa50b) (q (ReplayFast.packedGroup 6 0xba2670c3ed05b132ce2f48c598e261852624d26705221e2c3e795568bf313d42aa4449884640da19fc33f19f2120420c809519c2112228fc095062a0c4c28f4449a416413c62484490bf2106404a939f03021e2c3c193370f9e015c032906b1966093c063925b18fe31641489548a09f11242fc920b0832025497a8181266e019461e8c1d8a1e4dea224d1630bf2106404a904f183a4bd42248c16a09f0cfc67c848108320254670c4f5273e15bc0d48783202e20a43e48bcf815e18742ab4b9f87364e140b24653812a0c541898059239e1dbc3c945f9883202545e780592ac517862b6939a8a3f1dbc3c9902e87330a5caab433f812a0cfc28f920b22c610640c0933700ae312c60f8b9f196e525422885c90b86061c26c80db008a0c34188830f02820d8c1cc816b14ba144c28883350ce5147e20c809508930194ab1433f8c2e00ec20c8095062a0c4c670806508f61dac99b8783013a0cfc22b8bce867f0c4c20c8315002a20743b5880f0ee6194419f8653085a10bc224851f0b7e20c443585f90bc1338665b920b0076106404a83150626108cab2904f179e312c670805908fe13d43b5876f0ee620c43c187930baa0274aac80acaacb106402b956383024cda62ccc5925ea547463055618d3616b2aacc28f2ab1482e0bd937f217a0c54188920aa66f0c54189803b266e4df2aafc0450846036ca4d802aaabb1604804555b862a0c3c01b818301ed5566159946c8f4b1e943c490e4a2c700ec18a830f2706127c8b1548580a25212935c03b24d64e0aaabc313061e00e410851638306458c3c35451a8c251449be55558832225aaa9c49f260d554618a830f093e03daaa7c04f0149553618a830f2a9704d4078505b8312416a874c313061e43a2aa4c313061e00e410452c185264b02aa3c5030a755516284818f0a81550e14d8397058e0a12aa0c56f09ea4ebaa9fc84f0f1a4e0aa9ec2bd208d54ee85c91c4aa7304fc04847d188fa1f42a9bd191010954d602c928aaa6713d429655318eee22b4379552f88ea44ee212913aaa5b4f740de52e782e24b9aa95c135251b05c4946552980fe002c10650e389aa47648718568a5bb108423a915f25b9549e20d84f508ee1f22a92c38d2145548e27a852eaa4313cc9d7551f8bd20a1aa8ec47f25f1546e0249192a06740cc217539788ae4e5a21bc04f086d524e0d4847f0ade13d4a49551989aa13aaa8bc47f0155475e8eb8818aa2b13d495a551385220282401c3e30d9e0e4c401871ca11f53f484792eeaa23036c0b2550f89ae15929b3c2cb26cd543636586f2aa171a1c19453d58cfe4f52a20c54b28815426077852328414f562fd93d4aa0f12e429d55058ffa419aa81c23304b954063418326a9ff1a0c19454fd8cfa0c9aa7dc11f037953e636590cca9ef1cfca7ac6c50e3d47c68f890c8a9e705d4a4354f18d8a0f743f38775117222d438f856f0de553be35a86f329db214444e549d890252729acc03b26b242e498354eb8dfe51e2a3ec4fb28fa42f404f54e98e1614faa73c6cf0e3d4aae01780592556020aa72c37d0d36087c19c54e3a9c6054a83bd0770275538e23080aa8fa722e43e954e18efa01faa6fc00302a5537625c84eaa9b7092416c54d98d1a1b02a49d4930aa9535e3cc885aa9ab060404f54d3833a05cc05787910f0a1ecc04d800302a15346023832d04de088aa67c2e706de0ba2a66c2a327fd532e0cb9124a99300e493354c78a124de2a62c7110ce5530e2818566a1f714240c790faa9830a7411254bf86c6460c1cb8284a97b095c14882eca8570e6c0b2541d8ae61024a0e537b830e4dea02dc05b285552ee02d807e896714fc29e84750e221c0c259913aa973473c15e9324a81311fca045325a64a0b9aa5bc197296b012ca59c2a3014952c62388638a95f05fc80f54ad8baa1892a55c35d04e152a62f78638a93b527405654a789aa50caa52c39122e9528e238802aa76b108c9da54a180c2068c055533da67a0202a4fd48b0b9945ae00b916aa93b1e5c4448626a93700842db8452a93315c40d487191559525e02391b6a92b01ac229549390b61e640555491850a523e012816aa91b13ec0ce8154a917161c143548982da00941425487833a077c3df87bd0f66405c05780a908c200240a954858666088aa41c29d20bd52060c387a0a8ff09a40f68222a8fb05ec0a9547b855a17a4a2e54798b4e16843395477849e16341125475846a17062bc85c0a8e706a49fc5471834e42eaa37c0710b86114aa36c39b05114516289839f228951ae23d945ea8d31e1c3be87831036017c23c91a38102468c2235467854245caa32c5d70bbe4852a31c4fb02ea054aa30c03b085947362bc85db239a42ca97cc4f51052405c2b7928b0352015c97c545f9036405c0329397015613249db545d83de0e6c145545b88e618242a0545980be1122a2bc6e70bf9515614a809ca8a7118c14b85fea8a305bc443510b852a442aa27c6db262d51360c092058a5a4814427544b8cde196c2c08439098d4eb69d680a0a89342f404d5447813642f40aa54458302510e9d6809ea883046c35c543f8d8a1c6a947c073251d4d2e0c6934aa87b023c1c4943928770d7413c5439811e0e240a4543791821e0aa1ac1b502d950ce2818562a863050c278542f912213a2a16c05f08ae0202a15c05d0fe5) (ReplayFast.packedGroup 6 0x57161e98672ab87036c0e055c181ba32daadfc19129651d4e20486ed0ea556060cd81cd2b0107c60f8858aab0356048055411892a50428fbc4d123ed56f6382853aab77066c0aa48278906209ca1055b98bae1802adbc229004a0442adac111004a08aa91cc579247216faad9c33328210cb60f7829d065a08aa988c1dd01964c42ad8c6ab0d5a52a616a94a89737175c5cd5113804a032c8895249812e14049249570ab5f0f1411455ad90fe1812907c097241d037e06f802a973701042cb8293173556ae0019462ab5317543004151819e0542137c26f04d20d8aad3c52b2253032c89455a5830e05aaad1c2e305be2afaad0c11f06c556760f7959cab3f00ac06c9182ab3b0a74a42559b832a14f2accc29d2231565e2b08768a38f0ba40cd91c6ab2b0a74a12559386665012ac8c175006a04d40679226a3db05c48f65113a2260562ac5c4fb2b15563e0f190870a6149c6426887f23d11ee60cb82a324e11ed609a92e70f721ed4ac6c7cf2a531df4a94558b82ea14aaac4c0df06c5561e42e8574ab0b10242b881deaaf707bcabd51d389ea15bc0bf849f23a5560e28181970a7955ee1cd829d050945e609a92e702e2033c8bc557790fe180aab8c1a10a021552909c0970a02484c973512b85460e6c0c593c922560292ab5c17f2ad555b606d8187278555ae24f9208a62713d42b793129837025c60d55698a1e55a2ab3c597052617faab1c2a3156d54ee2d6869b0445516e20482eca7b34e0429e871123354e0629f93d90a854ad60be8173030239ea954c2212551490e00c9242a2db06d48b680b6a4171ab4357807108a94666a2d8614a2c7028485c842ca12b13ec27a8d4899673d6424f8e8e98ff54ec9114c7b80da06e426b80d9027a04ba630c6ad08a9314e9798d90989306049044c3588f24e0260dc5010f912ec61999199044a04c41278084973b0c241124af9826a49ec00480f0949709acab5433f8a0206840aa430d863a0c640b5420f854a083c19f42c98a124dea107c2c90076292c2c6820f0e26320c6248af91762169c2d08c1b01361e0c3c39015102610c424a8c350e260c345ce8c4ba33614ea61ac495062a0c440ab84f30a75306e2c6871318922be45d881730b42169c1868b9d2336194c81b839d084a559a5d8c03b186205ccab6809b03421e1c63088130a0642542184af98b1a3124389803b0a12551424a843110321e34a3d90e526f6301a107cc4b14961634164820f189231fca3d9163149616346248c07030e17a4a3680b5173d083e189830f007610640498c7b186a55dc0c0939f01b6061c99b927d0f161e1c3e78813086212545d8820f15f2314a5d8c057049e01ec8358bb0949732cc52592b51836482c8b1957118614ad6525957b0f1240fc63f81812569306e01d956301361e1c3d18c5b017e2efca46942518354ad6a3d92b4ab030acc17552b5a2c6301c0c387a118c213d42b7852d0dce55d2645c0db030e2be263fd47b18b52be602883330221292e63f8311061e0a44aba8ccd0302292c1db83c915f1292e188830f14960ec45264c7f99660b2420c809318f630d4abb939f0302061c3d087830f1231fc81f84f50ade14b437386150c76175495a8c8aaaff144c91d4c4b9896482c666557d88121bc2abdd47b273e316aabcc22b076218525cfc5e9173d55de605916318f530d661a920b18f555d62f48614aae711cc30a557198025096028833328490b26164833eaadf00740148222aadb0c54188803b02e651240a8556b865a0892ab4c0db02d9559632c86690b655426357812b06c50b262f482c9050e0084a848315062200ec0b9809b0f0640540a8819b016d558e0c08173188955460bb8150a36311f48d8554d830249f2a84c2c928da312a19fc33f17e553f61998224a067010481954f18e7a53c2832c47f20c911960b88464a53b05d494e51ff88e647fa8f1c03f23c5441604b9104a9ef1a24a84547d82f651f2a39c47f28e5498e2809262a7d305dc9f454e7807e5542a46c0312a9943a601990e8a72f11ec9cb508f86da423aa3fc67f2005519e0ba948ca8bb19e435b52cb80624b2a0a0c04502814db61fc936ca45b1064916457f883e15fa06bc31501ad07ae18981eaa37f00fc8df4875861e21d29d4c36d29f94e16023947ea6cb0f74a7b528588f64ea2932c3e329cd469614e945ca2070db49b24cb78a164a125d7c17922052e6e8d2842e8ca717a4a33451f809e464a1e9c5f124c904861bf8120867f0cfc01d8419061a17a4152938507a6333438986150b1a320c624851f196e108c31d8cf9206e194c2828507173651e45d7451f8832019428f863b19f14e1615285e9014e0c341e993850e2618542c68c831892558c03595692aca011c83094671152169c2d0839d072e0b641af947f28f2466c1d7848b0a8155969c282a50bd21c4c30a858d07a65592ab4c5e9061a507c282850718ce4184a3c86310d5e1152ab3c30d18622e74a3c5563996e4e142f482a50e2618542c683d300761064032847b2ac60acc8309565990631246335557a0260562624c03b18910f4e15285e9270a1c4c1e9955718950f4e0c7839b28da0be41e95557862a0c440b99556aac7025418a83130ede1e4c056528983124a22aacc11f0389555e0ce937d217a05429c2c33f1999499e0d4925b8ae21c642ac504f8812)))) (q (q (ReplayFast.packedGroup 6 0x39ac7b38d9924fe443402c81310f061e1c9e790170efa204c24a93cb085e0dd412881fd0ed6121408a928b0eda3fc423d95191fa91db696394710ed94aae0f9828ca49711fc99e4887818e19140a8803b1b3239ac925824f27964aac3bd816f02e606044088f271fca10b42848886a497054492592ab24fa080c2c6963d1ecd492e0a8817303023c9c1648fe4a0ab11f42b784f520a9490e0b98f18a33f07dc08f9328a3330674a315163890214040d6939aa0ab1c642a9503d8e264662803c1a9260931fe0c3905482a3031c0a84c5d862e0c6c1114c5b85923d62525c26d2b391fc61648ee482a303040a842a9831e531a0a8cc5b0fe200ec0a88d250ee202749e7858d0f0612545258c7f1b120604154833319164da46a592831182314c6bf4a4b80761fc462d8a4b1a6e05f462e91630dce4d9c6cd85d721d5317627985091a9630160ce888c9497316c3b8858d279e125402882a906660654ada415198b61fc401d828f14962f445e98d2503de0a14abd83911a9605cc941819d013635fc3c18c05202a054469b4a4b8566316c3f89367058a0b1c6928d9b18ba175c24087f117a62f4462d803b013649f43c587830b1a222480b8a4b0c4a406c057964b0b7235fc0d496491b21316e3f8803b2c72316c81d88190f1a028462ec173030205f46a58d89059234da62dc7f11ab530ce14d9666980b07bcaa1959d04ce108c0f780512b3a09ac1b1928f2bad2ec61cd946d050a11cca474af9884e161c23a47f1818230cc01d8c05013a1e1c3be8783202e1dc42c6886705b62ec457c8c5b00b249fc91881331846307c75a87f12079316e71393311cad2be601d809d0f06405c9e7849515f2016493f928b246204c4a8c8ec68fe3016424094710fe202b257cc03b013a1e1c3d1877d1c4e05f41818af897633014619803b013a1e1c3be93cf092a1dc42c68bb0986700ec602809d10ce4eec4338c6718d60b6c01d962d0c7e3da2618c3172be10b2e1659110980b30c40609367051e0b6c01d8c05013649f43c3858d0efa1e8c57c8c5b255630cc127963698b750947134c0583de4d9c147816f02e606040be8c5d18b639fc75f8c211da23094abd839b0a123014aa182c502d609acac44c5b80b200ec62d824f01061dec4089633085d317671a8e5d0592389a602c481051e316c0be817302de219c16d803b200e3014600962d18b9401e01d957b07361424159816b20fa490c925879098bb12042eb8867012610646028c012cd9316e0f7948498630304147886705b600ec721805924623a3c6188f69059617bc8cf9667051200a47728391223a05cc0ce84f3288d30c643385d7186230ce2eb805910ce00ec0498419266e59ac04d4c318902024c20c8173030230c462d8c5d1dc24e24803937a9863120401d82c9186230ccb168093083230c4619966da71220443fa84f328a159ae3c588892c5a1204b104bb185522ec257cc13515f15856127963c95f30214b0a8af8acd34fcc7b55667a6f611cca36566591721c7a8d9c31f2365492e408924aacc7047c0a4566186320c6c146565f85360a1a525c2a9149559766ce965b88ae3f62b2cc5971ed542e68e290b9237d4cbe9978604acaf11fc3e455adab5a1e2a236c46d2cab40fc2975653856655eab28c66b0e29593e249801f08a159361d8828aa92f09b4a4b4c7f9a6e31fc6c4564b97a62f441b15649a51e137422a4157819e055ab23c5d70bf94cf602c933cac8b009400d8110a7131dec3c89388a07b00ec81e56438a0651aab20c58d21e940f623d903ca4ff44348c8927eac7f58b4886563d855253f2b1dc6630b5958e614b8d5aac6f5674768562d890201643c18787202e1df405580ad2c5a0202997c03b265d58d694792f2ac671634a125631aafe05b2b17c51d0f9158b608b83e50fe30afc3f8562b8f0a2044a285629828a12fc27856278a76427e25b909eac4b06048bf562382e60684ac2517f8dda45fa988d60103424c428b1c03b0a7614fc24a816f22c5588635186a50c45587e284818f0a7d587669d849f1b1955b6199956ca2ef0a3489f9176a8231634a08561b82ee57ac90e553784ae54dca64561988fa55c2a99c56f2a6545b6287916cac2f06542a15615849e584e18f8224a7e706549f955c381b2570ab08c1830dda43aab07c4572049431602890c4ac1b11dc60d560b835e402aa24c17328925802b04c40903c5151e31185470a9e07720f0c57108120782b03c5df09fe1f22b02c2490ba1580e284816cac0305cc95255ff839a0ba2afec6930b6941168229454abf7151c31155f982865722afbc143097213c2afad1191aa53d4e1488f52abe717cc14355f186f60d8aaf7c58d2b29478e27d91e28fa3025c28087d0abdb150c24a9306abd711f460d55e9897e0cdc08755e7abc64e348fa55e58992066c2fc55e389f6127c0bc852aabc344ac6a055df8d5e1aac2b455dd8dce12542a155dba20e1b7439854658bba5192aecc6a909dd575e06c802aabab175ca8a55d38dce150a8adc1a122b64b9aa52c5d52949055e1c88156aba3175c23c87c8a62b175c23c87f4a06700d481d85970526095c40c90330f024c52ae7c841099922860cd88a0a5d300d409a9223093e05fc97455cd849e5672ae5c3f10e69570625795c0ab9312e4ac947538ae61d4a9ced39d1029571e0d085010aad) (ReplayFast.packedGroup 6 0xc488542b185624ffa920c04b24d944f6b8c8dd70bc632ce02582a7032202922f1ccb31eb23a3c0bf85e29967030c6ad80bb1c8631b4634850324823a3c6598ee5031a44f2920d347032658f2659d2cb092a560a2f1c0bb1c86030c6ad8cb31e8a3a3c09a8059018a3cec6368c69209619049868f6b248e58242f187bd1ed2405c8174cb39d1e145c6368c6919664ba496584571dca3d44287948f23b2108c920847506965ab2b8cc09b02de5c6499f8f58ae3331b4634913cae2f00ec20c809309f65c5a44bc4fb112d5c5e3e487832dc95c5600b8075242e10e2b89c5e92e2317c42d7570fa2563b92b86c1b50acd5c2e2c68495085610d47a25709852a0274995803b226f3a3c2618f44a21746b46ad4883852a53543c5878910fe40fc8ed846b2c49211e4418e4309023da4423863f1e75211e42388831c8612047b482db01925c2c4418e4308f63d442408f69292a170c4238dd708fe3d8431e8f6b084617d48b28f450076442c37691371eb1211e4418e4309023da40628f3b08fe3d8431e8f6b2e123d6423d8f51084649e4772819d02ea211cb85c63b1ecd211e23085730812211c8bf57099106390c23d8f51084612047b4847f226e3d82441c8831ec2030479d80bb1bae5c247b380bf1ab600bca2a87890f861e2c43f829508fa3da4231863d1ed6442c8ed96230dce3d64b0f8ee4a2cb20d48ee951a91074ed4b848f6718da31a47a8847708f23d847b4863d0c7e3dac79d80bb017e375c6ad8883052a1b9c3768f590a06551c8b284951e8a115c9e75709ae123d4423c9706ae134ed47b0847d2e0f18ec7b45705830e04328fecf451d1e47f46ad570385621852b80c57b0bee1b1c90a56ffa61a491ab7ec457277a3d42a34c49528d15bee7ac87132a8d5be62618f58a3f717a405d8dd7005e5be46368c69248e4c348f08e8f086a033c09a91faac7b58f429f56f982e65bde05d8dd6adeb00bc050458983164492122c2450b12173ab50c19d2609470e04f878b0f1221fc81f91c30c05567e0f7959e912f05ec049841926fe225cb50927cade71d9c85156f18e92423ab77c32726a20982195c36b01da0caa8fcc051066608aa0adc5e50b1503f6092815b01fa47e2b76c49704595bae37690f0add310849ae56e7adce38140be8ebeadcf05fc0c08db2a537011c94d809087271b3c1c956e582f6026ab04c5732c11049e247812701c5545e02c9516adc70acc14d8284adc30c6c18c829905095b7e0388452adbb1ecc0a9510fa21e02dab6dc257208d340e15982bd1a055b361a9834706360c5cb6656d98bd25982b6bd6d119e55b5618d83192499340e18d83192222340ab69c7eb11795b46152939186360c649c856cf853e5b2ab66c27904455b2e1a9835106360c64142828b0bde0b624f5c9eb039e071c53449eb9432072c4f5539386360c649c95603a0324df298ec319063a580a165c31b06320b2a186c35106aa0c6418e8165263a0c32990d3210f0559c6159911084db09b4b3856c98e16551ab63c18702215b161a98351068e0d54b2556c3831a5ae2b60c18f2d715afe341950cad7b052c0cc56bb819e4a72b5cc50906195ade0b98f08ab4b05ccad256b58f7a0772ad2d0152bd6004c952439f81b60e7cad256b3aa2a1e0ab47c4b52a8e5a3c21a56b18e0614eab57d0e50f1240fc3e187870f461df43c1817d012600c409a85d7189215bca8a9533093212840f1841f001a004c375877700fe03c43f3836f064d5ab62c385cc8ff320943fc56ab8d3619cab54c1dd0bf220a43de56a782fe37aab52c29b24fd09ae269826aad4704d407c56a18f061a1424b94650f915a7e0ca8540ad3b16ec32a569b82e63bf2a13c1f7284d5a6624a851e84d703841355697836a02dab4ac4d121bd5926b248786ad27143c0da8564ad23038465b48638eee218c2ce568f8b1a515ab37c1a125ce1404b37568d8bd2491ab45d547196e1c0ab44c1a1217d455e8ab80b6ad0f115c998568581b656922bfc4fb02ea45fa0f4c1e90afd591e3769646ad070a6ca36527f8a12063c93f5681a4aa3162ab8d57125cd59fe210804921d955c6ab8967d8f76216ab3dcdef052e3d12b3cc939040a2512588cafb156a08145885677acea36b401e8dd0aceb00e401b8e88ace7106c9095671808e3172b37c7b310a6155ab36c47d242559ae2358556ac93204c21855fbabf61f22921c181248558fe0b98f1aac7b1bfc386860d2a5d4a1e0ca9286ac6f05cc0be8e80ac6741bc1e7562d823e0702af8d5f10c2955460679550a84f16cc34d8699284d57c61d883b70211575e389961ea98b1c2cb0f47038e065312adac17d02e639e29c4c333271156260c081731a8d4e260289388aa3301ac83554c7aa3a364aa48c05924f5523e28790a125e606dc9475471a63a05aaa23c3c5021d50961638266a737590c3c1880f28a109ae255849284cf09ac1338362916306744589462a71310bc216858d092a56d29a7c4b927e54cde1d4816c822b191408a532980d6114208ac11502a239ac0a89329018e3662994c1511d9e016491846d78dae091c1b1527f87365242118c39b02d907f60fe8230910f13e4296476d80d6024436084f0822b1914063888702a200ec16d811503f233c467a8e6b1b3258fc9b38ffa846308c42be934e822b221c0728151007610640498cf119ea)) (q (ReplayFast.packedGroup 6 0x375c05c8f610986225c77244c38312375c8fe8f3b0312375c05c8f61108e31b463484571ea23d9c7ac956b108a4be42614f6788460634284826b08ea0a04975858708a53cee01f81891bae02e47b088470186356c09a8c671c8606a499e4c6783125bda44bd2e703421edc3ca91fd0312375c42390bb098702ec721418989863d6444b8f45273e1e0c80b84c31eb2062472180b91ec2211c0d4930525f23d4244bc8970312390c6338d5b00b2130c7ac80b91ec24e0c635c783202e4a2a633c4c31eb202e47b081891c8601248c984952685130e261803b006e44da2f1c0752d59130e2f18f4509863a3c8d68d5b01723d840c48e43176306a4a8b87f1a57a1e422f1c0b91ec2062472181a90bc6031c6ad95170f221e149be817317623b922f1c7f101723d840c48e430352178c7a89283260a3b943c892890f0a439474745e39e7602e47b081891c8606a44238423292a01ac6338e8f02fa43943c19017118202bc77285e32319319e83595f7048248a23f8c1890357026406441a58a1258aa0c4c1891e8a31b463480c11e7606940d58f59098612d47479193086a05f400b858d016e1fc47b386070b4a167c8cd92468fe30a549d388928357030479d81891e8a02fc6ad80b91ec2319c635818126821e243e1903f189212548c980531d1e04d4b048f6b0c7a3da432096af1ecd06960cd81891e8a02fc6ad80b91ec206947ac856f26821e243e194af112d06960c48f45098612d47479193016a05f400d81a5051e0a54a8f8f66834b12d421a858d2326006c2618e8f034a0a1414686110baa224c7b341a5833602e47b084c31d1e42fc772850902ba449a0c4c18903023d640be81730fe23a3a0c4c419017e356c017809301723d84423937d0f061e1c3c48829102640fc0c48f5909ea1f2405c8f6109ea356c4238c6718d64eec295852d0d02125c3639701085e115c7a880c12dbe506479d8275099215540cd81a50356402c12493730c62485c2bb8adf10b2096c129879aa77702e42b78f6083134eec74784b926fa1e243e1818901823cea0c4c0b91ec2062477296232cd1062628481890a794eee9be87890f861e0c80a80bf1ab602e47b093bb27fe4b9cb4381351dca3d440ee850908465b7c0cd8475201618d631a82492d594ffe3c588890f06106405f8d5b012602e47b088470ae25a1c7b58f510c7a1904b6f8f691ece16e42eb95faa7774df43c4903f01723d84ab58f58a68731240c092d3109e000489ec78d267d316e151954e873f144c1cf4bb1a1ca4d0462d8e8e89b705bc5d840b989b63cec9dd80a709b63cec05c80c7018a356c6eb8059022a48c47a28897a3c23a3a05cc8971eb202e47b384db1e76031c0628d5b1bae18fc323818126823da47b5878b0f12175c376857310fe40fc2fe970b0a61225e05384db1e76140c44b8dd7018e356c02c913d0c7e191c9a18f4508ae3d4421184d508ea4b4486f53438a0612d48fdd2472a8e10d43499712a27b136c79d80c71ab604549189136912f136c0628f3a8bc70af42f78f6889b7225c7ac85030bc6375c42380c30176356c721805909b63d4489e8f690bde5ba47a2845728be1de493d92ff1d1d44f626d8f5100b2140c2f18dd701723d9c8e782bd0bae52743c98717103e158c2649397032e0a8caa78f4489b70164281915f0bc6375c6368c690846447423a8f690baa0af4a4e87172866136c0cb92ea912f178c6eb80b91ece211c06180bb1ab6390c04a8059112e448c89e8ee502ea4a7427d801322fe1fd47b585d70c7a3da244bc7910f7e225a8d1c2bd05d144f62f1911fa256375a44bc5e31bae211c06180bb1ab6390c96390bb239e3b940cd8f690a1e4d0c747813502fe18f4b048f6a8bc7178c6ad80b91ece0a5405f8e43112e3d149ff809d0f064bd480b8f5120365a8480082b31dca3da4287839b223d225e2f18d5b017e390c05c8f67052a211c024883523261a642d78581292a3d440328897015a1e443c2970929aa3d6244bc5e31ab6108405f8e4301723d9c15e8f69223a18f42818f5911063daa2f1c2db01723d9c14a910d0f061e1c3be88130bc63d1440d802f00f2026406496fd291e125442393b51ea2017c8d145e381723d9c14a910d0f1621fc3c1809318da31a42f18f510836225c7b492bf2ba2163427992dd0869225e05c8f670c7a3dac4418f592dd21754b4745e385b602649de40b98bc63b9489e8f59112e3d1405c87870f461e0c80a9017108e22c472180bf23f6356a89ec8971e8a108495b4897ae0e178c77280b90f06405cb1e8d5b112e115c7a893b51c86191489e489781721e0c80b85e31dca58f46ad87871026211c6338c6b291e12549638e430176375c44b96faac7b211c05f80c71c863cec0ce92f6a7ff00ec9ff548fa8c210b49ffcdd7006a47f60618d5aa27b473c79d45e38bd2442c7a88c1d1d1e143c05c8783202e178c9238dd71e8a5a1c6ad80bf018e390c79d90012e0d442e287941e817344f48858f590172375c9c1803b005e47f205cd13d005a4ffc052910b1eb2000c0008847291e3b9494e8e430172356c01881911d1d523e89e802d27fe02940c285e2a7ff442c7ac828f29aa523a885d13d27fe58f47a282a7221558f601d948f854e375a9ffd13d27fe3d1401d803f1bae4d1c74753ffa27a4ffc885cdd7005e442a9ffd3471d1e) (q (ReplayFast.packedGroup 6 0x5d741dc83bb074a0dfc1f08181066a0ccc07d810301320eec1d2837f02620c5c66980b91f12420cb8f93bf2a2248ec6c483ef03e90f8652a8a53149a28e433c83770d6e434444d970914b10b16aba82c5020603ec19983e1052e02e21f0c3e11f260a4405c43e187720e942068cf72ecd0b16162957506fe04c418f973b14f23b3c01b918507c129e61bf8149011a50e453c4a7b806e0f82162d75d2aea0dfc1629439029202347f28a79852e43d405c42c581325d74aba83a5020603ec1998ee514f23d6c7c582c5081a0084ba54a7981320ee41d282972ed2317cbb54a75aa225a14ba28473016a0a22530ca7b14c229e453a93d529da4dd2162c3b9074a0a4414b8cd71f160a1420682c518615da67728f36a2af5da435483b9074a0dfc0a4810301f6455cbb5c40d2ecd455ebb4809907720e94064976b07de0fb48ab576b86fe1d9c20a57698d220dfc0a18339008e023c87a5767a94630c2bb2c5971f255d2ebb2829719ae5d2abb2cc5f2e95528ea5181f3048e0a12772cee51c0e0a4c6ea523bad0a0e7c91d54a383e6528c145576388de00aabb0c17d1d5507d62138317186246a40fa802aaebf5c3c20a575d87760ef42a1812107760ef41d2853f08e6447a021c0430149420e841975d0302371a91cc23724715d760ba9082aeb7049c071848b09d155d61de83b92ae95d5ebab8a42a4d311c430a43e183064e0c93480f8829b0f840a657598a9a0fa4a7a48f991f200aa53aca750e8e29e2babca490a9a28babaac67b0d022a1a45bc8b70d655d4e1bb9402aea31d1c39e8a88ae9f14842158fa6ae9b0fbc0e0574bae9630c2545c74115152a0653f8a810e762a0aba5c2c503e6528c14641ed83da089aba4d3e31bdd5d1e14c9132ae8b0fbcb9f574388425d0630785acae7f05940de573d81fe0522b9dd0db029151c639d8ae682cb51c40b257398a4e14944d752398c3e48e2b94c45309bd08fe11f97289baf08f405a8dd6a9570e24a1c808f29555cdea358778a1a7434c2b156b5833a2304b5a513da27a213ab9ad2dd0a3d5cce0bf92d2ae631bb489753b7812a405c3e480ab09e64edab97c7992a69492e0d4924aa4af00ec92b928aa737140c9cd572d8a12507a92cc03524b244328b3d3410302459ab95c1a923195ca611d802aae4f1b6c397503d832a40f2b7cc5972df15c9624f93aea86708f416c53fd80aa07bc8dd82992be617c48e093fd0ce64b7e34e822aa11b140c26a92f3214250cc039908c842719f497792df1139082e019807e800b084c002820aae4702e4b90cf8904ae3622b8fc5971f4d416632c9058ae3b19bc3348514ae37196433485b4ae3306a40ce8f1eae23081405c570f86ae0d24138529f88424c3494f552f830a449237fc6ff0c121c34a9751439022450a97cc47f03024be2b85c17311821e0ca0d508b834205cc845941aae131ff41c95013a4a6404ca0457078a1e4282141c28302d95bf62eb829711255bee2f88702a3cb024c27a847f23c95be614b8c68a71b43e49c695e2adef127caa056f38ade4ebab75c4b72a8d5ba62f4864885af0b5c05b56af8aca15a42868f58ad1f1a64263866f20a54f4636586f127a24332b3ac2052de1356e7fe96591f751be611e8d5a8deb1bd432586f8acd30c5c1be8362ac930e8c8bb563d8cfa4294977562b86960d748f08148ac5310842cf924eac1b01240358090abf7095c05c55e98b2e02e2636c74318d9574635e9628ab5f106cb06556980a257a28bcc03122f12e7e1528b9e8503008c14048af890222ba970c3872de51a2606d92e086571a24195439387c60e4a135c51104d5553e01d9674a6db047c9b6514182f24502259c195096541fe01e907ea35f00f48d751cd8b2a4732896c041225943fe04b90fea5d711cc97555098db611d2a47c78326f9518e3c887852991517e28792dca7ff033c0bc8cbea77f095c01794c9201e1e1c00594e0a7771b8c3395357a1124df297cd2f929261e0c9ab51558a1e06d48aa53b988fe025480b87c9001a4a2a9d3c5d708fa18929b7c41b2ba144160bd8481033a44143c1933f0002000c94e532588424472985c1b7074255a297bc19d14694af62eb930b257d4abe33785aea48f175c9dc522988464aba903c4ad232547f614b85d72dd5463624092f6a2e718c482451378a1212d429d84350d264684923860f2e21449e30792b89ea70a547a9511f853a45ca85fc03901393daea3587829ed30efc1d4828a9ec356bc1134f598c663d461fd87309e8b4fc46e84f3ba77e21da772c291052a3d6a747c8971f6d390e1f9828a9baf0fe416c4d5b87f25422636c73b0e822dba634c03b2c92028244bc297052a3cca423c03b240e10c23dbcfb71bba0a4c6e844c3a64a02b20c4c2f526dd02e60c48dd701723d846368c6909863d1402787b71d1e211c77288971ab604d48c9904b0176390c02c8c671eb2063428484b1248e160c9754c6782fe4a52423c1891bae47f405c8f610f6e3a3c2618f450312375c018969922f11ede2618f452df202e47b088470f6e3b9244bc1890186375a423c189223d130e0c48dd709863a3cb8788971eb202e47b087b78312375c42381a10f6e1e546338e43217647f23dbc17501723d840d0856f09ea06246eb804b0f6e1f0c81f946303ba14ac0658131092a06440854897831252dc6eb44c38312) (ReplayFast.packedGroup 6 0x1fb255cc119027519b634083290fde1dd441b88b5094e193c37945af88ae0452231c45728b10c6ea8e878285f3175c240883084ef4064a8b426d8336438a110c7192cdd085eb4c92ca817b085c64280bd2da233cc14a8be5017a085c14780bb2d95085e05e8645018a085c5f2829719e5085e32280bd051e0c2405c86710cbe0c6c18b8223044a01542d640bdadae085c18185f5042e19c432f831b063202f42d785ad00aa317205ec3470cbe085c32390a304da02f41a98317173a09dc17c822119fd0be658c8ab92e222bf2110c21704da02f41a98347062e2e7413b83510cda0884323873105f22c7457f971115750be610b826d017a0d4c1a38317173a09dc3a08317162202e2136cb1b042e0884338866d0cbe0d441a38bf50c8a191c33387312146317c13685af106a33cc67f8463162e2c7458c861f0e862bdc17c8b0298bf0a6c10b446388c602e2455c8ab2219317662e82f505092fd61a98217068e0d4462f8b1b06360d5418c8bf52c962f942408059221a1e0c80b96e30159317e0628216989b0acc1464c318a364dba58dc22119f5294e2049056842f5b446798a5317ca088458d8cfb0442199c10b96df190a085c05f8bd10bae024c017909121e21e0c3738ccf19724dbc279853b161a12d464f4b1b81260884333821706320c74a6a87832dbe33ec2eb8cb926de549c27984fb19c650d46264b0f8ade17e2586c02f08ae51a49e74b0783422a1638c85711559294e05d8216898700bc529809c842f3214261821694f3443480892be89870884333421784420d4c1a8834706aa29e467d8bf52c960af424091cf00b2130c3c882170f0a4434b678be494f3525453c835306a2088416c8cfb17ea32e4b6c82bd017219c432f85af19e620d464f8f3b258129e653c8047053a317253cc221049e0d1c1a982790cce52546428cfb17ea103c65c4a59857a12042614a578e761cf45974a558e76084a529d1912c1d1806385853a881f019423d82bd09850b2e29286f2844308849c98cf3059618f467f8c85068e0d4c207827904420d4405d841508125b3c338865f042e16bc05c8ac92096118e2cb8c9e882740ac05c440f8186088631f8c850c7e103c1a3835304e60a74110440f881e0c6c18b8413008e0a7411144138c7618f42078cf30cbe19c42d7883506360c645f284130f161f8c67f9671209d104ea2a90bf00763152207c63d0c765b542078cf317ea5b1418d831900b22f94848878b0f0621fc80b841308c659c483e4413a02a405c30086e719fe476c66796c1189a502467185030a7e06542328c20881f18fc6424221adaa5b2a10bd5fb2d89040e3c58a7510fe1254ae9860481f70f9408b87f2811b169494f404386fe023420980430292040c08280fb066629dc34d83b9074a528c61883ed14ad02263a386a08087104c04683bb074a0ef4529804314aa022410b821f06661ce434d802708de53a4530816b03da296447d8905120e23d447697552ea61484162421781122954199808d0442085c0218413077a04c418f802b081e19940718a77092a587c5f38cd314f6309253bc6af09d1103e52a808d042e0884044802b14a60e941dd83b9011a104c52a83330442085c34d8317081e160c145440faeb6038420786730a2605a453c8a77038a19042b185ad09c6464a53cc6730a2605a405a913294ef038433985130e4607140b4404387720eec0214a758076430c2184a5386fe294c52a4a61884a108429f84c694b323fc9544a53874a0ee45294a57ae260a2252ac37f011a050c8374a53a266293e1f682f908291ade1bb86b694735adc6fb475dad3637aa293c3f10e6510ee05280c88827023434d92e0881b0fc43ae841487c32934b538dac83db4ad42068dc302e236ba0bcc6dd206104866df8deb02f236b2046c1ed020a04841bf94390292023487a41f582ea4bda0f6ca5507c207b4081843b066607d4bae957507720eec1de8a4f0826385429382f72cce386484186ed1509149e70c8de501721bb41498b1a8827104c6f28e15017237bc1498a39161a149c5294a4f83da040c199843b03ea55d4ba443e183da050c52781ed066607d4bae95750772295c05d83e11baa343c0608de11dca095c55b4a5783da03ec08181f52eba0ee41d28a5517c65dac0644a5583da040c52a4a4f83da040c21d833303ea5d74aba83b9077602945274a519f525c7c7a04a4f9c0e37ac2cb8dd494732c1c587842b163510360bf81751b4d07b61bf8149011a0eec1dc95752eba07d4b9d81ed081a29547038df11b6a127c0bf8a50881b0dfc0a4808d287228e40f6837f02920234b9d81f52eba55d41dd83a5077a29547038df11b6a127c0bf8a6114ed07b61bf8149011a50e40fa8a4f03da103487a80b9052629546f241ed86fe0524046973b287207d4bae957507720eec52a8be71c0a36cc6f796e71862127c0f6974914ed29561dc83bb0149293e1bf8149011a5cec0fa975d07720eec0528e051b6637bcb73849f14a128e634890f506710b16a76950c83eb5d741dc83bb077a0ffc1bf8131058a07d4b9d80992dce28e2526c18102fa3a9a51cca4f14a6295c528809f08561e247d387c30a42078a0fac2c52eba55d41dc83bb074a040c07d833307c207d421d8a3914ea490a51cca4f14a6505c52843e1811e0c1413a41f58616040c21d82c522ae))))) (q (q (q (ReplayFast.packedGroup 6 0x109c8da466d85aa149a325c29514b20af40009044895331ac87242cb8cee1b14165430787060c1c86844a790120f62252c1ef053a534206fc68d0b59019e03380de87db143cb86430589062ae43d684a885e30fb417843018d060804193935113d10bbe3b18b1082374b843478b790d161aec08d82ef06022d9a177c691168a046c50f836b0d1e2de4076868b17162e0c290874b0cd9046e5c18305154a046c0e88b6682371a3c5bc8691168a0c14552868b17161aec5c1852109ca2dec33a811b27ca03bc539944110761ffc17784a716550c1635d86bd0d1a2e143488b450d1e2de43458b8b0cea12943258b6707de105437b836906091bdea3f966716120efc539464b8d1e2de4252811f0d162e2c3488b450d1a2e141b395012a160814072943915ad129608f84e516f6120c3458b8b0d762e0c29086bd0d1a2e143488b450cea197c35487e70fde1fa43ba87fd106e201c45a94f72842129453980e5029201e44fa813f045e1bdc59582ef0c962d9c56b836711e91bde4fa8691168a1a2c5c584a70dee0d9c5b349f58d761a445a2868b17160fbc1fa8b6716b2298cb5f46f7823e1aec3468b850d162e2c32f86a9094e2d9c53183d90dea5964170826f15ad129e1d489f486031a445a2868d170a2e2c3408387143e03b41b583290fde1dd441b88b514ca2a941f78b830a42129c37b85fb16120c0420a4a65839e2e0a08dc1170236287c2728b7a85df223c1f6838716221a341778ad705e30bc420a42ef970a0fb45a2824f040a02e411282ef0829298e1c6907317061d2c5c54a5d87ae419a518c69d09e128561b986a093eb41a45ac43d987b2102a182c30515ad27a616e950291fb1a3497043b9aa0a0ee222ad28f08a923c63478b1091db542498b462d86f25172293d2a1016d13b603e88f487730daca7f40eb854603aa0e5c8ed11e6081448040eb87e20c2c3af8415070603ac81481cb1606149cae586db0c6643748878023003a024406441cb86160fc43af83b9077e0f0481480eb082a0e0c1c381cb0ab613ba0e5c1cb08e2513a0e5c475004600740e580910cb203247ac910e839711d4013801d09e2042453040eb877e0e9c3af83f1061610541a681cb0c5a03acb9f93ed004e157c23a40eb839618cc31783f106161d7c20a838707060d941a680eb20520f041df83a7077213b4399855f0ac245b45c688f113d11cae855817d0e5523c6319862f0622437429f8027003a04244fa890311fa2334478971f11e604641ef943493eb02ec0f649e987e21d7c18583a7077e40a420a834d039613b4399855f070e4374473890503aa272247ac687040a5bba395c1711b7d13b631986dd0e5628520e5c3f106161d7c20a838720520f041df83b92b961cc44f4855f0ac21964013801d0212298427640eb93ea072c1f8830b0ebe10541b29029077e0e9c1dc88f501d528560e0816b1427009488848f586160fc43af841513ea0d9481483bf074e0ee44f488d712ca429447a40eb8e661cc42af80eb11ae4372075c0eb14ba075459c40eb8cfa03ac31688f508e927d61f8830b0ebe10541c39029077e0e9c50a8a6503aa2d6a4f4c6db0dba11d20e5c3f10ebe0c2c81483bf074e284c0e589e9039e28c20e5c1d5039627d2509c3a7077e298c54c81c714255c7e11a823714755416a8287e6a14b19f4075c0eb214a440a8b4d2d122d15c06a6b8556adc7371cab68db2adbb0ecc14652cda39e0af424092cc8f1f1e3c9e5505f843a417ab6cc56709bd576635795d8a11b4ed4846464b847a192ab6bc03b28a95a061569680ad97141c36a8540ad8b170ca4a56c1854a547ab5bd0170bae1f24006902ea7b34e049ec84ab0e055a9e1599117853a445a356c6af0d5a113ab4dc7130e161922b42d455203240ba0bbc18302ee3c5a9dfc291277d2e5e5ca8b970e922dc2b38c34d06920712b33c0ef0651595e1bf973cac971d1c29096bea88f511c085563d83224492b14c47100520fac1f6828caba70ebc14555b7aaea0ab493455a1855a47e2acfc36d2c7955d6380870f2275555e0f982cd2a3d53be12b803319fd53b61ab834904f1528e82f82f32b39458e2b89162a8d308dc30f90b2a86b1fec4539102a82f048cb9453ed87de07129e1c4f518b94e4e2eb966ca5ef0a5495f88771102405c3c6902f0002515295ac4f524094a7e1498257297147ce0c29240a3b706b4a0485012aad46164329408a2cb08f46ea8278a2c314343918566a2af5b743c8514180ca4502871c287051207dc1ce920c975f2ebc8b091be81b3567406c826ea18717cc1ce911ea17f142c23a5057a336541a537c39b051607dc91d4a6d951229b4537874114d12a2682b8a890e8a29fa82bc7430e9a2a0a827c67f2e01090e12182d8a063194c1ce81ef20c25654a4283330b1a51e411e927d01ba41440b793c29e7712c4b144dd586920b622e4c0750b92114a6d3c2a72a3d33fe02c93cb0f1e40ba294c4f523d21bb42b6852910f933ee27992dc999f0a5c8864c5f906a16048b24c5d812a595a5fac0512b3d2e7618783db2046540258ec525163703bc3364b1986f22c5e33b94ee96230e1c8514b0387e2462257fc33300a256da57ec3f923e5192e1fc95a0894f192c32784a680a7043c02980510b652bde0ae80b5037d2aee3488381067104b609693ec86571a14195859d10c2) (ReplayFast.packedGroup 6 0x263a57fc4211f7219147bb826915fe0c1c2048951057a393483080bf04e92bfe7ac81890dbe194a3c7c421193e328c134893515fe1e3c851868d16b12bfe1348aff18f218cc63a893698f311c401482a5050d2bfeb14826918f224dc398865921462bfa63cc26918eb1cf44974c518842327c651957498972694856892a97ff18bc2e54b8d8d561b4c89d4b8586ce54025acc4712aea0a9430a4aff92661d1c4974a738a4223fa3c7c78f126916ce2138421005200749bb868d0b6527d6014801d13e9197e1a3865f2145287e17d965e8f1f24a43a489328a832764209c9c108823e721ddc19b250109a62108fbb0776386405e85410f1e3e5c211965d082629cc1348d9d1a023ff4998922f1da640c405c478f88461504b2e80c10229104e2a0842308261e3c50f965d02a129960d4928088270eec70c8a1f0a82108cb2e8f97052a17d43b8858d14e6150413480291b3a104cb4391f91da5150653980c70f1e09a4238842100520a1c14582b3072202fc2a08e5308f60e6ca698f068a8311c40148269050e0a2c1f9839106320acc7cb846f073a0e6c2a0913b14ca38ec0b9941b0f06405419f8e691eb24352532c03b04d24a0c9308291052a3bac79785a714c9150601d8bff25063142178c38305e109a61dd8e1904d202fc5ac42698a822d645c28aff051e287c9fb8789207e109c5ee8bdb1b2e09a46248d8f031e4f62134cb59170a2bfc2a08d9717b62f74134819b051e287c9fb87890f8600740138495175e363c0c0849f0ade34f45c681dc975f109c21287032a8915062a0828f143e4fdc3c3877d0076007401384572d0e50b49e78131092a511c7694b85970a3caa5c6c131288d2e165c28b59017e287c14793f70f0e204c24a9461084659725c2c173143e2e145c68baf08de14f423783cb0a752ebe2a08b59143e3b14b4380bf1b1d2e361dd8517033223ec24f8ed2970b287c01d828f27ee1e1c3be8541003a009ca238131285a11bc2138425170a2ebc5ee8d8f17b62e325d7c01d004e050ca234b8d8e065a7a5c2c143143e0a3c9fb87890f862d642a0803b0f0e1df4098942d171a11bc0b9856f170a44243c1901508e200a4011813d028a2ebc05b819b229622fa5d7cbdb23052e360b9813108de008c0ee908b033602dc5c2856b02862f6c09e814523052e160a18d968a83108c50f8b590a8202fcb2e4b7babc62de694681cf23e92bfe0da82688a83108c6658cc7051e287c9fb8783202a11bc2138425279e125457f8fcb0e0655142a095471e2606547e992e71d752bfe21183031f2e287c01d828f27ee1e1c409842f0b1a4f3c24a8b590efa00a400e802724463aeca2380bf026236140429537049e3d547b08afe96b3108c7ec8e6f051e287c9fb8783202e00ec941930503363cac134c46f04d12d162378566921f2a6448c81d9121d2ce621380272d15298e03292568f1f38641ddca1f0846030c3c78b39018a3e5cb2e83bb16562d14495478f94c60a9c3c74ad7876e0a2a3c7c01d014a062c53182b1196603147cb80bb0186287c211965d127a367416f82e3006a2b5c7168ebb0f1e406a5a2d5fb1b392ce60618a1f084659744c44a6388e200a400e8a631672449415595d304452ce60628a6308e2109c2108029003a4494155963d223e0ebc11594d9287a414c27843bba24a0aac1dd956f070653b420a4b2b87065d7a581c0cf08f6019494e4ad7a5d23c749648e6294c703147cb80c3143e11c420b8029003a108c151912b299a029414580bb03220e445818ad714c6115c6b08d511b1e34a469e804108f64502531cebb1eaa3f2c5318f12960736845818fed1ce24b8c76b4ad78186287c2118ad71b0a358481d912b101e354480b80bb2d4234a256bc01d165656fc56b4b2ba066287a584c79122861e4a581cfdd08ae368256bc0c3143e109c63a8c791ac23a549748f5f032e4f62209c4231f2e36747ec84131ff92a96959898a9533073c0e6898e94e7108c7ec4a6588e200a400e957894c7165c5d74a59a032473a50fc4211f7527a634985ac902b05f474247ad8022002c80a901713d113061a690c68963140c21084c1096245a2134c02702ce0ecc0b640538b5237bc2c680531b6609a470286530bd246941c88baf1b8d09a62d485a1280e2f9c2d38be52336430cb13405384d2344c5f385a91bde2f942d085a70c1e014c22b863b1bf6415c70287ad08a6476422796df00ae383426494931b49014e3208e19102a19140298de4902b2f9c5f285710ae638345318e0480a716a46f782691a2600d42c6842f102a40fc5f38be500a6125425c84af1c0a51e41cf8dc721064ce2029c6411c32203c40a87c3202a1024307860717ce2f942d085a71896014c0988c8b2106078a029c0e517ce2f942d085a7066655b4b7180532106009c06580dd08ea4a94a3c850d1c1927d6a6c937684d32f945f3826914c629647024269817e57e47028e0d028636941348dfb00ca0ccc4fa4269aa3252541348a1e94c712e4ae094eb2a8d29660a180e5017e19046d280c70c7638646f28e170ae6102415e94f32dc5287e31d921693eb15bc27a805101ca4a2c3c891230f665b8c0ba95a7254927a60ce94e2863b0c74070947882ef05dc8578ea6906f127c9ce91be900f54fc29747ff802e134c22847ef8a1a51e23d6d37120c11d8e35484e88def)) (q (ReplayFast.packedGroup 6 0x313608884b9031205bc00e802702221a54262833b04d21c5436989df189918ce0c484c5084210941d8896706da19f43199103113a1fa4b3385b3131518ce13484c5017a18cc626c9990e82263a319c6ab0a810ec61348427084210941d88695098e277c35586d3017a427a1d8c3b1031205bc210801d0c6606240b78bff88de009c9bc4ad7884205bc00e8633a96604821d8c18908de05bc29e42fd876211c401483c70515097e0b7846f0842007401389df13921aac36980bd22761a5434b853d022226d44b9852301de3a9a0c4c33b084209a4319825f084e16b43498cc70311097e17e863304be062463c82690052007411583cb198d27d621384212ac1037e213842101bd18ce3198c7904be0cec21384210052007406f8f608c672b5c319425f84be0bf663c8471005227d212fc18904d2097c17e8cc688271d2420942fd84d2062412f82fd13be1aac2138425175d277e4ef89cd0e8627224efc74d0e8a277a12fc25f15af1aa417e87ed884e109432f87028a83109c212870284bf15042c6825f11fa18ce31982fc84bf15040c482fd18f20cec13484210e962b5c7db85fb12de19fc21084170846081479f8b85032a063c0cb87ed1d123b74b3b8dd110c21f642048097019e02842ce825f0f0615f4a054ad7831209a43a582fd125e18ce2378c9e8a83062417e833b04d21504213842117fe57f42dac9c50e9a27422a0c18904d215044e9874b1389150619d832b884216c20c4c33b08420cac2d882fd098a09a42138425132202f40c48997131e15044949021132a1d044cc86ab0e05150626289910312265c19d84211f6e02f419582fd18f2109c21283cb0b6a1c0c1008c568313131413481891dd50fee1fd863328650626262833b08423edc2fd893b06560bf463c854112520ecc0c4454188423edc2fd893b08e200a40ca819707662b5c7448dd126561e2c3f183031e663134174432b98f200a4195801d1ec213144c882fd067611bc2108fb70b6a259c1158687079615044ca8c9f8d821a3c29d45b587920f144cb85fb127515064c881f9084e00a400e842312ce08a49d490ad0fda264c4308f68865707e463c84c50676109c210832b07960f1410e899712ce24a43418369064e1fa444e85ad0d1a1adc4ca432b98f21314238832b0a820ebc88f4541932e09a42388029003a088ca6c89950e7626642a0905e865711c41db911e85fb31e41958471098a0bf42da899695af17ec102893b078a259a4fac3c52ba50cae19582fd867609a42108fb70dda10847d3418988e20bf41c5827303124aaa195c471065631e42dac3cb00522b5a195c32b0825150623880291eb21b7c14544139cc609a2195cc79193e27d41e2832b12ea104c3608421003a009c34789b70a8223a4a2390a68a83109c210842309ca42b42a089a8882725d419d841313a6108449a82051e8209a42b989ca8827109c21085b486570cec213842101be07e4014801d111e08a4213842108461b04856868f13b20cac272841313510cae4e98579136e25d419588e893eb00a400e8fd313ea223c1154fd398f20cec213842120623f4c2dac68d0b6940c623880292ba53f4e64f89d3129611c401489750d0e401410387ed10c20a1c13289d91ed315e42ce4c9f98f20cec23880290d161c5436c83cb051531e6262833b04d223dc63c8c9f120a23fc3a58745120e2424747c68b0da61c5264fc4c511ee09a43a688fe98f3131447b8269084e10945ac8c79120a1d0c48486ab175d31e65ac8bff884e10943548baf817a1c0a5acc46f0a7d1ede74787b6929b109c2118bfe91fb24d44e9971112e923be213842100520074a9d85b082ef09a42388029050e0a2c527863307560e1c2e9412182ee04823c7c3ab051512ce75584b31f4d1316210833b1f6e1e3c26282ff07823ddc47782a31bdd23be210833b1f6e09a423788830a7e3e9a262c471084200740528def098a23bc14a82971eee02e417b91ba898b108464f8ca32ec205cc0c08f011f4e0e7c5d784c522751e3e23880291ed10cee63c833b0842327c65182692aea1e3c5ac839d11fa3d642e9478f88e200a4152828a8ba7174c3c789cd0e76272a3c7c7410e8e27822e9c9dd13be1cf44e443a5874a0a2a2d9c695098d0cee152894d0f1e093c1348421017a328caba9269132e16cc7754265884e108c31885d284bf099419d825e840359e4100820312e125363228421129a3dda628d05713c21d144e5494d84d231444a68cc7998e398a4a6c94d04d21e3c17182e118a2223c7e9874b20620e344ad90a30cb23d62818c78f049e108400e80230122268c470807d1ae92536134878f05c631444a69031111e3f4c82bc74b0e7e27327e9c94b12ea1844156971113a525363a18fd3129941161e3964ca063277c39f89dc9fa71d243a1861313c12bfe1d583c105151e3e2108c9f194655d457f82a524d21e3c734d4d90b651e3e134878f1cd2331c775cd29132939a649a89970716398e4ee874d139534a63a3898e998f1d243a589c895ff1e3c1348387070624cc62889350e7624dc075878f07060e1c499826918a224d439d893706f61084014801d24d2088cab28f5918f11e3e2108c9f194655d43c7863b15fe19142108f77193e328c134847108de10942048cc7082a0d5c1f582730dca51e4adb4cc784d231d64cc89970e7a) (q (ReplayFast.packedGroup 6 0x75c04480bd05fe09a43ab83730d42229c40585750b6a1d6440286ab017a109c21282690e4619cc39380890846191c7ca8f81097e115c23c8e9f1ad600fc05f80c31c9237940329280827f093409f4809823e13ba402c3fd0112108c3238f8109de115c08f8d6b017e07123acc37304d211bc2b28c9f121a18f490c45b59a52138c4674575811202f417f83730d42229442e81d104d21d5c212842309d234a4448891f122615142908574879b1d6420942ff998e2e3485886930b6a10ac4d7874d13690bde3498b8c859727241b98427084a42c434c8cc7139641b433b897f0d6a202464f408993460b2c4c482ff05ee269c3a68269100a0f343ab89a91312269c1b9874d08e200a400e8023004e075c0e888f912220ff408f8089114e202c64f897911b705740de83b3016a0a1a402c98913460bdc4d3874d04d20dcc014801d0046009c3b481d703b223e446d83c9076e25a486f89791012201217bc98912560bdc4d5492b817a24f217fc0bd05960bfc495893d8eb642fc19d492b85960bfc4c489a3134e1d341b982690eae26a41e6899b0112226c3fe8029003a008c01381d703a223e44888101023e50e449582e305c224f44a9827d14ba25e24cdc9891346074448887599a5213a221dc545285d0f364d183cd13110bfe4c489a313561d1413482f7134e1da417f83cd83b2236a17fc9a3135600a400e8023004e0bfc4cd90af03ae23e217fc3730e8a00a400e8023004e500c0eb889b11f20edcb84897885ef1d14134876113520bdc45d88510d8a40344cd81d909ce236a17bd36516b215142a4891120622672165c2cb05ee0bfc1f88759205202f45c686950d1613c217fc2cb134626ac3b282690e820bbc4d342f785ee0bfa165c9a902ee1d7c4d481770e72268c237801d004626ac36283cd12560b2c2b1899d0a923f4c4d28767134e19dc18586b3113622e4775914324ca254c488897926da2bdc05a8091074e10ea7e9c2cb135205dc3b389ab134626742a489a90d8a05dc39c89a706ee0994044895311360f9cb3242cb935205dc3b389a9135605dc39c89a3005200740118027134e19dc359889b113a22e44288b59122240c42a29265059625e41d488f8879b26a44d586c502ee1ce44d1824f070602f43b383cd134e19dc8a28fd3113622e47758b5912a61be44884fd3a5de3f4c4b488db0246010a8a2c9a70cee05dc39c899d0a9222dc36281770e723bac8a1943f12a6244430b83faa2870fa42a894f4a28326d4887c9a708562742471c8db0856238a881c4272e85437e85792ef0d6a19ec4b550d584fa256a863c98d0a92266285fc68b171942be0808695215d42c634a8b8ca15f10842128539098d03be07788fea1571a4cba050a787de047cb9f50a58a361fd2839cf930b2e3dda82bc5f5042519f633e9056a0d30ecc4c050679272423c4a44317884e109418b96aaa0bf0d34a1d505786da504c9775031884a108c09584de9fa70de435a4f698d0619dc4b94f6187e6194a775c61f26d539a6694891c9cc7265452e89849baf08f4b8782d89a530cec21284230256565c26f49e193a626444e896f112e10cee19d8177132d097e0bb825f13c1152e2a589c2993f0f5c20549318a0a24c263ac47321bd1eb60b987ac98af00d4a164c51884a42fa1b5c36b216105e63558178989b140cacd4c4b807610ba5acc73d2eb110361c3840c8d6f19ec35b43fb85e6375a177c68b05dd05de373817685eb0bd41fd4ad782e64c423dac0310f6928e62b796a893ab00dcb0d49b98bae4732498c66b2d29249601b9610924700c4aa548fd88fa581a2e9c17122b513b620d931482ef248c13488fd0ba613b4238802902ee4b94145492389da09a447e80eb0ba50bfe238802905fe0a1a100c20112622494103892285fb0bf44d7430186d20c0247ec4ed04be2c4406f83870242196434787ed07e2434431f873089db097c19d8121133226e44b389d501be253447e8991132623641b58a390856262c34786c1125208d42764a39867626224eac26906763baa4dcc33b111e265469482689237108400e8423147249b4892971a91fb037c4c8812109ce262c21589888c671084212868f098d0876308821d0b61097e13487170ba6037c47e80df04d21cf44e282690e7a097c31988f1135d18ce134873d0c66048212fc71704be09a232fc9b70856274a19dc33b01be197c47ec9a9111e274c0908029003a10ac4db868f0d8208a447e47ed9356275421589b88cbf0cec134874b0cbe1fb44e280df81be39a23f6c58d125e00a400e888f04525c444b7465f84d21d2c09094d90d82271434789af0c6710ac4d140df8c22037a262c95d08562552209c91b0856244a1e6c4270846312a19dccc704d10bf621589c483131084212869d098d03be4b780ef135d0486090818902de104c5ac82fd098a0f441cd8ad684bf314463a41218242097c35487ec8243097c345841305fa06240b784c5067611c42108715228a1b641e682a30241104e17e825f031205bc00e80270222139c08443b18cbe2e3217ec88f04bf09a43198cc70c66062417e825f04d10bf6319841305fa0ec2209c633082609a2319c4c504d2265462b84c5132a327c05e8b8d0d2e18ca17ec18902de007401382fd1899327e2628c7984d2277e4ef918a98af34a44cb4633831205bc00e80270c66) (ReplayFast.packedGroup 6 0x2e140ec81f9040a239ca55893283ff04041b540e7817a109c21084250d3219ccab281f9170a1dd445a81d92a1a239c28b8101098d010610980ff1ed2022405e815d05fe0dcc35a8107042603fc7b48089017a057417f86ab084e1084212889d0fd2214402086990ce61b0cab286f303f2145c5c284c712de04040ec88d48083227442888a310c205740838495042603fc7b48089017a0bfc134875701de0b2c18b804112e2039c378864d0d96166c4b283b3040224e416f894f21ce0fec0e8890a81cf145c44d87fd0dd6165c2fd906701460ecc4b283d7219a07640a590d711a9010628d889d10a21fa444d87fd06e62e14194804124d646fc40780e70526251452e906881cf232c134875708e2109c20b84230de21b1c36587c913020ecc30a894504020b7c856895d139e0bd421f80bb1bf9010644e87e906e60ca45c2804110a209a43ab8427082e108cb3a90050b2e07fc378864f0d8e1b2c19583b3118e249c85689830686110421f844312fa20c4271877301ce235a1a1c89b107221a42e0834303b2133c46b84e312f90cae0ff8597008211c421384230c2a080485689471faa230c20b8441087e110c4a087f70ede138c07388d0862f21443f489c512de40145c289430b2e1bc436583b312fd0b2e42887e91ed202f417f82690eae1bcc37a950d0d8e0b144f08b850bf625941d99066858b4c1c8269566820f084c07f8f69011202f40ae82ff04d21d5c0778427084a041c21583170d3e0bf48878b3f20da148435082c505950c5e0ae80ff011202f417f82690eae0c5c459889f06564bbc1b6432b942a25ca18bc089017a057417f821301fe03bc083832b08de09a43ab853b1ed21084014801d08461bd4a8685f5062e0f344b285b11f8a0ecc22b84f10446023c6c443cdade20db64e484e903a239a2195c521093e2724acf896e862f07e419541079ed2022405e82ff04d21d5c16d86ab084226d44b583730d6a22743f48851170a0ca40fc80e5020e16c44da8611127e424c27894ab1259041e7b48427084a1a7c4d886730b2e1b0c37840ff8426022405e815d05fe03fc18b8107079a26d41b9867706d90f36044910f0cf60dcc1b6c6b511361ff452e83af059725ec2158980820f1aac21384250d3a041c836867303121b0c28b82cb06e62c5a165c1070312145c4e8867f0de60b2c456431782ba09f404480bd02ba0bfc134875701fe084c18b8a31017a1aac21384250ce61b0c1b6431788de14fc044840b062e07241e6431791f610ac48040ff8426022405e815d05fe09a43ab86ab08de1094011894d062e1b0c39186df01fe14fc13e83730cee0db4a0b83d90d422274428900d0de6149447d840b820a06221ecc67706e6009c237816b0d86271c4bf88ff13760f5c22086b511361ff4867891a86db0db447081d311fd0db633b83730d42227442886f30a4a0764466427d9392075c48240ff82ba084c077827d06da03fca7283c512660b8c4a4436d93920dae0ec88e685971ff4731427d8d560c5c3618089017a0bfc1b986770d6a227442886f10bea27d2109c089017a057417f82690eae03bc35589dd13960dcc350889b114622743fe88250fd2084c4a689d904fa261c0e881d9123e23a41fe8d29138211041b58975062e1b0c39182ca86d70b6c9d4959f03f20394a55893504ae117213ec2690eae0b6c3558427084a1b7c83683170cea1a644ba89b72b3e0dac07288e9287a24d417182e1129609f44b04213811202f417f82690eae27744e583730d4222743f4889b0ffa1aac213842513a610ac4db821312ea1a748368673130e1b0c391872505970f5c866814b03a2076448f962d11d1084e134875705b64ea4acf820501ca24d40ec943d11d1057605e808902ba265c85882f7154905764c78089132a03bc33b8747042626449ba889b113a1fa442882cb12ee0f640ae42cb90d22644215898b0e8e19dc4648427082e1094211906d0d3a259c1b6947f127609f44a893a9040a165c49482ed0de21bd485687df0d8e264c85282370c4242ca109c98f0e8e19dc37386ab084e1094359889d0fd2214416586df20da0c5c34c896713160db42908b1d11ee4ea437a8293076624ea077c0bd0d56109c210842501de263c4ca821305ee0cec4cb87390cee1acc44e87e910a20b2c36f906d062e1a644b3898b0a424ea437a81f90bea16c2165c9970cee0cec39c897705960f66365900d2a1a262c28b85250312041c47b42cb92ee1b2c4b3905712ce25dc21384212c964ea44c581f923cd084e0778089132a02f44c8842b131642c419d873926ea227442882cb017a10ac4c590b106761ce49ba889d10a21fa410942cb817a42c419d8739132e265433c898f084e109434e906d12ee4f5449d950d0a4a0f1447b4213817a42c419d8739132e263c4b3815d06da51fc49d93a90b2e0ecc37a852511ed05764b389770d964ea42cb821281df02f40448427084a0bfc13487570aea27244e583730cee03bc4e286b50856227445389af0fd2202c64f897f20da1a744b7947f07b243544a140ef939209a43ab89cb0cee0dcc05e86ab05961ad44d7889d114e1fa44058c9f12fe1b7c1fb831712de53fc9b0840b07b203bc47083db12b6246405a815d29f515d62ba8089017a0bfc134875703a2247469489bf084625344eb84410c8e3e022bac1d903a2)))) (q (q (ReplayFast.packedGroup 6 0x764083424d820e03fc0ec88f68433075408342138a42265a0ffc0ff020e04ec0ff4177820e03fc09d817703ff022455281d905f905de07f80411256041c0bb899903b227320bbc427084642b408380ff02ee264c0ec89c682ef037c07f833b008211bc49584e10ac611c405e86a90d1e44ec372863d01120c2421181ff02ee0fec1098fd70c3e255c2a4895a8427041c07f8441137607644c641ff88463fcc7e6861f08ae11046c88957017e49d2083c0df01fe0cec020892b08de109c211863d0112172c08384e711c223ac47284e10ac607fc46f41d783ae23aa083c4270846037c07f833b0c7a172c0448041125604ec23787ed020e0bf42728563040210ac4d681ff1365080621189bd139e07fe22085491f9904ee06f80ff0676109c21080410d7619042d6412b825626dc4838523139504aeb9c8a7311f503fe18580ff081a010207fc0df04be1d9c02040ef8052008c05b824d256240c206fc04105de03fc3b0826902561aa4213801d084a008c05e902101be1c0c04480ef09ce1384319809101ca04ec4e6899903b223aa09dc46f0ac61a8c0ff897f131e26ec470892f06220f8c03e8371023204ec3d587f3046608d44ad8265138d07fe3a2892911b2431c03e8d9081df03bc044412b86321b64095418991fe23840e9898e82571aa4345913a81ff1a2c3aa83b081df0bf455287450fd90106213842101fe04ac07790ab008103be21083030612190c2d889f52add010605e812b01fe01042378427084200a400e84250046009c21181890c7a19043b485ad0b62414c2e589f50cae55bc27884e9070a048cb6c83ef077e0d8c08883a7049a02d421280270846429c0778b45285d06260958641084203fc10e842708e200a482984f1011e414411e828682bb1904477412b81fe010412f8693220503fe020846f08421094013842302ba07fc06380bf040203fc134825f0d2a131c0a189df09de13041d583c32e8a5b6207fc20103fe030c05f80c702ba010421180bd0c7a1904165812b060e062405e8471084e00a421286fd0ed22ffc1cd80fe8313007421280230846420c0df817709c6137c048834d06ba09cc0fc8739084e109437e81890ed208641df88f3211e2412095c63d017e11c42378029003a008c2b1856709c604ac04883fb042606f41fa828c842711c4014839b051908060ff815d0082084c10043079f9a3fcc7f88f8f1cca383414a82ff857a0bde01d92608427031c05f80c30c820b2c05e847108de109c10942cb88de108c8848cf7197a32245fc8be719ce09f6032829524ad080602080bd03fe031c134820113be0d3c1ad8414840301042a0825e83ff010413e825f017a07fc0448427084a108c100870284fb02f40ff808902ba0104238846f084e108c1008213a13e1bec3b4938107521b92100ccbd08ae2f4a0ffc08902ba0104109845703fe191c6b586411b32125431e82011b3507fe13489df061607fa109c15d0082084c185864718f1084e2118cbd017a084c320957504bd084e2118f81092a3f540ff863d1fae08062eb82c501720a740c4c029003a47e40c4822a83ff1084014842504d2097c4ef86950782131c1de91f91656080405c41d791a6187c47241cb86d223d20bbc177139a152c490417782ee24642a4891482ef15342a889ba82bb022402091410fda05740bb81cb0856097c32f86770d8a1ce4213801d08460bf42e593751366226c44e886911722144a348b59098a104c1fd90f52bd21bc20e5d141011205dc32f86770082097c39c8425084626c417e852109d21acc44888a50a8a561a0bbc17704d202f4213842514ee1bf20bbc0410fda4504044874105f9057602087ed228211c40148177039605743a18aff132105760e59141011205dc4d8867b0c2e01043f68425084609a43b28aa506e605720e5d14102ee26c433d804104be1ce445b804104be02243f6865f0d8a1ce40bb86170e3a4dac38d83e912ba1514209936d09e105de30b80410fda4504044842b02ee097c32f87390d8a4dd444d886911721c749b5834112aa42cc13289b282ef022402087ed228211c4014817715fe2a920bbc6790c2e109421183730e8605761ee86b5113622e421d8720820f238c46e40ff877e0a2a077c46f03ad039e33b8373094e1ad2020c0bd00821d7c185817701ce0bdc4ee80ef12ea0dec86840ef817a0bdc075875f02ee252c18390931269039e020875f02ee0c2c1f8902901d6039c4a588e913ba274c1bc862d0cf222743f480ef200625d2077c0eb08e200a41d240e7808203ac238802926be0a1a020c213011202f40ae82ff01de03fc7b4804104fa041c47f896f0396039a0ebc69914c1072e0bf959e81cf0dcc9778b1b113a1fa442880e6820f057407f8041020e075c4794107811202f40ae82ff01de084c07f804104fa0dcc350889d0fd211bc13487571ed20b6c5c2832903f2039408385250a4223ec530869903960764a5588cc820f07e4350889d10a23da41348757017a1aac2138421084a1bcc37a86c30d8e17d433982c5092a16c434f40e7970a1bcc37a86c70589010610980ff1ed2022405e815d05fe03bc16d86ab020e01044e4897301ce26141fb8471005207640e888e7123a047c46d40e787ae1b2c07389d103fe0b2c378950d27aa165c28b8949170a028c3f387fd2d7a4332165c8b30fd6) (q (ReplayFast.packedGroup 6 0x3d607c800301e9075e032847b253a000c9414151885605420eac3570b921cda0e3c01d231254243994189830634da090c173024105762799324828f00742879168827f007423a915f22124baa090d2212d4103fe0b98394811f010414d8d6b011e3e5409082a505360a8c6f2829d051e3e4c23c85d7017200e404e8783202e106c05f8e4900ca4a2c07f41238dce14ea047c2a30536379414e80b9008235ac1528f93017e3924047878326b5023e14d80411ad6023c090d3291f01023e80b80650c2e0a8c14d8de5053a02e401c80411ad60a3c04e901b260a1e2c159823307ca1f3c16187db0fae20f4131833d06ee0dbc1ba8369011e4a2c7c7408f8bde0a9414d828f0a8a023c1468023074e2cf45068b4109ce1ae459d408f83ca08442c6883520e50106151829d05360a3cafd8de50172321c641825104b2023c30b81211c9244343c1901700823e0480d930508f60f9416187db29421e72020c2a305360a74afd8de5054a3e4c14781211c9244343c388130f461e0c80b8059011e17bc05c80411eee106481d930700fa1254228844f003e005c0108123056618dc83e80a908fe066c2b48f8e82470a7405c809305360a34011839b0766044477a8e9f02fa033c8d7412185360a74afd812128323e02090c01d051e0a8c14d829d2bf63794017808f013a1e0c80a82d50bde10f409091810336048c14682450c7218f41fe911d0257157c8c4412385360e441da839b1dea05ccaa88155117e3a7c27995071f11048614e95fb054601e414d8de5011e0a3c1528f93005e02743c190150f1240fc16a85ef004202cc146839107363bd40b9833f1f1e18f49a685651f2e5c8c2799624811f0a3c14d829d054a0a8cafd8de5011e3e047ca847900be106c7c985d7005e024c04e87830242392409180292a2a306c7c48ef52d36587a091c01d054a0a6c7c98093051e00bc04e878326de13cc6448c852d262c342b285631dea3ddc0dd84fb1f124b7430088ec8243405ca9a80ffa76e3e3a047c29d2bf60a9414d8f930546379405c808f01de219c7bb40ef88a25c54227408f853a57ec152829b1f263e542eb82a31bca00bc147807b28321144227949b013a392400b80752d5a485c3c18481202e02b4159828d07363bd4a048f8f276e106421c8f768083114422780170b86464c8ee8438805357ec7c74023851a0eb4143401d808204843238023011e02f40208121084e1084212842319463e746ba8f7700be190431e80bb1f6e3ee472685d7057a4004a4e87970e2e1f8c37e801d29720bac14983ff01721da486186bb2275007602081210052007412795fb055605741134023811e0104090846f0842105c014801d0846190431e86471f3a35d46f78fb71f723ddc23c802f2122024c14a85d721e21e2c3c187870f921b9c43f87e30efa1e8c95f858d01de093cafd8229063e008c28d8fa70a7614fca83849502de5a8c7554023805201042108121011e19047db86471eee37bc14a863d1f7235d4848878b10fe4afc2c6801d0fc61e1c3be80ef049e57ec114802f08463e742eb90f10dce109c2e589a3138e008c03e844111c226ec091965709c6454c0958fa681df00bc211804108423e7402f847100520b9c176807f05660ffc09881d903125b744a1408f811e03ba013c19729d1008e21080411f5e108c7ce846f084a008c01389c7088226ec8189417123223840d08a99038e3c0499b88fe81df02f4020812108e211bc21084230c8218f405f80c319463e747d78fb71f7239346f7809500ca401c3c884ed095213d4259408f8846010421080bd024211c4237842700520074011808f0122093c18490ad21a603bc2b380ff0eca1d9c1c186f929623ee40eb813f03aa07fc0a3890283ff108c02084211f3a11e41ff8f7702421ce420b81ff12be0bac4b088c512c61f7c3628619214a2c620ffc4710052187c4848147877e0a1a09fc9cd138e187c4ad40ff88de0104090808f003a008c04890d301de159c2108427084642b465180bd084a03fc4e689c70dfa1da435f86f912b652c409d40ff88de0104090808f003a008c04890d301de159c2108427194602f421280ff027e138437e8d28827f01040908421194602f42788b3913161d841098fa681ff010409084211946109c21281d90dfa1da447484e11672420446e40ef808204843af875b0eae1584278890f0b6a23840e888d8811f01040908421194602f40478729129a03fc159813e811f010421081431d56051c0478121194602f423785670ac6138c59c8fa701de18f47dc40ef8336108c02084211f3a328c05e84270c2e172c0ff93051c9a02d407741ff808210843c88785270605de0618dee827f010421081210e2e1c9c7dc813f017e393209fc423008210847ce812100ca52742eb86411f6d04ee30f8fb8820f060453240ff8052008c047813e81bf1abc3b140898de64f4ca7f404181be03fc19d8427003a008c2118041020e04c40bb81ff09c2022431e80910b9604ec4dd892f20f6271a09dc219049a037c238846f01fe010449580bd0d5207fc347913b0dca05dc08381310676109c00e802308461384044863d0122172c10083af027508062118937138641ec4ed413b805205dc00e813b0452109c21180df01fe0cec02081ff0c7a172c237892b09c2158c044820104be24a4b88896684bf) (ReplayFast.packedGroup 6 0x11ec1fd44bf88e647dc8a74335866a12fa497c0392a2524b6472923e92570a4417f4929a642027a493d159295d21be14b886f28f9040e08193f692431f8c444901700c1247e14a932a916f09bc45b48f78a0206b447b491d8b6228da162c5d705890d4e1aa835300ee0d0a48dc58d07a524660ba95c72cfa0cfa47ac41911ea473a48ac171197d244e20c88f52e5524463c880ae91b323d4800454f8a9e2362487c47f0ebd24363c1878918ba40fc485c5f72a451d7e017875e81131a0c044454f915e153c8c64909a83257948054907abf6344a2e9c1350ba524168ae92769207197495749018bae5aca47fc4f5030215bca2148fb805e513247cc135277d17e6a6b85f890df0044807412d804a04b21f4d1eb25be131a030c2950bae0af424092f70c9640bc4579001231a533c312823528ea01841f4886e91ef463447ac79905f123ce01d82952b5a5152477c6fd25ae20d23d4c481258d0b2e0ba82cb0f525642476d6232112506a475c03b289923a6b93872f0dba0c423fbd631004a1fda13bc2772219239e269844e91cb4184471cf612865238639a872f0692196485148dfa416582a251c4f909451ba60ba86e891ab57ec6cd413f8a0604fa073c74901cd1fde33588d4891f0c64247412d803204b2357c6ab0fed0eb628383ac84331abc10c466dadaa19b2205c5f3081507c62d081f091bb12e4b0b48db807e2dea413c6a7104d236604a96b691af598487146ff817a1bfa1b3c36717392356330964891a71a944dc466dab6219b2468c29b29450be604a82f8919f317ca4a48cd8a1a158a465d6e127f923261a7835f04f11586ad18561158d124ebb184928923196c851448f8dc61244339412d891e04b2463cb8317021cec5bf412d825a137a462c8c31c96067477f48c38352068471948bf955a2aac39d8aa8916f01ac40585c92a711fbe28587ee916b0eac32948b3806a00fc01d8d04914f172444fc6ad113d22968c3873d0e8e2bc2451c88f0d82089240ac8151b99227e947930306c5227615082249123049c01548659662295c5994861a30e51c4571485d87fa071a41fca8110735d445458a86897f12fc0864825972e31b45c9873f16d9202e3578c60900b07bc150822a8e373e246f28f770e3639223fbc69520e112be25794788fdb05fc38e47eb826a016463347db8fb62b1a3f4c04b030a02923edcae50e7e2b9a3ebc3d32afd1eaea1b809e8eeb0c6c99f4773a7ae542a0bdc17b09f643fa3b2c01b23251d8e127807e8ebf01640834759806e3a2a3a1c0cb00551cce8ac86fa8e4f1efc3de87b3202e4eca392c0450dad1c8e2b9819d2bcd1c8601c8c69042212548bd471da37e212c165471b9dea3e3c0bd943726fd1bf6024920688170a9420546f189f605ec9d646e988f60194378452d826a10242e944a38ae61ba4296449b8936128c42c46fb881215cc0ef46f980724a0a37ac03702fa486c94546f1833a0ac236fd37b14de0e7c28784bf0dbd1b962b993ae81bb037406d85148dbf197419a851501b65b1a36bc0db00551b5628595c48d6b4b6418846b3abf63792350c03523ae10ba25ec2951ad5129691290e4843f05bc0a1821f028657e4ab6875c843f12f487784a521b6087c2104689830205f4760467b830205f476144a5897a050c08643ad8df614ea1cbc50528f104bea3c811d855a316206cc33300a207bc2f7829d223e1294a419385072e4fd41d691a901b20474096812e8cf3036c862456b8bce15aa0f8c5e503e1197e115905f2cd1193e2f482a528d9193696b84348c870f4c90646379bc246b46ee42d787fa0b5a319ceed1d2e358c9448f728c5b455c98246218d4e113230cc50f08891846282853a8c170e3c822876887f7019480b881b015a0fec9824601ab9e21c22e5c5eb213d17062f593d885fb019417e45b5a24a02e22bac4f3062115ae28683108ac30b745934551855a53f22a6c5ef2349152e127916a8a930d841ad81bd0ad515066de905b1b5514962f482a518b1148e284836c8a374b9c6a544eda13e560a262cd4b09671ecc97344a78bde0cf223ac4ab096e457211bc2370d7220fc2df43a586960e92238c36106b606f4aef446f8e1a5baa222c29b07365222221ca1302d90ee61dc8210887f1024a98443ba256346a213c6a50d4e1112212c1352495108e2878c7e8843006498f441789ee1332209c0972659102e1ce828a87f7066c15991ca80cf0d0428a401d803a019a1fbc01d228d0f9600e860a87b30074b6543cd803a45a21d8c01d11d904a600e8128875b007457e43a5803a1b5a096c01d025908fe00e823e823b007408e4395803a2fd21bcc01d25510dde00e924e86e7007495b436d803a44721b5c01d24f10d0e00e90ec8683007436a433d803a4d7219dc01d25a10cae00e9298862f00748164315803a40da189c01d21b90c4600e8474842b007410a402b803a00aa183d0f118621e0a17ec86524550bbe9c093e10df6427c29e42cb893e14aa161c3f9216e0b62158d1ef117d090e14583f9048509fe02782b084d3532c05c426589e2086427742638bd20a3212fc313062a1daa12cca9b154210ac54e41c993d607440e681c913d90936289915084331a648b74213a652525441a951b2aba138cb06420189f622520ffc0350861059e00e80db0096059c34481c504fe04a207cc5d72599))) (q (ReplayFast.packedGroup 6 0x1dc2478489091a124a221c39b08852bfe31f80c895fb14241884aa58bd215d2519cf1b25063f224f1caa5215107260e489e313ee28ca033c06706212bde32280c88ebf11fc6c1875f1f910d561aa8351038a4c7257acfd126863f22578c7a325192ab624a951a94d338245568f1b02423f22392ce09155a24a47e446638cc605d40c08dca8cc758fc704430d94d2296c1708a4282cb49740a0c0db030e0504186839b02ca544433181f7227e0fe43924aad9fd60a5470449f7826207644fb4aab833a06a47914aa582fa05c46e54aa1abd23eba54ec19129690c660ce857e81b317bc88f831901b115fe0ba857f210e1bea54ccf172e163f82549c0a7118a24a477d49f793ee2a7c0e98a3495173acc4418eba8f5736b439587ab1ced2a1e20486ed2b1d2a061b58dcc94ef18aca4a4a739de6085c74e4a6fa5264c12532c033006236a2530c06b2abd297673a970b1d39295e0b9817d1ce924ae784892b1dc116de15285e9292a16dca8f8a379c86536a490c5b71325090e2f482a50736193c1218b9e874b036c98582d906ba0e92442c4f512251c968d487248c5305f401b82bd09020a5448f9685110a1e1c00486290f4603c418789209463303c7568c1325ee0274325858d005a553c12790f4911732b4658808c8bf312040d485f92e552216442888b11121e143f29387264e027a0b2c0db030e0e6c186923b06c20d6c0b24a159056153a509cef5268a3e3a37ac2970de92836017805921764a043c881730f0a333c76e475d813206043ae498785660e7e0cd844485370a6c1cd937b030e11cc186828b00360e7a070c18f0552258c070813e92c7258cb5245118d5a55fc4c3439f8536036c9bd8c33073e061c1cd84730a220b1c0b2951105160d848cf49f59b26175c9ad82970b2e43824f6cf0125063e724f5c0e12df5278614586350509277e8e0918e93bb4a4c85d49db88261e4499a49d99922324c04e8f7293af326464a809d1ee9274e4c680371a6127462eb86248a9f12042a74947a8f6251a0b3c18502cd273e01c91fc84d75b0c135466b89f64e32165c4fb05950936335824c92df5b0c7b34661806a25ba132d5d904c90e561648394849b198412648db893e236a4dacc8f191a248475248d98836236427989b4939b0d0438a49cba1321cbc36e853a8ec71d8c1144445ad0611cc22249c9852614a24e3cd671b162f0c5df809c938b518c8e749bb9aca36045de8bbb013926366b18bb5177202746bb48afa8aa1e2c3c18889202e1204457854f231a1c5c4dd898c93873a1c7488c09180e02724e0d5fb19fd119e2338014937f00cc02c8257248926f628783149377066ca6149b986ba17349e24969835226e214cc29912d126e60ce8dc4896312c4a8d49b786e6378a1d0d5711b8d00764548653074200724dac5d7057a0194800949d0f261c5c40f940f0ac526ce29f9099170525a68af8968930f4574a0f48e591ca56722b0c561130d189e34286268447194c83081ef075e238c11149b18b1a584a4d7d5d71df526b60ce9280935717c48d249a9a25639fa38ec49f0e3917f62fe95dd0861269e25b95bc934b448c8bf49a391623bba4ced1ad1ef9266e97a8ec893334bd47b1475980721d624cbc40b073a235c0f98ce1079d265671482bd1d41264e8fc955d2909264634c83cc931f01c4629498d9796348c5e389211a69116e42c882308b5153e80b854e931746f427849898dce56a24c3caf5255a2c024c2d5730a75260eb6d80b8927f506c0ce893e900b0a9c4024981a256351a4bfc1731a9525f615285252aae485a4bdc5e9054a51ec1ca8946900b17a40108075051649cca8f46cd8bd25c0a0edd1c703b50fce150865320c248fc402955707e659a2313c62928ca1fd431386250d9a15e490a46298d461a94314495da5e613544ae46df8ca602e21cac6df07364f1a198c05120c22014198839492f3093c8d94977a5923c3a4bad0611ec925ce972974692e34d9caf4454983365c1a22ac0510dad0d9e1b38922831b063422a426b867a0cec2f5909f269506360c6850904d61354885828122124bb4975445589aa140c2a48899294e0c4486583fd08aa06f41ae96ac92df00cc0188e8892d705cc8644969a36e5584898496783ee41124b2d1b7284a46ea4b1d0fb05520b1c092c1250389258632d90848c9b179c928864c92bf1e143d995ab267d257602b93b68403067410049498dc225224a9c5a512a5256e0fb82868fff1ffc9034957a5e65c548ec4955882620724a9d2550d6925460cd94ae929f13d49dc494da34a252e239937a92931b8c1884947ada20a942f4864f07360a2c01281f303ee0b64670835b06920fe4b18870f2c6618524a2d2c121b2463238ec0cf007e13ec0ba871d237e478c0e7905c902f57a42d88817014628da40bc5b12bd22a4a18ec597260e0c7440b846b2aed0c769c79306803b07bc32980470746007418e826f247d01860308e549243248448f494391520e840934103852e040a4a0c29514e901867e394550f06405c3c588890fc632ac0308fc6813b0a54490809c927f40648c649218f1624843c143e58fde0f9249ed3f5222d24960c186ed238a24943c4846b2ca924ee0cd95e68207165c0814939a0c224de7b094da80c332bc0304935abd23d12030c0611f912246228949b112124ce20d88d887f7) (q (ReplayFast.packedGroup 6 0x202e9738f0c85035b0c1408443101632f2462c2db116f01e4425c0a7019105de0b08457109605dc6718ce708864b2478f484b82ee38322e5c135035254d494881e0884b058421285cb0c7e3a7a2e5c63f1f1e379402c8f810d5a25bc94587910f664b9c77a44c5819e05c48c2442582c2109474f80c51b65109631f8f8f02ef115c01a842482c305dc0b08d7488872bf49a585ed0b9505860bb8d9902ee058422184c5094e242a221c16102ee131469b803b28aa110c246c4191b2212346c44443852a36449318442898b05dc31f8d6a865b12a46c8416182ee05846bf81771a6e0cb40bb84c500ca11ec6c496bb06d6352a262c4a7065b05dc0b08d7f065a13123d5d4670aae15fc40144c582ee34da196c32d02ee13146c8806525161e4489187b32ad64b9c4c044c582ee0194291836d09e613146a4862d819e05c40ce862c898b4a2c26287908887148c6a5432d9a2605de1968fb702c20cb406381770f56110c7b88f99110618f47d144438f5629344258f77052a048404f89290f06066c80b901b0c7a0acc7d3888308863c1a425c0650f5629343938295125206a47d28817910618f47da47ab8f5624f42538f9a8f57129c03280990e4e0a5409088171d52148c3d5481782fa148c54947279d2e12a47ba43fb908a45fa196c16107f60cb40638eb51d9e1c9c74f863d1da6220c75f4727817a129c01d92830e4e0a5453185231cf91c9e01d9283181a170473a448d8306127c93584f512190cb60b083fb018e0cb47ea848d094e18f48728789207e05f43938fc50e9f220c7ec47279efa1c9c7cb448da1ca1e2481f848d1f8a55ac7e6472b9f860c747e5448da1ca1e243e18783202a05f431e852306da12342798295180a3c2c18e8f12865b0fec19690e50f06405c982819b20360acc01d92830e56110c793472b80ca12a47f8432d82fa43943c19017260a066c80d82b300ca12a401d92830f1240fc395874f2bbe18f405e8817093e49ac978858d2bd23cac023850f2a1e0cb240bcf170887143c221474f80764a0c03284a90e563c7c7f0926b0a9a57a2395c4a70a463c7a393c49f25e10fee0b080c31b66385406387271c0a1cac31e8dfb02fe127c6f28e190ae6102437692f1109a21142f7882d07f61c5c3a7472b9bf6127c03297331c191c9e06380c31b66030c2f7852306da0cf4279872b12d2377c6e08df90c7a05c423f87271c011cae4b493050f221ecc8f68dc68b832bf40c785c085a70e340a4416182c20b4c1ccc0a704ab026457f416185a6058412a8fb7265213241cc92f51f5e4be47d34399a6521324a4a954f0132029c31e80c7112e4bd4599862b28aa5cb43c187890e56231480a87c307321eac75443999f5e494cac28f0684ab4ca4264816105a6031c12a92f5073215567f892f91fc90e6658e92f5292a18f4315972d07323b24b858e80873305f49be878310524ca42648399052248a46028f211e5e11fc2aa439993325c2c773425582c20b4c06393290992525497a825507323b1c97c8ebe873318acb968ec72e1639fa12ad2f52bd2205c05c935b0f161f3c1cc8783202e219c14b90b9087a212c7f0845d19a211fc25493231042528400580630572403c12a87f290970a5c85c8f88902f5254315972d02fa4df43c188290f1621fcaf4941f09e618f497a9329099202e414b9453180a3cac78f8555835215c42aa44939e725c2c76d431d83525612169c161092635d40b084931b3205842498d3702c257a40b08493116e0b4c2d880c50c7a205c6b582931096127c0bf871d23a22cc418e85d50dda0c5c6a8484b84ea5c8cab148179aae35840bf849f10950b4e053863d12861ab4062896f0b6257a40df82d32bd216c459c8d691a920a4c0ce8171102d2ce60d48aa70ae23672169cd591ac206a416948b782c2344c249c0c31bde030c99484c9292a124c6da92f51c1e11fc45b8e070c7a386c31585712e5a55c46e44493818636cc2d8849325ea383445b8e0489275254053863d25ea18acb9681bf1c1a57a40d48aa70ae23862169c571154d05869b3816105a635d46cc8d6b0926250c485c63d1b1234dc14a849f124a3672249cd371b2235acb6b8789207e1e0c20c890b1ad63624b6b8783202e124a485c183093e49ac48593c296673dd474b92f924c63dcc776862b15f92c7697a9329099252547c892f92e163e2c77b862b2e5924ee97c8e9c8c633e3cb858ef482c30b4c58e893b1a62343431885ef227245d4892836d1ae60acc0b093ff1a8524ee689863d166634e46d08573116e364c26a91d90c5618bc18b856912763532599c63d0c622cc469a8d3d2a3a4494376884502de54ca598c8b71b212c769b382d31a262c74318d1d90c6244e258ec63d2996359c6c78d870ae210242f7913922ea0db489282b302c205bca438d469287140c18994a685a74ca426c806b1016011c05e82d28e4f1c9cac2484ba37e212c97848b7aa3a474a169c8b70bde0b4c4a1870682f30f4c0bc4b1b86e638423abc7570ac52c6615193c8962f3fb4b728f2e961b1974b284b01999e02e249ecf711d4a0a5493185231df523267bb8d751f5e01648488783202e48ac2918f008927148c6a58d912d4e497a246ceef1d32494c7bf432d865a24f214fc5ef009e0d4c14f913903de45d489282cf0dc60ebc88d822b20be23242d185ab2382) (ReplayFast.packedGroup 6 0x1e443d9928302e6537a1a1c19b11890c16a9983710d020c1206cc0d907310c6e6c58d9306364e7a13ec63f277909ce14a82970a9a3cda0e1cd872e16351a06cc27301b2054e31d8fb681b309cc0a9827d2d8a1ab499484d30386031c26492f501b23e9c97c88171ee909ce06c803b04fa054c1a182730846172499f87890f8618ec99484c925ea4be40c0874f0c7a3c843478ff88e9f031c31d8b1c8b934bd454c434384fa054c06c82732652132497a83430c764be47f84343a51218ec7f2427384fa054c06c80c708461d3c13992f515325b5c3c190150f161f3c14a92f52a3a3c7c8cc87ad01961dc2139c5c90d5a5254b62806b2a32050c02283430c5609ca3b8c143008a060445495e90e4202e23a7c15301b209f40638423014e0264a4a95190b921ab4b62814325ea3214315871b04e7036c188957f2ba255a41394423a652134c35696c5038701140e1427d8c7a18fc31d827d1f6e03642118f77154e3e9a211c0d90c7609f47db863f0846129c464442381b209f431d8fb70c7a18fc0a98771124a108c3a78aa791063eea3a7c0a702822662211c0d904fa18ec7db863d0c7e029c0a98771124a3dcc14a812102823bf213ec63f04fa03640a985eb0c7e18f431d87710e9e3f747c18fc7273e10240c085730f121f0c0ef831d033606747e784231e1d1d3e31e87710c7e1d3a3b8c90d084d09f613e83988907115c6cc4399873203621b5cef72e163e4213ec0d902a609f40a980d906d600ec31d9283183a3c9a1b5c15301b218fc31e890d09061dc401d888325060dac795477180764a0c2f783171e2d120e01d9283183a3bd213ec63d084e18ec31f863d00ca11ec01d8a87154e515413e8783202e220c9458ff4884f050c02284b92bee5374447812d021d0bde032847b0076106404a829528aa4f3c3b882f70f061a142c782b51036097c213940d250a120c85988d3156f21ac87887c90d922162553c06508f63e240838f8e953f3df46b2890f1efd2a4e4418f128e9f3f143a78f80950f3f940838ff084fb3e2413e8fe0949b0a046c049a988f6019485a49999dda075c7b94977852a0a5c79a4971a6b2219c12b912c927b029c6818bfa924b3dc47cc88831f45070e0ca88dd03861c0a483c16f092a211a19ac9071bc9028e55b80a31489036619a80d91bdd243625c8c4c81b318ec0a98a9d01b10ac615894a513b5195eaca959d0b1a093c35040d99c2a036431f890d094e18f47028de51b8e067432b491d86323802094d3dd025206f2486c0d9183a054a462c05908ae2c2498240d9866a036245bc4192391036606c807903c1036631d80d9066b2a740a942598dda2dba06cc259014e18fc06c80c88283050c0c383350281036670688b712d2029c0df81531c0a15bc06c93e31189195e2bf8e1881b30364aca86572c7523162d88aa6916f054c0b2c0db02860114053818702c9096645b81530972064c2a19347078218f406180c5014e148c0df891d033a054c25c8d6b121a365c20488c504b124360ce890d1b39247605381bf1a9235046a881a9121b15c42048a9e918b58f42d848b7814e054c31f863d019212e40a19431111e5012405c56f2e011eae82795328d1f067437d41779a6a5c2c695416180ca12a47f041538c7605dc755816102a605dc03c80a70b86129c1b58fa71f3a2c0c78044edae6e52420a9c1771d5605dc7d7816102ee18fc45b863d225654d43c887b304d6029c46184ed019e14040a9836d23b605bc1c88b1889db172c783426ba5ce3bb20bbc1771d9e13b40bb816104d601649188079014e170c140426b89da05dc0b08079014e38542e1828104d60a0434792e31f8d1a3e8dc8fe484d7140c884826b12ee590c3bc949089db05dc767817702c213b470a8bb11fe113b60628ff10c7a3e4c2e58ffc8503115c7ea417782ee0a0431f863d094e3afc74f8ed306320dac73f428182c20a0427645eb814e06aa276c17702c201e405384ed0bd6170e979807323b2170c35684d5067602f4317862b0ad2442c62890cb0ce60524275868f09dd17ae971849f08ae04d40bf863f0c7a3e044858fd889db17ac27691d912864b2478b862b062d13b62a28617046e13b22f5c0a708ae13b426a91d925e60084039862f0c5615a4885952c89db3f146fd8cbd19720cf419d85eb09d906c60d8950e846f115c23d8035026a524499e877b0ef2068c4089017103610bc216901b272e118c2c7823682ef202c763880b02ee058401a805908fe1eac0838ebe8f57185c75f863f09ea11fc74f8db30ade54d40d487910f2a26a43d988570f55202e0bb880b118a3f8424f891d1f1e243431e8ff4923b3f844b8926a921b0a5449248c5901605dc0b08fe1118a127c09a817f0c7a3e3c7fa890b8ae62a1a462c80b018a3832405c16100b212a40bb816110161fac0628f890b9618f47f4480b82ee05843f58e04884b115c6fb417782c205dc140c079073107860538afe82ef058402c8079014e109416d81771b66202c7638281037e06a4945863d0f2a3b4c3e18571081207845518a9f299601f459585b12bd22b7a405c161084a05dc6d9902b04d105de0b08425014e05dc462880b05023c7c0df9719259605c4964842b2996065c48e480b88320164140928b0f221ecc405863d1216033c832918523b617540b783911632507a485c5cb1e55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72e83082a111c61b8ca3d8f0b06e63c22031d0e50f1621fc9608783202e46348178063001224fc80082bd239e1e1c3d187e30852036405389d91e1e066c0be803721f6018424f926b01ee03cc0e581cd05c927668728783202e24fcb95900105b610a406c80e5014e17a44e389471e15271e18b8f0c93634df494087830336405c3b7d1df088907ae3d1876f01e607ac09b8344935b175c14b85970bfd07fe008878710261e2c3e792c503fd253e2b784f503522f3c4a749a582fa00dc4d6499d856611124cbc4ad2d21178e8ec92f30bc60cf23fbd49b2d810e8e32c866907461fda4c4c0031fe5249620c82f8923b3e1c63e90131de224747c58ccf0dca3cda48ecc7d0006029c4bd48d780aa481c4ef48cf80063f9a464c0031f7109b624085d704da47c240bc9d91f55203625583cc9017140c25a91a123f5201e40696348f8f0dcc7e847b188ae4e6a3acc0031f291d3e26985052c9d1cce281954713120c42395d15d2e59190e07280a7128d102e0c1880686735b4415285e9095a1c1c19c920d25ae0f4c0fb8a3686730a942f484bb0e02102c4cb81f31baa0ce2219c01b0866102c3214707854a17a4a8f88d70ec91be64e380031b191bde0018d9a8dcb463c02a90c30b4648348c946e3a6fa1e1c3d18037093e49ac4d880f68d03580c8004637a2be4f622a6c2e926ca469a1f9cb792b150cc6028833100da0fca03bd32500ee15341ce448988fe06a44059534853f4c949b380550bde5b3c8ba829f0dc61ab48c9848913bd17260bf8585826a242a2bfc571104915d614a82971aa5153680e81f723b90e76888839d073646721ccd193086a13c4275801712061a3485191bd069a5ca20f0c5ef27ce4eec3834077a64a464c21a801b20b2240c888839b0a29000e06c81e1017a18fc03b8099014e0324a8d84bb095a09cc238914f0d1e47842e48495106a163431d93bd0c7a0cec4ef839900063c3c75b82011f8d000e3ac897701421e2c43f85ff08d6000c5458c0515263c22001ceef133a000c7cb439981b20e642a681d71d023cbc99285732a41153678c86f91eb50e661cc829502423c5c4418f2a87333e5c18884f3025239d43728ef0825306741cc40778c7e078406c80a723c218f405e81290192170c027851f20960cec25684bb04e611c403b42cf9d4235b410b8ef682bb0a8c143412983c2030c09480d923c2546c25680bd097609cc053863f0b9211c424a88350b1a4bd431d863d067647040ae8dc11bbe24746fe415d88f601940ae82cf1b925aec6da42cf859e0674b5d857f1b710b3e5408dbb05261d3a0aec06508f636f4b5d8daa8253057431f80d903c2029c064851f097612b405e827308e2078406c80bd0c7e029c064851f095a12ec139833b2096013c8f085c30c7a01de906914f0b0a0a8c09482872d5e0b3c26b812700ee1bda139c50f22120caa0aec0d903c202f48f0951b25ea030c8d684ad097637dc6d78be30656370c0ae862c800713ec0c085730dda58949028845000640548cc41e183c2026406c91e104e6029c31f868f2dcd09ce2a6827303c218fc04c80a70192036431e91e12a3618ec24a84ad097618dc7648ff919d633a42b9914f0aea4eba31bc0d923c218dc9c1809f052a3a7231bc0d92a36125431e8789207e4bc47fa454d84e6078405380d90c7e02643478fe084e7078431f80d90c7a11fc139890f26861254a8d9193005a041c99f80650f061e24a8e87c3279a0c746c24273814e03640f080990c7e1a3c31e91e104e618dc7628e7b0a9a3a6a31bc03709524394004878928921f0c778831d1e3909ce31f81e1013203640539137019209cc04c80d90c7a4784a8d863b095a12ec7608f8b1fda335c66a914f006e0c7418887bf0a261e144ef8ee5014109ce0d4847f01b218f413991f1013e24a43c18789202e1f0c94580570c6e1a046c7831d1acd1a06356951b2cfe12b425d96c52afe454231bc72b1ef90c6669a82011a91078606c80a703c20c6431f85c902de316a2e4d1e10d1e07b218cc1e101b218f48f086370c7e172428f80c3092a1a043998a730f6218ec18c8ec9042e3c8218cc90b026a0c6473e47b19e4a085c766474fa4e24bc2399cd351b2e35a46a48573081206743d891f48d030364061863d0e9d172606c91e10c7a078431b863f12d2212c2e48dc51bc636c4709873323e9172606c863d2a3612542e4463783c2036431e91e10c7e18dc21b80c30d02361c78a82171d791a063e386811d8a085c78e47c79b1e359c2a68d468c6f029c31b8e030d1f46b40644637814e032421491ad0c6e370c705854d863a23043de41e183c2036489b91e122565b9a0f0c63d0a9a1a3c0f0912b1c191dc609a94af13ba1efc23089a483c303640f080c50e9f147c24a81a924124b4c422884f00b20194a8e87c71b0a1bec9e6468f8d1e030c706468f81b218f4a8d8495018e153406185c98ade13d40d492d30a560194422884f2a3a1f1c6ef86fb1c01153606c91370a9a17248958e028b93036431e91e122561722340d5350f2a1f0c0d4847f0ae20c744ee81351d3517260d4847f1b5e382c6878571026a27722a6c0d9235a15340618e028a9b0364a8d84bb095a46b431e80c301b218ec063842917c62f842a6824d13be233a2a6c1a91c1618dc6fb958525224c12211c09508fe5cbc45b4399a60a) (ReplayFast.packedGroup 6 0x1e14a894709aa36125441a858d000611bc2b286f501ca029c9a18f7f196a4bdc7e7811306711bd604c80a7132e143c88480c9017a20d44c8951a8acb11bc00180ab00c600dc04c80a70aca4cfc3c5887f0dea3e147d08cc519861c244cb83170192175432688351fb6163414a85fe8e133f4457a8aad0ebd1bd62b2800308de018c7dc8037267e1e0c80b9305033611ec03281070132029c32189888dc7546c906839b227d190e18b850f2bbe032405e8567106a546c36d86298b0648322b2c46f000602ac031817d0132029c7d58cd91f1a336c321872503523f8c28780c925ba546a237c003015600dc2378a3308de000c1008f2888df018c0be80370132029c240846f267e08043c190170aca32147778eed186e01940838ef30676032447788d7106a3bdc76d858d2df915960318037239e4004b958d45187a310461f8efb18863c2c41a951b013a12b40468f0e88df02ac031817d006e11bc6238ef11e12311477e809d20023c643c881130f0a544c770446f8902000c055806302fa00dc0539283019e26947be8f9900b20af40308d7b197e20d437e888b1f8502ae001806302fa00dc072846f015612942b285cb234246b47a989bb14b202822e5c9b51f3d1596031846f015615942528099014e1a3c7cd972b0f221ecc97389ae894b0af4252456588de02ac15e8099014e1a3c252806301ca26d41b98fb6815702ac2b28063006e3e847e09283298a3c122b2c099014e1a3a055c46f00c602ac7d0880b235a3f442e58d82815705f401b847b00ca4a0c18e85650f06405c055819b0c5243ec79146298132029c2819109017a1a3c31486188acb00dc04c80a7123e028414885650d1e18661b98fbc8acb3ecc8d08f64863b0c74948928a88df11bc0318099014e15943478f708acb0264053806509521a3c7ba446f8a060c442378c8500c600dc04c80a70d1e24c47b892831dda063c09f446f990a018c01b8099014e11bc94185650a06442434789a71dda0cec8af83cd213e5a422b2c46f00ca018c0728099014e1a3c393446f80c63dc48d691a110164f343208f351efe1bd47c141cb88de495208ac3730c91018e08a80631f020454031806509523e3c0e5811521ca1e0c80b842901b24c140cd85030aca442405e84d106e60f340ffc9a70c9104560e590e50f06405c08a81ff00ca5a1c25493050336406c159842901b21864a61864712e518660638d908bb7031c6bf41ff839643943c1901708520364063830305f635fc7eb87a924fe3c3208ac0c70c8a43943c5887f08520364053811503fe5a1c2418d9b135a02e20ffc1cb21ca1e2c43f817d149a57a40ff88470a061254188853b0baa515a0ffd0e50f0e1e8c3be8783202e10640be8037012a176c02c81352a6a01fc7a791af0b2e0a5c0ff45dba1ca1e2c43f842901b235544d68d8285eb111478b41cb83960bd48728783202e4c140cd901b05660194254803725065a1c0638d910c32352a0e5c0631f1243943c1901705ea00dc94181cb00c649ac2ed95e91f25176e80d82b32af63bd217ac0631f02072c7e2926b05ea57a47ea42f5885203647eb81cb1f8a127c935858d018e43943c387a32ab6204c3be878d006e0bd402c813500fe25e453d42f5883236045de82f90573238c2c7859509ee13e43fc41cb80c6072c0f5c6451f11072e32286411f2e15cc552972480c743943c487c30f06405c21480d902fa00dc03185db0396125424f86e303d63fac7e48fe3250617a418b8f1a83d705f421480d921ca1e0c80b87890f86018c2ed81cb092a127c37182f5056600dc0f59283260a066c15c90fb1e590ae61b982b91e451b8e0d4970b2b0a4c147888fdf1fb63f2428487088397176c03190e50f121f0c3c19017085203640be81cb035256149828fdf0c823f6a0e5c1cb21ca00dc2ed842901b2018c3c1901703d64a0c982819b21f63ca20f5c7c71fb5072e87280630f06405c21480d9039615140d4930515e9072e2ed82f500c643943c190170852036401b81cb260a066c94181ea83973f6c0e58af483d710a406c90e50f0e00dc0be884705661e8c3c1881b202e106404a847b00ca52843108f2903d641fc06586e30573193c7fb41eb85720ad41598cf9012a07ac065857d0dc7143c118457d92ea3fda0f5c76b0afa07aa2edc2f505720ad421480d900c633e487287870f06206c80b841902fa00dc04c8095052a1b8c23d806514c64c14a50819b11e6211c9ac858f0b2a18840f589d901a2277422684cd107621642ed87c90d9243ca4eec5f5056a0acc67c80952166176443587c910b213e4534957b1eb91886352862093b30a5440d817d006e07ac0688ff30a061594264844d2166176455b48f38dc60a54531842901b2018c7f9849f0dc610a406c806311e63f9a2ecc5d90bb64d52479c4952a8e4e6c373842b11e5238e22e842c8dc710a406c80631fad18a601b85030676457c188909f0baa551c37390f285eb018c8728783202e10a406c901b1fad072e2f48373062e3c441008fc880c70b6c8728783202e10a406c817d006e029c8179001231a5cac49f80090336018c14782950522072c7a98f0f1f9e43ecabd850f00c2159c17a86e280c743943c19017231a40bc004893f2e56400416d878b0fc6018c0e58fd5057a57fc31441cb885203640be80a70bd2072c7a783171dbd)) (q (ReplayFast.packedGroup 6 0x1ab404c80a7096e032405e867305f60c0caf941c980f201843568099014e19bc338865b01920bec181915d050d039e030848101ca039c9948451089e005c02b8075134a1734b56944b2e5a12a46a440e780ce0184356817d01ca026405384d309c6138407386410c8a02f4064949501ee052c0ce81bf057e173412e834b06ae066420a81c8857f039432d85870b02131ca0f84f30a6655cc147888c81ef018405380990c8a0324a4a864100ce05f407280f726e21fda12ec4b706ed03dea4a865b0cd2161c263872f2e5a507c2998535107e3caa073c06109c2138c26984950d5a12040be80a701ce12dc05e822d0c8e031c181830b11d209740df81c90a7214d4a0f82bf0ce61b841e7831f01ee35442bf8d4881ef05f401b80cf0f4a03da15fc0610b0e114c02b89a51a95097603086ad01ce02f426984b70e5508b603080bd00ce1ab439590e52e321e0c80b918d0c623dda0eacfb721ca0dac3c182bd127e405c9918f2081cf018426c84e109c6134c2648067006e0394b4785b3098e196432d869d01ce07544c6831b091a43920eac0e700ce1924030949b0132029ca4a85cd20124dc41ab81d508424a6c0e2876907fe08b405c871b2e320a4415e93a4845b50ac1df83a90509039e323872f0c8e0184063830306160c2412e822525f208b2033c0610132029ca4d80ef09921354269821300ce12d425d84e309c2032418586470c8a23a44e680e704ba4be46cb8573104909766c3857f1b1d039e322864705b60184185830305f61ab4465813500b22734240803704ba2a1c05c85d7052e289c87888ab01ce280a12ed713050d019e03080ef09aa084c26984c90d5a05f40728099014e464c21a801700aa114c3339217069658ac83782c111d2097415f813505ea17d432685a512a64b5c851819900ce1b0c4f989e713e229544f742f5a32601541cc42c18c82262a15fc0612326015421a86ad01ca0264053825d057e361c116895306310afe03092f91b1108862b8822084bb464c02a8063073108b66c98d871ab2273c6cb416184260322055c19b202e02aa09bc30305f61ab4af9828708e617c484f874f2d6103ee01b8183244d02ae4ce907c80c719143474061826e02ac0308065001203ec0318037096a46b48c98d7d00320aa4a248d4480c3018c0b080a700c202f407041618aca12044d2813701f6018c05584a9235a352209bc0fb00c615940308059017a12040be8037014e0384b8c928081f7018c40580aa80c71594240806102fa00dc03180fb018e0bec6bd8065250612946a34107818e362207dc5650902016407d87f1015903ee2b2806300c20acc2408059134a05f401b83bb05e9018e08385450aca1204055806105b6018c0be8037012a4cfc3c187870f1a405c40d877d0f4652840b0841b00ca406c12f8621057e0b0407d813500fe04dc27b84f9045a29ec1b487fb068a210c3ec84cd04ba1134191969c845b13e427b81350c42128428c916706de1fec4218655099a16ec226413785820afc24080650c42106c04a88310bbe177430d844d026e12642509026826f00dc53d80f308160da40688683045903ee2a283a3006e4cfc3c1901720360afc40d848100ca188404a841b04be4c14190813701f6208422f43218a8a0e8c01b933f0f06019404a841b04be1e341008481017a111424a84992a36464c21a80550bb613cc190851d0a320c442c19713224e1a6c5a645db88364dbc41885d5062e31446a68bad011911162a283a3006e4cfc3c1881b0902019431080950836097c80b901b29421e1c3d1878d02fa29ec07980d10642102c41886c70d06177430d885926661132190d01720360b0415f881b09020194310841b294211ac27c8321089a13249db43218b76117c41087f306421dda1d1c037267e1e0c80b901b05820afc40d848100ca188404a841b04be52843c69429250a186c2dd883109ee13e4266883b108621641d187fa82c301840b080590bb5058601b933f0f06405c1008565090201840be9281015a066c15984451e19041e2b2848100c200dc0838161267e08043c190170c863c2c37a819b0ede016437146f58aca1204030817d23e21b8e0638d7c8c8720a480b8481129d05860838fc303521594240806102fa47c40638d7a820f00dc0b0933f0f06405c80d82b30aca05f403284812502066c083928300c2111478f456580c215942e5c0031fad159631f803725060bec794806508f605f401b84a5873e4a02055c06100c602ac032847b02fa00dc87292810f06066c80b901b056611144f6446f89565a42055c0631f390186031803701ca02ac237856500c212947cc8f710b964cfc3c185e9202e0c5cb958f9a894b01842b2846f000602ac031803701ca029c2528817128e3ea2252c065006e4cfc3c19017205e3dda1d1c13709420c8453d40618aca1204237817d006e0264053806100ca0e8c1dd8642874701840328565090211bc055817d006e1bd4252933f020e4a043c1819b202e40bc80d8c8519020acc1d186e2894b019425284a91f0d1bd603080650aca02ac37a84a5190a3e1c6b3928b2032247237ac06100ca15942408037267e041c3c19017205e3e3a030c56508de02ac01b86f500c24cfc3848783153e405c8e7972b1af90186055800308de159437a817d006e029c7be8fc300c25cac08987911e9a) (q (ReplayFast.packedGroup 6 0x70c01d8091003a029c1008ba7174a2ea469a809d1a5e05dc07b80e11a6508061008091038617d401d8bc7179602746b4830913ea56746ac42018122070c2fa803b014e5c2c07b81e90df20a6c6a341e9ae160b246a541d5a3c234e20e1c0a923c235d2054c01d1a6d024600180a91fce1bdc001809100c2070c7f982c90972065446e93490e265c2c0d48f2d04ee0a5414b8ef911a23ba20e1c2c91f663c1423f81ad05923c140b991f0826f1c4c46e40e7852a25c2054c6f7121e2622048c00323c20182033d1e11d050186768801d8132029c030801d00061ab40548067017a032432385e30122114c22884c909a6039c6ca8da308fe15c4ab88d4f01eb5cb42c380ef831e4baa073c0610122114c0018067014e026400e80c90bc6526c17d83032916039a048c0610006019c00e85e30152015c196406781520184001801d012203d426a806701de35e2033c00301ea43943c1901700c24bcc02b901508ca0244054817d003a00dc2408067250215246a140f5812202a4001801d006e03d40338d711ae603de99f86430f0503d605480610006007407a409183aa02a40308003003a43943c1813701ee02446c6951d1b2903dea638d8a812304dc8728783202e1e2c43f878d083202a400e82f9135a03dc6c381c30122355a07bd0e50f0e204c3d18783015201840be801d087a5474a738bcb01ed04de09b800321ca1e2481f8783202a405c20c81d5015201840be801d006e1354979805708ca07a42409281276e066c2eb97071a9907a60be84d501ca367c1008d4f0a1e06dc12e856283ab029c04c801d15ed03d601b8d8d0eea3652054c01d0132029c57b8bb1000602a40ea80f51fed07560308003003a039426a91d925e601cc03a80ef03925ab4337865b067a131ca1182d309d502a609b800300b243940be8783202e40542328789207e01840ea81e90402066c05482b304590976979801723b213543568667039258d4a2591012845092e8ec86ad017a191c403422da5e601d401091d90606527a100c89921425c1c2798f1b0c8e45fc79841e9a1ca1e2c444806102fa09b20eac00301ea000c5d88ff2826f029c04c801d019103de01b849f057249aa078d191267d0076001801c80d712040d4972b24b63e5a00ec06125ea007405c813701ee3fec09b806b003a03c4872878b10fe05f4af482970c0a4d6444986e7092a11acaa28c051e5104de030806b018e03c48728783202e525407385872e5a18c4b95893f1e3d03c603082131f720184078806b292a039c2c0852481e30184109806b003a525401b8fb701ce031c2c389d7112e5cb49318f0080d7018497a80f100d6092c09b406b803a02e40788fe721ca1e2c43f878d01e203dc7f28cd1199a01aa07bc0c704b903c603092f52652132497c8ff300c2084c07880c7038903c6030932909924be497a801d01e249acaf48ff081e3018497a80371f62031c4eb406b88320184a4a85b900f210f42eb82f9052e4d642cb88670c0607a422e86c90936208a00ec00300c25254023806b01ca224400e86352af50076030804700d6039444880f1003a0c5cb96821301ed04de0308213265213247d992f91f5503de7fd8fb91fe647947f340f180c2031c05394950226036449c401d80c24bd400e4091aca64c8a00ec61700c243943c387a3008e01ac073801d0262024403094950b0e031c053949b053a49da00ec04700c2039ca4a858100d6526c0be8037003a0a3c115831f0e8603c200ec03700c205f407380c70ce2526c03386ad01421e0c80b81d501ee04dc100951d1dfe275c00e8fb6826f3e94b958f7281ef011c030806b026e03da0eac0c701ce196c337822c826f1d0c07d40f782fa00dc0508783202e03dcb958fe081ef031c7c440e780c2072409b80e701ee031c264825d0aaa018207bc0e700c204dca4a937101ee031c030806b01ca0754023957b11210756af492f724d63e22073c061026e525433380f721ca1e3420c81c909a6039c35680c703aa17d417c864909e609aa0eac061026e031ca4a86670392134c07380670d5a09740ea86490a1209ae1d689a70ce5097603081c5814e16da09bc0f721ca1e0c41480610392134c26480f501ce120404c80a7026e2bdc06486471b26499c6d04137a1ca1e3420c806105f213cc24686ad175e14ea07bc06101ea526c03380f708a6199c12e813700ce03d40e28fb70bae018407b84530b7243943c588890902097431282bd0cce1e0c80a81c909a6039c01b864913ae09ac28887052a89097603390e50f060184125951d1f5d092e0338fa681ef018402b806b01ed072696d8450838b026405381c5018e2bda0e2c0610c82072402b84530b9a0d5c39a89b9014e071422884d30992199c00480e700ce1ab40be8faf25f252647d68f9706ee0af43868cbf2a8a3c1a0e4c06705e903de2548d7281eb019c15f8059090205f401b90e523e212a43c19719202e473c4d88f8e81cf0184a4d806702fa00dc24a80e700b204d496581c904ba40242e6824b08a24eac26980f720a60afc872884709521e1c7f887a32bd25a1407a91b31f1d0afe02c82f484bb0184033949b01ce072424a92cb00b2039422988e7089e005c27080f720a60974263869d057e0bd62548fae857f04d402c817d006e439442384a90f0e3fc43be87632bd1097603088e700f2) (ReplayFast.packedGroup 6 0x19c768803b003a01a404eceb7182e306404e40698076019434096850d11019e01d842901b2106400e80951d463a6c7508e990902060494185d726fa39d43c190170f92406c159957b1d0e4d642cb82970a3a4cba000c01d000201a48d691e12a36019c05e8e9d1d36303497a8e9903ae517c73a406780d2546c25d84ad106a16348f091ad00ce000400e92f701c2266c7608ec91852309c75b81d7028e3a02070c0692a36044c8f08003003a029c612833880d300747558f7701c241ac03480570042019c001800100f2029c81787910f2e1e1443c87e3111204847db864102520a3c2f4828b24e60a1a094d02f0f2e1f8c15e82e9024b10247dd4121857a1204325829526b6491c4e88235299e09843e9854c81c303847db813701c23edc00081211eea4bd47b889bd1331048612780011f5e4bd40338003014e17a4472831702423d047cc8291081d0486033953d1e7e075c76e40e1849e019c3258f7680cf000c000801d00ce03848f088350dfa3b2c6168c2b0119038603385f5000600047d992f51f42038430c8faa81c3075c4de8f0480cf000c000801d014e019c7d98f7b1f7a3abc97a829502ee3e82033c003000200748f0951b1d963a8c6168c2b1daa4bd414a92dd1d72048428780668003000c03c801d025206a409291e11ef603840c093430ade03dc32180010f7a2114a499295060a077a070c54501c247847bc81371ee504a62a280e100060074053812902d20a3c14881c3235a304460a8ead1d12011c11192351259070e001801d0386546c24a93431d82044c74641c3835200747578ead1d4e3a24b95947b0f22257c73b4169812203840948003003a05a475f934329aa12543c1951b0c863aba0b4c129003a46b47554129800647840b48fbd23c2000c09b8fab03860a4409441c3830206a404f89290f0654747d04169ae561e443c291e10352000c05394c902d20a3c0e18ca7194a3d1c18d95f91e06257c7d441c38f0a5324094d1e10006029c2db88e502823cfc76e8501025105a604c809f29aa05bc0b9821f1e8e090c76e40e188fe024403c85f501c20a540d4938710fe1f8c444816903860af432592f7248e153c4e894cf0cfe1e0c11a857926b609843ea859c8387478400181c31f424ca426492f91f564d3c32441c38006029c0bbc12102823c120b5d5192aba52520b4c5f5000600740b48a311d5d05a60d485f50006024404c8213106a546c8d6858d092a4bdc9a1867b0e4903860018079024a47840708f7b0a02175c9dc91050f063dcc9ad95f91e65049600e8e972a3646b424a93431d350386001801d23c218cc7768f7b01ee4d0c01c849519163cca048c5eb012205a42eb812505720384240816b059205dc20c8f1f012a06a4a9a91f10f2205bc3fa84f3224105de15c812502d60b2425c851701c202440b491e10902029c17a8c39118630ec8f88a0d02de07bc199959d021a550c09e826682d7049415c80a702ee05ac14d8f1482d703840488481013205ac0d4908323e105de070890f057205ac78f416982ee0ae40b48f2682d7029c14d812482d303840bb8059005e0244240812505922a1a092c099014e032415c801d1cfe03840488481024a44343c190170611049600e81c3051e0384017809109020afc18487910f0a026c26d82c702de029c487839b12c63a348d2847302d204940b54309a0fa07a64c390ba8387007476380e100b2070c07082b902ee07a400e80a71d02243c4b18ec0838731ac66741778c8a070c0f482c902ee0c2405e80e10122185c053890f18fa25ea184c177017a024430b80a7190225ea0f4c17704d5070e0bb82b90c8a3bd20bbc2b901c200bc0488617014e0b6c8e787910f0a05dc0f483090386026a184c01d061239dc08989c51ce50c268f08f0083d301640179685003a07a478191e11d0107a68e787910f0a0164017968503d247846538ca5221a0a3c18d41e9a39e1e443c28059005e5a1416d801d1d5a30a461394c90dca270a0bbc30901c202448e787910f0a0164017968505724434a64831902ee07a44a68321851e31cc637831b92960e520f4c09101c205dc8e787910f0a07a2123d06103de3d84015824705b105de04880e105720164017968502ee3c9a18cd1cf0f221e14a6484190f26207c3cb8889102201640179685057a0b6c2408617003a025405383191ce63a046009061126e3d8416c824708a639e422b93970996312c31394608633473c3c8878526fa05bc02c802f2d0a185c00e80a71d9e0b6c121430981c202448e787910f0a0164017968505b60ae430b801d014e0c6418494c905b60c6c79088e51dc50c6e9be816f29920b6c4a682431ec50c6607082b901220164017968505b6185c053831923c20bd47d88eff1936325c28b897a8633007407082b901220164017968505b6185c05383099cfa251c76442f5a3c23bfc1648fa485a7468405c42bf803a3b1a15cc0e101220ae43c190170f510ae64b580e084ef5764339426b803a3a7a116c4f50bc107a616d8617014e4df40e1c16f0485038604881c301c208b40f48bc9179a364c1358d690bd20a941ca893f1a9109ae07081e90c8a364a0f4c22d01c2070c01d8091014e5c2c07b81e91a8e362c135829b1acd09ae5e08bc50c2e029c16d897a845b038400e81771a710806a6d845282ef02640538af681c3)))) (q (q (ReplayFast.packedGroup 6 0x48620c8175033a0ac2087c0db030a0d0a084c457085d03de00180a701df0abc937804d0bd244d43298223075e0bcc88d40b1833a104c48840ab8722053c05840a98002385a04ec0010123000c70b40758002344a039c059057a5272030c669013a097200ecdef0003029c04c800115ee01cc03a80730002024405580610c2e007440580a901de3a5c3d885e31d3103be000809100e6202c0308617003a029c75585af0bc63ad2054c001015102ae03980610902000404880a705b60af40558295115603bc40588af0076274a077c0ab00c2000404880730a060a54890950702de1b9c04fc09f2022491a055c01d1d9e01cc03ac001121a0242039c0010bd602ac7f280ab003a03bc7d38001015636240538419000202ac0308091017a175c30b85af1f8a334c97991d90212005c03a8073242e5ab43c18965160103be8f08ebe815702ac03080f70bae000407791051a95042603084810002257404840ef800200740778d3681ef00046cc40ab81ee02ac017806101de4cfc3c190170f523c9a07bc0ab003a3b3a055c0ab005e03bc99f87830002024403085d700b2120405380f708325c5c2d793b709aa3c3207bc061030200bc99f8783202e1e2c444887f23c20004048810901ee591c4e7858d2b2a09b479f410980c202549b784fb1e0103de03087a90c8e3c1a055c0f700c212040c0934123e202ac3c140f78002024403085d7005e0164240801d014e4cfc2388783220a03dc73b84190b5e4edc26a8e7881ef300c19d864711ae3a144e78e7281df000460e809080c3000c0304067a682422437d4061814e026400080c9014e0264000809100c202f403384d523b22bdc0e4865b0cd2161c19e809d0a1e191c181830b0e2a03bc1a490a3284613bc080810507a903be979807309aa092c0de8568813b4bcc03a86ad09aa42842b183fd0e6258d494b90f680cf3f5c00e809d01de029c03385af1f71019e077810901ee019c7dc40f780020244077802f250600747518ef91ef60b24287845701ee3e32084c001003a0264053810923c22bdc76a41098002042404c80a715ee3ef2085c1cb06210426077800101221ec47f380ef005e4a0c22b800101224e7c3c1946b0a1e3ca207bcf6b273d03be0008d9a813b4784768406788ae0bda000c0c700ce000401d842901b2007404e80ef01ee09ac0848e9325060a442f48e8314c60c5c76541098852036400e80a705fe24fc14889471ce503de077801d1d6a0004033842901b20712077c0ef00ce17a4000803b08520364084810f02163e147be8481273e03dc3c18f7f202e405418b89a28213050c02284b90c8204243b69519292a196c804410b80ce000421480d9021e000407780a70282042c49f8f0c821f4bd4a8c949508922984b8e9008821710a406c8fd682130dcc320842681df019c2f48143008a02740008429014e0a9409b814101de03fc9be8783202e406c159951f05120094a1395f081df10f401d928301de1a040c0892a81df00ec941842901b23ca2070c109120e043a04ec067000210a406c80a7008e17a4123892d20c2194c2d385a11ec20b641af848f062101a62b5827680cf000421480d9014e019c0a1809d051e02f4034959d03de565486192770be216b4346826480d3029c033809d01c2050414b8069000200ec76d928309264bd44bb40e19f2601a604e806900ce050c000842901b20a4414a893f01c23b9caca95c9248605ac3408f0e81c355b4190409d80d2019c0a18045000210a406c80a7013a0af417f93f70f161e0c3f19017205e463402b906b049e192c17280e1127a330449f972b039a07447878fcf074a2822070d06b049e192c21480d925ea29840d4893f1e4102767c9809d25ea019c000842901b22984318409d80d212042eb8001012a10649fb87830f9213cc033809d032a448204ec06700d2000424085d702ca00ec04e92831de902767be97171ddd01a6033800100d2027401d842901b20a4414a8f6d129a5654796816b25063f6a04ec001085203647ca4069813a00040348067007610a406c8fd701724a0c4a68f28813b000421480d900ce4bd4530842901b23fccb858f2880d3000421480d900d2165c7fd406980ce050c02280010852036403493f714ea403c3c58783092a1eb43e78005063e043c06d8f2880d3093c033951902860114000842901b24fdc53a878b0f0612543e7901720d6108401080570216043c92b816f0e421eb4034901b0566511c1d7828480d33f4460e8f1080cf000421480d90076007403386ad26524bd426480691daa3a8c6158ecb2e164be47418ec30a12507c8af85d50be6427c09190f280d3000403394950b724ca426492f5003a01a404e893b1d350276240803b003a0af404e899b01ee3b02034c4810002019ca4a85b925ea4ca426986ad003a01a415e809d13365c2cb958e810f2e5cb444494ac813b5b5c9cc89d080d302f400e8a5d0a125cb48af80ee80cf000401d801d00ce027405e8c0d1d423a6494180651cea01a414b8e870552587c4f591a480d3142400e8c0d27ee495c3c58e9d10fe01a204ec03b003a038404e803b003a019417f86812d0a0a440b796371852309c74889ab27b1038601d842901b2007476a8c2d18563ae4b6b82952506298c3c58e831d9621fc287806988de1ccc25b83cc80cf000421480d9003a) (ReplayFast.packedGroup 6 0x30c0d38d4a821f043c0a380030c91051e03a8cb3028e05ac03a856b190a029c0c584710386412c0de96fe838701d40a3818b1d3e01d4061810f1f2e04842408ef50e465aec02c8d62834735ac7bb92e91d3d051e03a816b021e3e5c2b98003014e17a493683170036369c16181f51de903ce09a80f2821f05ac64280750186043c3208f772096147c34c84ad034632240a38ef483474784090807502960504167410f821e190464281210006145c7c98f8100c2050477a410f80ea030c0b281210c823e4c6b5845725d23a7c0a0804b1dea043c509416b9f1e059609084810006029c2a284f50ade06a40d180af0f32059417c895902ba245a0b2c16b02ca3e4a0b5c16502d606de3208f968347059403a80c3035215bc27a85450242029c89581bf122e068c17c81410f3254d46a041a382ca05ac7cb864100ea2a740618121014e35b43f5899482d7059403a80c3035213d409084810e3208b4244885310b61ecc3cc88b12bc1059603a80c3035215bc2a281210902000c05382bd231a1e5442b822d02ca05ac0ae8a9d225606dc7428141034506de3f593ff1aa1068e54e80c31dae34f40778dd71d2a095c547416b824212040d4918d0f2a215c11681650f320af403a80c30ade13d42a280a7152a25640df967121360be40c58589164e296c0e98a092cc65564659970f1b423dbc12b8abe82cb04840d4918d0f2a1f0c3cc82bd00ea030c2b784f50a8a000c0538a9d0c820a8c89581bf152a245c54882f902ca077ca79817f1d0105961719165151d05761fc92fb05b104860ae81210eb1057606280748243000c03a816b02ca04840db81a304ae05740d48aab2a5e3d920aec16b036e068c129825702ba115c01a847b000633e498289a921824cf43c887930d4a086c2bc81331022207c4358871085a4e5c4178841092e12742cd84cd0bb2108a0d1c15d08f605ac02c803508ae1a849fc808328e6068c3bd87791022405c40d842d2036118c9cb8497056a15e430085be824305948f0815d08f605ac001807502423ee401a845727f2066c0ce93451e5104860b581b702ca057423d805900f2000c03a88d52a5e048479441b782ca4784464416582ba11ec0b58059000605940db91b92d7626247dc81c3062e3ca20e1c47300ea02f48849734837b013c21c86290a3d06de0018ed082cb05940ae816b000613d43f58489034e3a0c40186e8834f44ac03a416582d601640018075034e1fac18e817502c9069e0018ed10ae61ce40ae847b02d601640018cf902fe04d401896bb14de58240d381a30f7e1f143de87c1224620b480b881b0efa406c310807f056a096c12b87f3113606dc97886b70ea506de15982db00063ca42be96e9062d05968958e8282bb05740b5816500063fcc3f58ed083630c5c287817798ea053c2b1415d800605dc0ae87b300ea000c27d819d23da2a74768415d82d6000c3c881b1033a4f7c7eb82b300ea000c26a91d9293607242c3815c8363000c0bbc5170b9602f40308f2882d7000c0b0807482cb2a7403a41618186366a0a7c50d0db60c42076c22324dd03565cd80b88163526c056c645054e17a46d388051c860802054c04f243d01d605480011c2a01d405680a7000602c4076951b018e000470b8be717ca37946fd8cfb126502b6056801c816301d40548003018e1922056c0d5015a01d40548003000238546f28e1717ce2f9470685d7057a120497a80b11bf6371c03290010a1e52743c881b10e2e21e44088567258206dc05c826f008e30746d99641237d03560638074815b01d406380030002385c05480011c2a00044428de480eb000404a80d5029e212c03a8059013a12042eb81611bde383420c88b720ca1e646e381e90159058628b80030002035405e816500c237bc0b08dfa80c3143c26a97070392158c0db806082c301d40b0880f000200d43bc884b0152115c8dc8109279636cc2c6961527c505a6264939682cb02740a780010282371a0b0c14f013a175c240809502ca052c27d816108321f220b2c075013a120480b90bb0336035400081651bde371c6fd850f08ae51aa0b2d7071b8d05860a780d5000205046df415589ae2024a8740d581aa053e05480011c29035600080031c2e47840018001014e0354064864712ae053c27d8e1900ea0bec8f085730a2e00046d996e71b8e0e7c3b8414f8a2e000404a8dfb2dce38649b783fa81ab000406a8e0c81db191c0b040d5a3c200046d98643108a1ef40d4856f0bae12048f0809502fe48240ee8495026203b48c984f109d6015455d84c912da4c4a054c003015102ae0008e0c815300040558e0d0152191400086410bd20c5c6f28e191b8e15cc20482bd29e5034e13a833515ce238484c95cb15c62b943a48ac6815706a42b784f50152120432285170002029cb68864101563e5c5f68be917d60af4b9585f912f61e443cb87951b9a1ecc42b817525ce46640aa94f32d6a155c6dc80110012034c06a839307c6101447288011bb61ebc41e879d1572133c12885bd047102aeb6882a5035217a427a80a90902191428b8001014e1c64116848910a6216c3d987992e562f7c685897b0b6e36f46ef81752332055403280aa8283053c00684810282053e27d85d70902276c17c80090f764662058c0b1001a0506009929c825345744ad8672824700c409a92c31245)) (q (ReplayFast.packedGroup 6 0x2514a658d3e804f009c0188059026a54d43c9877d00fe095c06c82690139059605481851de902a604e80d9086e0614013847f00a6000c0c881651ade358c2eb80a882cb009c0d382bd02c9069e23f8027013a03640c881ad086e000c6bc817102ca106490782b30baa1ee20c8c4c5004d062e4928052830b031404e416b813a014c00185f5018a19220aec0530b2e106404a9353092a17fc826930681b30274062804b1f12057404e802700a6012c15e816501b24a7c07ac0f50171057602588ce81eb162478b40d981b20274013804b1ace0af40b2898081b3030c04e40a98832484a04ec02701b2032c07a809d02d606140c580a70a8a0d54001800101522fb40c7815c831706140008ddf1f2e15c438c80530352032c28485d708fe151400193050f2e1e5444488570c461564220818f1365061623f8001030a36f41108f96830b0af40b28001015237320b5c053004e036407a809d0bae032c00080a70d1e05ac0c28dc7000214040c5862d1bd1062e280891300a5061623f80011bbe59cc6de416ba98a032a0aed0fb07364f640ae913e81eb036405380c9265203d409388a9004e036406580a70d1e032404e80f52652049c0c281a900a6175ca4a85b9000205ac0b892cf1182373c43b93f10bfd05ae000816b1b7d06160d480530bae11fc2fa88a90f6e1064909816b80a600046de89451b750596067891481eb029c06580c92652134ca4a80bd0d5a03d206cc00101b2012c70240d98c8e000c00080d91c2d042e3a58b8281b3000470c85710e3206a406385450006029c18588e9150a2dc40df96712cc628940e980ab831e2a0a013c0011b66009c0628e9e804f009c0b280ab2a6a10243c8881101b2532c029929f0171036602980031db210dca6581970e163abcaf68e92804f000c0b581650152036421b80c302ca014c6988027122503660618d3c8157012c75f80d9299602e406280530006042c7518293015605ae0618d3a82173a7c0298293021505960258ebe821f140447a402789e6009a085c053234628543ee40d9800236ca055c2572a6a1e5c3f182ec80a702ac062805301b23e5405380ab02ca043c06c80c500a63214aeb8641021605aa0a3c4730bca179c30496268217140c2388147021505ae0b28053015603143208f97021e575c06c80a711d23e3c0df949880a7036405580c300a6366c0b2864100a605aa056c0bd0c82030c0628373054e17a418a926d2482141400d80f7015a369c72193d905b2196c1ae834b0292137c9ca416b8156030c08781651b3a0dcc0548d9080a702ac06180c5021e014c0fc805904ae05ac81782bd137e1e5c3f1827505d6074c0ec8197148505ae087816501560dcc15385e9268e2bf406c8f291da213147f940d98156043c0b2827f01b1043e087804b1b12030c055410f8006043a090c0c51d35043e08781650156014c025816b04ae0af44df91cf026a1e5c3f1864105d61024090416b82ca012c0f5416580963f9405580c31b3205940b580ab016242340018053030a3fdc4df8135153a3b220c2c0031ff60164029816b02ca095c05580b12a6a1e4c3be820b0f2e1f8c0d480a7211a06fc15e82eb032e0ffc4fb416b830a05ac0554185830a05960b28f92830b02ac21b80031ff6014ca7782811f6d059606280ab800202ac70a40f786c20d3c0a495d88157191405540cb8096000470240af9bde115c6fd40a9ae560af405440ab8006012c00080ab1c1204dcaeb8db71b96278c06780af1bfe0bf458d40af8006029c2db8af68157012c00080ab1bc204dcaeb8dab1b7a26dc2408221036d02ae02580011c0a0af42408001026e575c1b98969015e1e443d98641015602a46e692e71b71014e05c805301ee032a0a3c93118a1050684f8611213e51e44c2412199663b12087c04b1fcd032e029804b29963f92058c6ad12dd014e00080531c2902a63ca88570f2e222424087190ae206a4b3591b080a7012c00080531c0901d6337865b0b425a02029c00100a61492030c45709d9012e03a80c50162012c087812100c240043ca87c3057a059403a8ff50ae61024a7993c11e3e0a3c3f480c31d8e36440bf941c809702c4087812100c240043c9881f0efa1e44408843d009601d405380cb028211c40548147006a115c084939718ae33fc4e0842d0b1a1324098824f055e089424a93008153030c02783530151051e09082bd1f760494780857329e5050606580b100ea012c2b5810f0242018480087950f861e4c40f8065057a000c18b850f036247cc2ea910909924e5c05e949d037a1c5c7dd8eab0ace15cc4a840cb816201d402580c3021e048415e8d9d0ae61024a7989bd1a9502c6320804a80c3012c32080b10096048408782bd00c23f642b9840929e617a44e340618096000c03080748163012c0b2800300ea029c0588fcc80c3029c058404b8282051c0c2807500c2012c8958f2680970164090848100ea0674b5d929d1d9e032c8f0804b032223147db40618242061402c8481000601d428b8fd519e6018479396bb153a3b3a0c2c07502d7030c6cc4167809606140b380a4828f05040b28ff08283043c0b281210282051c0b581a71e3d05ae090929f00ea05ac2c480b882d7029c2388121028201d405e816b1266236427984572e6a3c020b5c12101f216e48ec81411e19051e090814100ea) (q (ReplayFast.packedGroup 6 0x35430b84fb01e61c74165849f2a5646e42c687a70f3e1e8c3f19015109247d429781d10bf6043c176854b112103ceb1e816681b344ac00780d50bea062c0ce80d904021c7206cca9d02ed003e89580c301aa069c28f8495153a067427d8175012e061430b8177001e033c01880d90f3e4dbc4ab80f2834f035406280c30b124494155963d02de091cb4c800fa41221144249015001e1e8c95281a7006206da123c04f01865b3402580c301ee0cec46b4243818a007206ac015032e16d406a8015086e03d206ac429083207e406280c30bae185c00a80f9003a0b1406a9567092a115c43b934b021e064c2f195eb0095035606a80f48473017c35040138d2a2732007c013001e57520ffcafd0a1217a40ff915c846f44f4624422d852a5a22111d6b922ba2bf2110c6991e75087e01f84fb26fa22549d78787039e2bc210dc02b09160fa210bc56f25ce06844934001800210ea100c001280107ee0008bfc83eb000471d41eb8002349a0f4c0011cbd075e0008e588397000472741c98002347a0e2c00117e1070e0008e2c837b000471441b7800238720d8c0011c4106be0008e5a835b000471c41a9800238c20d3c0011a3506760008e2e8327000471a419180022fe20c6c0011c49062e0008e3c830b000468e41778002387a0b5c0011c6d05a60008e2282cf00047134165800238aa0b0c0011ccd05760008e6082b30004729413f80023942096c0011a41048e0008e4482430004723410f8002395a083c0011cd903e60008d2481eb000472640f3800238fa06fc0011ce103660008e40819700045fb40a980022fba053c00117e5027e32780b5173d027623c92bc812b1c6423e85712cdd0246ad896d5035e19b2039c497093a1dda018c03101e501960008e6e80c30a5404f405980023692029c0011cd5012e0008e64804f02fc00ec0011c9100560008e5c800700046c480bf1cb900060008015004e014c001804b003a018402c8fe7205e3f842eb80f900e623d43c985b90e2e13cc40f91d90ac605a47e24061809600040308d88803b0184000804b1b120004001804b1fce0054029929f0096000400e8fa723c23afc10b80f480c3030c00ec0cb0003000428180530006005416d85f50c92269c05e91092d362034aa34001804e0004706801d0a06014c03085d7002a019403987170ac6134494f84370122065ca658c55027d019600e85032212030c21b8091176e0192048c053002a01842eb8481299602e4149819702b901960cb863680c3000c04e801d0006029c97f8161017a0634029802700063f5c11b8ed0803b009c001801d00c2030c6ca4061803a005401380530902175c21b81972996030c6ac8d730526057200ec01505b6009c0298003014e065ca65801d19de33b47b284370526095c7d993d9205619bc32d8fd101620a8c0fb8905155606fc546401da996065c00a802700a6175c8e780f9253e1e442dc8c6518c621e440884371e864f6401a891b0bf900560488015004e3e3a00ac01d018a00540328095003a030c28192ff1ad6018474f4095802a007421b8f7680cb0194048c0c5003901ae0bb831080cb321400e80150006029c0c68f80803b00046f280270002383400a80530bea0004281880b018e019400e8d13006a115c27696431b661de440793cb2076093c05c80510531007600a880b003901960008003002a178c6fd40158006012c7f3804b00023814061912b00963c5c025801500ca01ac0628d6680d71ea43c887930efa1ecc0438059055601340ce804b012a0314052963d1d3605bc0678031024647b40f2846680cb012c0628f36802b012c00a81071acd00563d487910f261df454e804b002a019410b812080cb012c0628f72802b00cc02c80950832019409a801500fd01960258120802b021c01980cf02e200540fd8922804f019454e802680cb019403580530122009c001800101960b2470b810f1b8d0246054802680d7009c0358091015300048f08dee812301ac00180011c2e014c20c806500b2175c832806b00960004702806b004e00041648dc680d7009c8f080c51eee009c03581a900ca545c3cc92fd09e60314001818b1f2901ae01380c523c2019402c847f0a8a014c001804b012a029c7c68f730bae1064a9a879120ca1fd477884f302cd01960328091004e11fc0298003012a4784062806b03264d1c25c80c3051e35bc6b185d708324d4a035c065018a02440258f8880cb012c0008e05004e4784048847f00a6000c0008095059201946868d171a16341c20c85d70a021fd442991630c8e3462032c02709720b2400091e1017a039423f854500a6000c04a80a7028650c40d481bf01be53740638541099237746f385010832175c17c87f520ca1e643dd88530012019492f806b02b2377c15986bb07221d3ca4d91768123009c8f0802700a6000c00080a901960b240488d0d1a2e341c20c88f68123000404880cb004e050ca6e81a90a8a014c15e918d0f2e22249d385b9292a04b494340a98152030c6ba40a9815203640b0c00302c103660298419004e11fc04a85d701b2064c9a384b9051e4d4a06cc0530096244c28080c31a8d02a6013854500a6000c02580a70592059c06184f31b1a244c6b8409d886e3ee2013c0d9004e53140b54027813a030c054809d01b210dc0298003035205940138d431a9e) (ReplayFast.packedGroup 6 0xa9c15a8d0902ea253468342a183d612540a082bd00d20a9c6b48d0b1ada35bc1508003058635d40c082be85870af40a08d6909ea0a9c68591e12de634ba15fc4f508fa175c0498419007622dcaea846d0f1a203c05085fb08610a860a082bd1ad207ac6b7847d00d235b42eb82a71a16125425a8d7505321064150897f1a965be4b368c1b1aa634bc40795ef08610a8615e8c85176611d457e4245a5ce34da0f5c63d0489072615e8069051e07240f58d6d22320a446ae41c9851e0af414a82972bea0722122c0f9017a0ae4ad882d5048a12e425b84ab0a460db4283919b025244fc147839109e6352c9f48d36848b0ae424a8141048a0a82130c141057a01a46b68d9311da3682122c02123020b542f7814106da217431c8245283213641558289051e0982155c3f502c60702150c2d50bde0e7418841e185aa02f425684bb264a01dc8c785a303c101de16a807682830a9c0a08d1284cf4124b6f4141857a034c25e8140846306e4a874141857a35ac0a080d3094e3624441863d1b39089e15e8d6a82830af46b58d9b01a603e40a088810f1a4e8c48f8d4b290234da0a0c0d30bae17fc2c68bd301f20af40a08003110636741338d4b0a1e06d41f68729046235d4af4839b2af607bc14e816d059a00641134231887200641184267a9aa1e0c07c80d30126151427d936f131e35fa0a0cbd317a20af403480750c910476a3796df28324dcc315900b0aba0c42070c73b1445034e0348d9880eb0cec28189a722be0f34b1384d10ead01a606980f92422034c8308d6b0c760aac034864100ea0d3c5ee8bd9179a293c20485710e322dc203ac0d30ca6252415093910bd20c4403a80e1023a000a070c069054e344468c85710c76345c38c847d01a6194c1c8891928f6341a03ac0d305424e4407c81131aea194c83082d12aae17a41888069057e3fd403a82670b1a16842d3848f2afe466c6a580030e3a34d40288333252e038203ac0d30ca6252415093910ae6000c03a871302810afe06982a1022635d42f482c30c2a099c2b782be8587034c1509391022635d432983910bd20c442d085a7233655fc0018d4b2b124e7c85e833e84cf034c15085e90c2a099c15fc71300050aae06980692432194a151c5e7062109ae2b887191705034e06980b880d3034c05c82a700d22e8c5d085e90226447c1b9864128f60c446ba8391000634646a587ef055615ccaca866b1a0901a632083730006060403481131ae901a6156937d0f0640540348bdb17ba17a488f947b06220e446a584f30fde43e4aca8d3c80d30af46b5937d0f121f0c00185730bd2314413385a10b4e582405e813100d1099e188861509e609aa069c641054e344c07c80d3018235aa069c2670bd20c5c6a580d3000606044978783202a1e2c3f182a5052236742f4840905460c42133c0d3057e000c30b88e9018235ac14882a51b2215bc1338b14857f18ec6cd40d38c76366c32082bd1ad603e406982a50bd20a4401c8afd062225fc6a580a10f161e0c3f19015054610246ce42a385d20acc15140d3857a18ec2f482a71a3207e419e8d110e3215c406942bd818203e215cc2a71a250aae153805902fe0aac68242b58302000a158c34120710abe2f48c5085570a9c0b781750f42341a154d5af1a950a6e31d829a854f02ec07c42a389e611cc143828900420e44add80b6853702f42f487072dfe581421a843308710a6601d802f1ae90a1623c803508ae480213fc4190f0e204c3c1802f012611e4b1791d484ef093ca60426f8d161c52113c65f044d09b62c68434823b0e5c08e426b8dce23aa051c0a30e961d14579426992fe341c0b88d0484cf1c646ce4265a416167c82489b90b9a199c80583570d6a0702130cd9111fe362212ec6ff0a7506de04981b6849712ac8ae4247a9aa4104a994243a5ce353211cd191273d079e049818126fa1e3445b41cf826a459a096c2950bae024c017812c836f30c403041a788ae48b20cbc7ff25ad04b6183909081e702ec007c63b001d03be0bf849f2ad621243be87a301b1003e08380c5001d03b62b98064815b285c5b081cf1535003e895800e807b115c11c400f801e00f2051cad10e7a2b3a01ec617002a065c056400f862a13cc00e861701de00f415380c304ea1904659800f0146163436680f327920f0c07640f3801e00f465986410186185c0778275003a0c5427980a30b1a1b341d580ed809a0192051c0a30ae61fb40b340a383861c740fa404d881215ccafd8ac6807b030c07c400f801e478407a400f801e185c07a81910672147a007c2a70c2e01340764001818603e42fa800f03f2090c051803d0001028e2c6904b040100f612b803305264c6495f40018486003c14980d504ae00cc00082db018607e413a85d70bea00f428f904b092a163495f887710f621f4440882b0efa1f3481f87e521d2001410682ed0016079c202840100fe076409985310a5653fc23087e72c421fca01ec2010b62028a000c24305b6030c00781f904ea0a4c06a85d70bea05fc00082010b624744096825701450006007803d01aa05fc12182930186147c82584950b1a4afc43b887b10fa40543be87a3207e03641f9800081b300f412b8135261e00c2007c243001e44ac07980d883171bb40c2c57308124652079c0c301f203d40c98035224a05bcb1e82ab009a))))) (q (q (q (ReplayFast.packedGroup 6 0x140c1b680d280eb140c1b682430036031c05e8503221201d408a424380f2034c4a18167045b5a1c0874227ab4a480a0e4cb85064e1a1c30141b380965bdc0b341518402024c0c080f5021e007405c810700a6106401d8291108e11e42eb90f10a3a4af209ec10f0b5e03d2069c09101a6202c00a40d381a6024400a837300a5034e04881070036000402c80d3002a03d42d785e3021d034e0838001019102460d9813d02ae041c069801b01220164017813d267e06043c5878910fe40fcb2392f1003a12542c6815101ea4fec05c41b3820e034c0488059139e04f40ab418990364dbc20b942882af01940a2c6470039050627b841d005e024c03f876b03b21214a22413d81220b6c0644129826652ea081d0910f161f3c14a90e9247a1ddc07cc82108b1034e029809115ed027630e90468123041c007800100a501de97381ac8037006c07c40698f061e2480a87c315ad006e1538d130036040c6c4401b8302034c04e963900ee35d420c829901260504050878300d23564aea801b2dee34b2034c06901a601dc14c809d2c7202843c388130f1621fc6ba81030b2e4b04b7c955323d2006c69e863d2c3901a6069807705320274b1c80a10f0e204c3c18d750832024c0a082bd1ad2354caea95531a5e006e0698141057a006c6b48d95110618f46cb401b813a01dc6ba80d3057a006c6b78d530392165c2b791c30dda18f47cb401b89ea01dc14c8d7501a6055c14a80a10f06405403485ef05aa15bc0948d4b0736061c06d924d229a4aac00d91ab03660242094c2d50bde068419f908b22260e44098924d0512006ca23406981a601dc14c829501421e246ba87c30f0640543c587cf013a357c2cb80e500d20a646ba856f048e04a46a581870b6229f2094c1a125460cfc84581df00220f5c1dc409d80ee35d4069810302ae0504acc81ef053a000c0948c8b1326565484a96df0b1a352c6cd84190126050415e813d1ad235f414a809c827b175c23e971682530514081800300ee35d420c829901a6024c0a082bd025204f424f8d2f1a6a0a54aea921c827b050415f4129ab32366a03bc0d3020601dc0018129044e05146cd8157027a06240eac0b900aa464a0c4c5d70126050449787831afe549c6c8414582060ad209ec267086904a60ab84350206000c0c08129062217542c680d302ae0af48c9802d00aa026c3c5887f0aea17fa094c10302ae050403484732906240c82c851507361d94146407780d20504081959900ed040e08181891aea055c1538129028a150c9a4853d0dce1c4457e84f327d607540f5822d1a9609a409e422d82ae4d2457e82bd00d20a9c6cf8d6f1a76353c1168d1683d745f41da924c83ab0a9c4598141057a01a46888d931ad234d46a4817d052a4fa487583910bae49346ca4145828236440c78d4b02de06246ba82a702060af40d0813d028a07546858d0525ce40543de95850c7a34620eac24326f9051615e8069054e367c68b8d6f045a34ea09ec41900d20a9c09e8d152726341209ec501034201a409e85d7112a34e209ec4192bd6523a094c103031235d420c815702820af403482a717462f5cad88bd9179a2ecc5d580930bae11f414a935313aa063c5d6410382ae0a9c0818ba3174206541ec912111ba4f649a485050e2207dc8229405028a04f48c18245076a04a2081c1eb032a055c2a186e70592352c0b981891aea4fcc0ea8141057a35a403081031b2a56646ac41eb831235d40ca815727e60b246a58543017a1c4429e934902e6050415e81a103d62ecc7cb93eb0ae2411451a9405028a04f4155824483d723b46ce41d580d20a9c1308d14831301a40c481d523c207aa122c50527d6460c8bb41eb83d644dc0c48d2b028234d415e8d2f2746090e3c19015048907ae0c482a7058906260c482bd054e07ac1218d0b052646846844243857a0a5414b91a11aa507ae15e8069054e34546b68291234235720c4c14100d20a9c0c48d151b2644dcb448d4c831344dc15c932b0f161e0c43f90150312090c0ab81eb1a9d090e06790152c02055c0a08d9503d709b495f418982fa0db42798d4b21f22284919415785b20b2c15c82c705320a840ab818928aa1e0c12181eb097234ec2eb82cf05510b6616582b9058e0a64150815728aa1e0c80a82d90a350b2e15c82c705320a840ab818928aa1e0c121809303d605045e48bcd1b2a4dbc25b84ab09e60b2a16cc0e5059f062457e84b7095602f407b915c82af0ae41638d7500d20a64121849502ae120c216415780d2062425c8d39095612dc5eb8bd505720a844078819202a1e34167829122ba35741888afd223e13cc6a6817d02ad0b3e99582b88597457418842439afe090c0a08d908487090c0f58d9a858f12d40c442438572062403484b9096e12ac05e80f7058e34e4872915d0f062bf480a8242858f0a9c15e818901925b7c2dc82b9096a35d420c829908fa0a840498517092a175c14a89412dae4f3c87885950f161e0c22e888911fa208c31188510e321bca162d1e11a09062615381891a250b0e23e96df121216e415989d08313000c15084950282062414a88ff1b2106260c48d75000612540a080691b2613d42b793af03a906260f58d9b00d2366400184950282062415c82bf857e36420c4c2c300060a9c0c4817f1a0906260c480028587000c1508495058a) (ReplayFast.packedGroup 6 0xa5453c4001801e00fc0008037020d000601f8053004e019400091e101ea032c053801501ca185c04880790302011400e840926fa1e2c3c487e30f86582437d8117008e0a4447280b8808f0ba4176823305760dd483b4045802a185c03b403f8002478407a803b004e019400a86ed007e024408385d70302220c875801d052e292c05c403f802a009c03286ed0bea00048f080f5007e007414a932f0b1a5654100403f807e006c00a802700ca1bb400091e101ea00ec04c813d04fa012c0c08573256900fe00a802700ca220c063801c804f009c3208052806f18ec02940278c8e009c02c8015018618f404840278002478407a801500764cfc3c5887f003a0a5400085f523c2009c1008036804f005401d933f0f1621fc00e8295004e00de95f863d020d009eaf78000802b00540138053026e0002013c015004e041c31f80370356003a013c015001e000416484b923c2185c2eb93f3189a23744e586e7006e006c14c90f1052a009c09e8001097206549a4949b143d00de00088dd0e2212e462693f3008a050c3b68426804f06fc0d48121160e3e5a007c001153a0162000c027002a059c000800f01a618fc00e817f001e006c09a80370002034c31d863d264a13cc029818b00c900de0b3800f0002034c31f801d001e006c0bf81350002034c31d863d06da13cc01b91b90b86043a01bc15900920612007c167017a00dc322863b007e0004007951b106a064498692dc801f003c02c926b01e900fe007805902ce4e0c3c4903f0f0e1e8c3c190150b1a20d401380f50322236c4bd8192806f059c01f804700a6000406180592a3620d42c6849500c618f40a293830f0e1e8c3c190150f1621fc01b8295009e224c23585d528860c5c5bc81ac808f000401f86470c7a03d406192f500b20544029863d020e018c39c804702ae043c9be81b70f05011e023849f0e72009c14e81ef02ae0a549358b0b0b1a086c04590f4807f01d40b3803f0135012602481ca8137026c2c6820100ca02940e580c300b2220ca4b8122814b15cc031849f0a62213c3c680c32706016204dc0ed00c620dc07a4075813602940e180c3018e01d402c40a58136546c41a8699092a02f400080630186031c25680590c9200dc9c182730f1240fc3c387a30f06405497883f303e9026e00081bd01be15cc0fd951b106a1a6424a80bd0186031c25680590c920cac9d784fb02d5018e0c1811480931bb40ac400180c6012400080c500b206cc07a4001813601640318001009203d40258167093e13d49d7856d0c7a019204dc0630002012400780c30c7a006c07a801d02ce014c032849f0b9100060138015000201de06380908003012c0248077013605a40b281bd08fa00042eb81e700b1026e048807909ea026c0e280a9027e048c0e5856f02fe000402c8093052a091c99588ff0dde1bac3c184992baa4dbc20f845b1341026e04896f7022901de00780590096012403b81b302d101de07a800f2dee0162027c295257d01260258027002a01240278091042606bc03b8059001e00040eb4077831a0244a8d84952a81018e01380148093009c00a8049009f018c24a804f00ee016406281b1022a006c8bc912b035101de12a80c72a8206c2027c63d092a013c03b9541038501de27a856d11064ebc0de88ff02260a440bb404f8c7a125402c800f2096163408a801b009e06f40e189c9053e05da027c04f22f244ac0fa404f8b1a013c00780530a520a3c052816f0b090126031804900b2009c03b80c3012101de007815d01aa07a2024c495004e012400a841b09ea15bc03b93af02c901de62488450ade13d404995d5275e06f2024c0490872125401385a9002a01dcaa0817680ef125401c82368093009c024807680c7009ca8d806300ef024400a4075910606c2031d51b0a3e2bfa01fc0650dda014a013c027007e10dc31f868e807f01dc00d8027086e0164017810700ea059c031817d0096014c01f85d7298a089c0c94077a35a009e0138166807f05f4083804b007e0192013c075004e0b6c32380c50c7e0164083817d02ae012c01fc571012a1c640c988e90155009e03b80f500ea145c013801b007e032405881270136041a093c63d003a012c0c9852d00c900fe00d8075007e08b402c8135017a043c0c8804b18ae110c3bd84b3032500fe00d8107007e08b402c403f8a2e026a013c07701ea01d4013803f022b030c02c409b81aa014a01fc04b00a600740be803f052a4df43c5887f0f06024c20c8517020e043c05380cb00c24dbc95f88fd0c9213f42ca858f0e7254c201fc03f018601640be809b0f06405405e819100964b9c2e08192804f009c01f80c300b205f404d8783202a045453b972d024e4b9c0c9412780ea012a08ac075009600fc061805902fa026c3c5887f0f064054083932909a61ab49738115024e05ac96088a90339045605e81fe80ef02f407a8075001e01640be863b0c8a0454013937d048619043c186ad202a20a40a3972d048a01dc0b04245817a1ab40a3972d26521324025847d25ce07d42b88719089213cc2a9424380ea012c007805902fa190403a863b020e003c02c937d0f121f0c3c5882d00ca15c4204871903c61d4409886b109de13c424384df06b2130439a8b70822b003c57b40758a060db4281910901a601d405e84b080eb03d403a80590186)) (q (ReplayFast.packedGroup 6 0x1fa02cc1af03aa478434480a7003600bc04c80230b1a4efc02c8e911eb63d8c638933f09ea15bc3c38789240a073c3be87a30f8604a403f901f001201741b34059804606ac2c080bd0d5a06a426982b1014e01542d588d72326252427084e322e6064c02c89e5140227ec4fe89ff13f206641ef87470cee052c9e84059aaba06fc126805883ab4784053801b21221e1c3d1877d052a07fc011858d005e09540be813511f201fc0048031092a075212ac0a70036008c2c6800f04933b4c31e8ed083ff4244821945a806704d4019945a80c7018c0ff40018586000208ec11d00010916ac08000846308c400041eb83d60002121c2650001068e03181a2813f027c000423386620002116c0630d65089e031909a8437018c52b4213ad2e00020edc1db000108164be80008403242400041fba49a00020fac8df000107a616b800083cf566400040ff80c603fa014c06300510786031976483bb0fb400041d7a32e00020e8c66d0001072e8c08000838b018c26041c3aaae00020dfc06329d906f629380008377018c81441b980c610320dbc0632e4506d603197208367018c7cb41b1ad2600020d7d3b5000106b68aa800083575b7c00041a9a83200020cecc7b0001064e80580008323441c000418da97e00020c5d46f000106168a680008307018c643417f80c6320a05bc0b7000101be037800080db01b4000417780c63a820b5c0631f2505a60318f8e82cf018c7ca416580c63bd20b1c06318f905860318e9a82bf018c74f415d80c63a720adc063181905660318c0a82af018c751415180c639d20a2c0631ded050e0318eda827f0b34000413d85aa0002093c0630829048e0318f768243018c7c4411985a2000208bc0631d3104560318f808227018c13c410f80c609c2083c06304e9040e0318f3c81eb018c74340ed836a0002070c1bb0001037e0dc8000816702cc00040b5816a000206ac0631b5501c60388000806700cc3ef87e10f9654a2069c78b2b1a1e1a068c06326b6439474340cb80c61922064d4a9000100de01b80c9145a1d2c50e40c98e7a1d1450d40c7944a038451040c580c63222061c0632bf63e4a05dcaf315da187c56040a980c63792047c06306960d5c20a402d9fda013c70d40238002018c41a801b017a4784825918f087210d480e8017097612b425a802d0c2e18f405489cd01764bcc13983f701ee09d40cc81ed229e483418885770b1641d431785c5016e4ac40cd855d06ca02fc147828d0046023c1d38a41148e290c51e8a491476291451f86a70e7a0c3c34386c507ce4daca7893db11760ca442c80d11c3251f479540bfa2fa000205dc001086a12d401681e1015318ec016c0010872005c21a91e1017a20d4016864101ee494418880a92bb623a2054c02d054a00b405e8435106a478407b9251015240743c786148153000405e8435005a20d48f080f724a20c4432084b50976125421c8017203a412c00d80a903320c5c0af957f016e056c83a93ab01560664060861323fd02a605e8435005a20d48f080f70c8212d425d8439002e006480e918f209602ec05f80a915122aec9d590a3069617440ad920d12920d041e840bb886a00b48f084b50872006482580bb017f07b4058864e8177018c000802d231e20d400d86411f2e57ec8f080f704ea02a405d80b50e0d02ee52181d1145d02ae70c8ff5009e3fa2016c063086a12d48f0904b0156066441a80f7017a4b7405d84ad097610e400b918f003609d4324802d0ece13842738abb27561d6c3b080a9017e25241e840bf8ce614541e985450ba20f54117808f017e2922047d5fb011d02fe1ee86a3148227945238a3d02320dc49b2830f222900b6000918f106a10d425a91e1209602ac07b80bd25ba02ec25684bb092a10e40168017203a02fc979833b0ce60f4c83a85d1016e58ac2ae84ee817f0004031819922ba006c28a971d12921b748bb828b016a4dc414796df017e030c78f8f8f1f9a38347f08ff3025a1bc2061c06304ea006cbab95fb2e463a7c10b8ef4817f3f9470a88ff1fe102ae0008063086a20d48f080f7017a4b7425d84ad22ba10e400b901d231e02ac18b8513017e092416880c30e6e138c27082750c92174444f84110c15030e000941920e9030641280c10e8e1d043a68b76818303043a2874b173103065b9873d16e902fe00093a1016d02ee21a84b523c2412c0f6816f106a03dc25684bb0872005c00c901d017a02ac00080b1016e45dc4a4816315f219ca058c001016a50aa055c4bb0fae4b72054ca6714d610d425a8495231e412c8f0883500c6006c05c8275147e57ec03e9723040a0cd453d8e9e814f02fc00040a596422c8c3a38b148137000414a937d0f121f0c3c587e310fe1e0c20c809308fa4afc03088fd0f92163c2ca81db09fa10fa006c00108fa13d40c08093052a175c03094d50dde1bac05f87830f1a006caea936f116e003c20f800d083a040c431406b8a0601aa048c47d0e3215c4ae3408b82e6089a03bcff10ade3f9203ad5b1000101961fb920c80c703040004059800201c497988a7069a4a9a029c4f511f5013e017823680974d5c0ee4049830237ba023c5130545011670c8fe92a9a3eea01fca512bd23f9201bca2514461cfc50c40278176000200ec503221202f419e85f30be2589c381870b126100568cd968c801f) (q (ReplayFast.packedGroup 6 0x266013804701524d043c18829035e06a43208169099241540d9408b9916138cab6407b80b257a40f0810280cb526c4f0405d80b2057c09081692dee02a2023c08b00f6011c0328115024201649a087870efa315cb078457030249f4aaa84950262093c2c693410f0e204c02c84572b660172032c08b00ca01e402c84290131011e02c808b00ca01e421480470133045c0b08457034502369a08789207e1e0c04987ab2a4d011e320808b0242011c127805900f64d043c3877d2c1e0452023c05900f6022c023811508ae40943bd878526820482023c11500f6022c03c808d030203fc02380bd02c606dc2a884af191502360d9807b01160194090805908ae555424b937d0f0e1df462b83750f1240fc3e1927d0d0a16343c1805f041e17d404980350832128c09985730aa2060c0fe80b90ed609442c988590caa1e6c06b8403033e077a045c11500ca016401a845700be02343bd881d0102020c098813300f6093c04c82c9049e026425c959b0a06093c04c805908ae4fbc051858d01164f3caaa828f040605bc0b992370285028e282847300b202f493e816f021a150c4b387028117016402f84570a2e00d4342816908ee51642238235284220cc434857902ca42cc0bf808b0bbe209a050d0150d0a028a04cc05f00b2115c28b802701aa056404c81510436506caaa927d0f0612542c68685202a0284281815d014711dcad7833f088e15ec36888268143009c06a80590a7a14ec1e583c90e2608940bb886701e902660ad8059017a142457e809910321e349be816f0a7e14f434a824a81332bf42ea850900b2024c0ac84570a2e1064a308c4b28a21a143c18099212e148c61a815681331a1402f847728b2111c3e4857909fe209a046c05908ae009c0328785011a0354a0d81a502a10236408878500b2115c01a82c900f6506c9be93f728c2312c0b7828f092a163481e9389028a219c0a1407b804e02a2032c115004e02a4b43805880bb016405c903b02d5016600a812280ab175c0454039832a4f649a7818b019500ce0c380b080172a746fd800b0037029c00d400b84ae00e414880e500664fdc9df878b0f0e16643f187cf0efa5524094820b0016017417682090802101419487e719761fca019c0330592095c01c8291002a3bec0b980a10f061e1c80a877d04160024b00890d1f3500ce00a8f9d04ae0a447e29341007206043c487c32c1254dc069859705021904b2d402381461f6a00ac027004600540544023804602f4019805900aa1ab40d581af032e179c1214055804e00546fd80a70036005402a802723c236cc09a80590c82386405e81bf14ca57ec02f807f0efe1f0c70296e72c110166053801b002a015401391e1006601646d981352bf6008c2c680b91bf6385c70a805f0526082c96a877a80b301540119059006602f405381ab035216042e682192c560b0406540338c7a478401380a700360154afd80150046163431d8e15017236cc70c829300650156013801517ce2f943724015a3c200548d080992dce008c00a85a90b4601540fc80a7003602f48c984ad00f604d402c80f711ae0194286814f0196458411888cd03ba02cc07184e109c606641bc89e710ea27ba03dc023002a16a40af8ebf1d9e220c12a405980aa464c24a80bd004616a42d185ab014e006c2c6813500b23f940908cd31fc20a5400788d72d123f9c78b85ed2afe0c4202cc0a700360264011858d009e05a47f8890b001e02ac31e8ff2802b0164053801b005e008cafd80bd00f6167c2d280c502be00543c387a3011a1254110952b036e05940278953132e05a2046c0a7003600bc02c95fb00f6008c2cf85a5002a1e0c0af80c5017a030c0db91930032033c0b48cb70119033e06280bd014e006c0498023042e059402386b5032e1754a938114818701ec05e81be80f7029c00d80592bf6030c0688789207e1e1c3d1878b0f9e1e0c017802302be01ec24a91dd2a56160c0b28afd062e06dc027802880f70164053801b2bf6008c05c80c3202a03e403d9331022a06ac2c092b9019e06d4aa3954500524b9c0b240cf82fa0164053801b2bf6024c0d780292e6257540d9863d02cd01ee8c9801700320164053801b2bf6008c2c680b9026a030c14b817d005e024c03d91af0022033c108816501d244dc0db804f02d2143c18b821301da0a0a07cc0a70036016406180b9052e05f4011858d08d2224a02cc0a7003600bc011858d00b2478407c815f02d605f409a90e50f0e1df43d1807f001200c424a919300aa02e414b80d281f30164053801b005e008c2cf85a501f2005699f80bd018a005409040f981f2478402c80bd024206fe01185a50b3e029c07b919b0442097207cc0a723c2016400d84290c8206cc2b981810f121f0c3c3877d005e060c0bf815f026a407c0e7808500fe0f6c203805f00b603e202cd1e100b20b4c01180a7003601640df858d052223e4767800f03fe09220dfc58d0b52167c2d280b911f2308461280148297066c0c94059829606a4356802300b216a4053801b005e163405c829111f2403c00880bd23c206bc2698ec712a6512473f414ba3c2008c02c85a9014e006c04c858d2dce02e447c892f184a3afc61087890f86190476985e905361bec35a8ec7034239fa02cc0a7003600bc0ea91e11fca3b3c99f81350f0e01643be8fd500be) (ReplayFast.packedGroup 6 0x1ce404881ab008e0464065812720c2048a064c01d025202f4064836d2146197432c865b0a2a07d42e74129812a23a2093c11906920d5c39c8227014202da08dc4dd0351042e00e85730241034e0f4812b016d02ee7e384571f51028600d8047002a1ce4588888f0ba223c434694152bf6034c0508adb15d202ec56a842b1f71034e5708ae715b22b7c5698abf085604ea050c01d0e722c4434688f10e7a046c56e974f15d502461a4835709221732043c07d09ca00da03ac68d214500e603a8b6500722d9a03ac07517021d145c540758e7e042a035c1c7029e1cc2031c387024d016e452886080530d3c1ad8126803b00a400e873900d6032a02ac875169d00e639e8b608053009c00d801d0e7217bc19e80950072148c04880c9018203dc011836d09e6079c46e95fb005208b40af92bb02c900e61b6850500ea02f40f581f70e05007601380150072016400e806300aa016c7558def1f5e0a54b4494c51e01016e00a80391f750156031801d00b6009c01c82c9002a006c6f78faf1e0200bc0f380551f71018e00a803900d63eda00ec50322120cf405e801500723eec4d384bf0039016e00a803900d63edc0508015003601ac01c8027010e2434330806300b257ec848878b0f0e21fc3be87a300b6006c09a817d00fe002439984950061028601c8015004e37ba043c06b003600e400a802700c60164afd805b010e02846fa8dd1126a37b4a6287b51b7d02860358039002a009c031805b010e3eec00d805921221e0c80a8015298a04a2043c027002a00e40358df11f7e3ec4a6296891e05018e02c967b1be20a447a3405b802a00e47dd934f1d5500e602d934f0072016c164813702e63caa02dc027007205bc05e801b020e016c9ec866f0cb6018c069881480c700e40b981710141016e00d810700b600e40b7863d00c6021c0be81731cfd021e04380a080c702f4177866f00c5016e03580270072016c9a794c52c6e36d40b88dc880b701ac70d817d02e63b5c1648f2e807301ac09f86ad017a00e4035813f0352134c01381af0d5a016c0a1863d1c2a01ac9be8783202a3b3c7f892e700c63c9a0a1c06b00b63ff209fc05b027e051c00d806b02865a1c767414780d605160138e14827f016c9a7813e828701ac7ea413f80d63ff202dc143026e006c02d94b7059204fc9be87870efa05140a184b92cb63f648198c57017204c4ac9414580b601ac05e86ad0071050e9a7805a827f006c01a8047036606bc31e81690152059402a816680b7106400d805b008e06cc01381ab035e18f42dc816902be02a40b3847d026a024c9be85d70f161e0c3c488890f921f0c2a3405b80b6531402d8afd0036009c09f965b022504fe03581ab0c56032a02dc05b0142021c09bc0271c31021e00d8135006a10640138dc7026e37ec62b877b010e1ecca9592e7092a5b247064137835e18f470693931c2d02860138db280b7016c73f8ed300364df43c388130f06206c01a8517183e04dc75a805f08ae475493e80a1092a5b247634137835e18f476380551da1016e00d937d0f0e1e8c09a9687291a016c78681af1e3e3cac28b863d189e3ca4062c5d70135016e00d968726fa1e1c3d18295006a5a24a95849500b63f64b648fcc80b7006c01a937d0f0e1e8ca9580c5052a5a24a4681350f121f0c3be878b0fc621fc0d78ff503b618f4200840519ca3fcc2eb800f2582072421587e700b60202097c0151f6d04a678092e71f5d025642e9079030902460e280a32e9a00840e5406b803601ac35686a90cca0dcc08384b9285d01ae09485050a0e02f40a3812f027e190404a863b01e601ac1b981290a12006c29b816f26fa1e2c3f18783105202f42838505026e0a9406b95730b1a02e404895fb297a4efc0ec8ab4826f0a3cab9947901720a44048c1b302ca059c0488168812b04a409f801b0c82005428485050a0e02f40a3813701e601ac02c816f06e618ec05e812f2bf60254148892f0f161e0c3f1901505da10247fa8eb125ce3c1a04ace891dba3d247a180951e9504fe0a1813f002a04dc7554143803603cc035813f0c760dcc094864111d20054284817d1f763ebc02c84090ba615c49c58f04827f03cc035801b0252142409f817d0c760dcc320937d0f0640543c587e311d213cc0a1817d028a3fd478f840921f252f41c886de828b4b9c7948f2b0e3215c45414143836605940b3809502d104fe09f813702bd04fe00d80f300d604a428485050a0e02f40a3863b0e2623740978525040a150cafd858d03561254423803d2b6904a605e8147062101ae00d863b017a01ac3568e170c8238640d484c906e604dc0a38e0d1b662bf423e8571074101ae0928dfb0c8218ec22b805f1c32385c09b8db324f61de440d8c35099201ac474826b1c19049600a8dee824757ec0114117847a03a2089ced31c324cc47ec410fa45e02e2086c24f02625042083c361069e01e4aec4103868e0d4409340ff8076115c8129477021103e61a78389218a55a498d40ad826202b40ec81cd154503de120838b01d103d614e892080f301e40a440e980f2044a071c079021d035e03c8106811b06040464063817a018a06ac175043d034e0c7822281a3060412340cf824a0162062c1712291030e3aa8e8e816304fc95540ab827a45c2053c6ad1995028e05f83a703f5026604c863b02cd)))) (q (q (ReplayFast.packedGroup 6 0x9c00a8e17003a4fdc9a08faa805301d402a805b002e009c00f802900a6383403cc5710119014e01186e70522014c03c808d8e322b9a03cc01d1eae2a9447d4053803a15c42b98f568053007c01186e700520a4402985711ec900a600e8409051e016c0148027017a005400f80230dce38246f98dd91c2215cc0778db70636372c33181a103be421c8974053803a0a447b280531eb901d602a95fb00cd013600e8027033207b4536401f80aa008c30780230e1e1c0402d80170052007c1a5804d07020e1c03381af0ba201e4309807480f302f405a86d50acd01d600e95fb0ac210242b98abd15a22b245618acb1566187c1038f5c809b0a94011805b002e019cafd804d0c12526c14583ab14a5013602d8029003e0d2c2e880230e1e1c0405e860918a25712014c01d0e721ab40148047009a334a00fc01f0e720a94065401f803e0152036c01d00461ce44b0401f803e008c380870f017a0abc81a401f817a008c03680550e021c3c18a85e90a1619cc08d801e80db01542f480230e1e1c0405e8c510ce6007c05e81ab0b8e0632033c01d0131007e00e80230e021ce484e858b2c0a547a00bc0230e721b4c9728f51227e007435580230e724264831835906a20d240c88017003e1b4c03383c7079601b458680c30d5e044403c84f080db1c3c3068c510ce5019e39c802320c60d5c84c81910d560d641a883490042063202dc0d70035010e11c960e80730074b7a93f702de027c3ae40238e7200e4014808f00460e0c0e281030036048c07140398086016c046803900ea009c00d8063802a02ba021c01b011a011c20480430ae6096201cc05b003602340238409004e0054033803880b7018c00d80230e72028402d80c080c7024404680430046093c31d801b26821e1c3be804700c6066c03681cb00ae0a0487e4091803602340238023049e01b404880950143008c021801b26821e2c3f1808d008e093c03684090ae6028400d80f70e72536412786c116e252f41758b6b16d219d491c40a180461ce402d40958036008c39c80c100b6006c04680470046093c0368091802a054a021c043011b006c011873900e20234060806b03d204740e3406b91d20644035408d81ee06aa021c01b008e1024021803980ea006c05e80230e7200e45b08b650d561d1c5b1838b022e032c01b81bd02560c4a03ac01b00461ce431d803900b700dc0354043802a006c0238023049e009c021806d00b61ce431d80d7006e01ac060838b022e4182036c29503fd010e00e804280b7007405d4043884a37aa01bc357069203a2011c01b006e008c021805b00da2bbc3a68ae480db1d243a58ae280b7008c5668acf0e8e2b1a021c037004603043558739008606bc0a7804700b60c4403a831302aa31d41a4819109a201b404684f100f2024430380ca81231a7c19b95fa811b1a6434e94152bf501b605e92550195016e011803701821ce4021814f1eb2157c2ad80b709de13a400b802100da01bc02d806b069201e4082810125ca0f4202dc01d035e011c00a80bd0d561cb431d8363252e57ec1bf968f0451010e39c8128806f016c00d8037035e011a01bc0370036008c021873907e20234035405b806e006c011873901220254ae580a10087010c02d40a1803a006c04cc0990241025601b808c812300dc02a808d839600840514087a6821e1c409804f005e125c917808d0211015639c80ca8087015404a807d0086021c51687471455021e39e87411451010e00d825704b61ce40e28385008606ec527807907d60394048873d0e822abc59a8b5116ba0b7419286cf010e2c7a048c01b04ae02445aa88751731024600d825704b61d1c59b8b5316be2ac416e8683064e1b2c05280878fce0efc3fe814d1071015600d825704b61ce40e288bf118e01f40638385008606ec52783eb10ca0b74048808700aa2e52048cb9310ea2d32043c73b0d8a2d2c5898b5b0d060c9c1df87e714fe1ff40a64037806e006a033cdf108ae37f2031c18100cd00de39c8227070a0dec0118063006e01f404883ef0e72021c04ac0950e7a1d1c5c44095970e1d045c540918e72089c1bd8385006e01f45c08739044e0dec1c2803700fa2dfc39c822706f60e1401b807d0e762e0c39c83ef010f04ac03ac739076100de05a8037144628245078a2106021cec50280eb144900de1f780b50e7201d45148741006e28b203ac73d0e8e282c5158a1101d60c0450340638e720fbc011805b006f04ac1d840238e7201d40d78023011e0e1c0dc8063044e293c1f580b7030a0282011c075035e02f400a86a9006e021c2f7813d039601b4037863b0622008c42f872d2906075c2d886bd02f1021e01b80750e720cec011806b1ea24b940c8802104c6032a011c01b004600e40438568806f01d400d80bd0d521ce405a80e101be024419d806b004600e403e8037071a13941b18c7503e60104143409180ea006c0d780470bde006c18881e72bf6157c01140758e72024403a8095027a17bc39c80630036008c01c836d00fa00dc1c681d10192047c15580b080eb1ce4048806300361cd4011803900fa00dc27281a9008e57ec39c809100c61cd400d8023007201f401b838d00ea0464348889d0195046600d87390122018c011803900fa549401b40918e720d5c1a4811902520324048412383de0a740c640918036) (q (ReplayFast.packedGroup 6 0x37bc70b8dfb0832175c60e8c5708f2371c209877a8077006c00a802f267e1e1c3be803b1f72315c7eb403b8f0e1df400d802f002a003c2c695952bf657a403f805f1f3900367068ff31fe2003c2c695951541001e000801b0c7a19040048003003a009c00d8009002a001c67e8cf91f72385c7f38087030215bc7eb814b0095001e00e80270036002400a8007001a00dc7028fa700733f14b6b919118ad00de2eb847d0ade13d40148def1bf602bc20c8c57133e4c22014c4f50bae11f4049802f267e1e0c3c6936f116e3e72006c01d1f6e33d47f28cf11faa021c70a4007803a11f400d8009002a06a4a4d81930992066c0038fe51c2a060451c40078326066c23e85d7001a28e40038048801b0074702800f0b1a565401f4007803a00d420c8193033601c42b78a39262608048418181000e215422a822d29c1002600e8059008e04840b38419006a009c054816b035e024c99f890102d1000e009800903a60764000801b026604e409880e5017a00541ff8401001a576401480e9006e035c00180f700de08bc11d81bd03f201443b0875b0056570c2a2803905be00ec02680530fce0c945a68b4f15f6187ca7a821d117a2d1c43690b280a7004c45c87f3061e194438f8b4e809b004c5c88b8f169253fcb6994f480771a8c3528b9080732c94596830f064a1a94811402987fe00040ec81d3003600340148abf00fa2ca2014c01308020764000801b026604e407282e1158a00a4acf8ae28053004c18787610eb62b9457394ff0d461f9c45c87f3056e4d8a006c01b0666035c2b083c506190026098800107fe1afc004832f071d002635f8349069a18f4000801b06fa035c0288003008e01c40d7949b03261b5c0e040038002006c06b81cd03a6076409880e509e200240018b2f14fe2aa416f80fd016608545894009839a074c0ec8a9714be2c9405980fd05be085457d4003802619f40fc80d6800300740008059004e000c00a8def193a3e9c65086411f6e00247ce81af0c7a3ebc0068fb88013007400a80010006006c0138def1d5619047db8fa727061e1c3be878b11121e0c09a802f1942327402c83e100be01fc12b95fb05c200240f38fb8801301640498061001e4dbc23c86ef0dd613dc4e8857910c500060018641003a009cb73801b00024df43c388130efa1e0c40d8093006a000c004815f1d7e308c60f8ecf080a100401480231d6a315c02f80430266094c3fd88731086115c08491d50d7206242c785bf089500c637588868053007460f8c231d7e057c0d7863d1d8e00347684009803a000400d80272dce4df43c387a3291a5a1c09a8003005200247f28fc5003a33440d78fe10c7a03147f34009826a4df43c387a30efa00d407d849f24d6002453d858d00fe0c7c13b97108053007408a81af00b9000600e80272dce006c0018db31c0a46e424f8dfb035e19047068e150ade48244268845111220a4000863d1c2d008eb7b8c23183e021c75a400380060086013801f80263862001c013003e06cc20084050076000c7fa802103024e7c3c3877d0f46006c011802580263b4a011c49f026a008c01882e3261d008e00981b3273e1e1c3d1877d030200eca46849f217204d4b4380d9006229ec00480cd0d0e01fc19382530fce1fcc0d78cc8804300740098ec5035e3f2cb43801a80070074009801f0366008c0128fed1d8a337466f817d00423fbc00185d7026a5a1c04d8fca804300740098ec502fa079c010801a804b004cb7b8ed28047004c00f803b036617d410780252dee4e7c2b784f5046e30bc3c1878911d6127481f863b00463b6436385dd00e622b4abe4025803e004c00e8ec521ca1e0c80a92e71e3a05f4001947b0041008e0098093083255aca8a8ed88043004c00e81b326fa1e1c3d1877d1d8a3d7c09a80d911f210aca9b401f802a033a00cc0131f75005e00e8fe68027004c14e801d002e004c011873900321a5c0104019803a009400f80170026008c39c93692b2a430c0f781e704de08ac00c8029009a4694abd839b08e602d40b6402980461ce484c819120c5009600e80170026008c39c86930043430c38a401f802e01b439c802300260ef41e08015003e27a49b4822505e202da00fc02307560f0400980b52265005e0098023116a005c3078022802f007400982ad0c76005c011870f01e61ce4451801f044a15441e496e714d9007e00982ad0c76005c011870f0e72228c18a801b017a1c0400f827b03e20084ad0802500a208fc07c80e88043006c05e804d020e55fa00fc013055a008c3878739114618ec00b949b2b4251ec0264017803602f401187390d564264831806b006e0f948b54013802e18ec01180170026007c00d80d72bf600a401083cb081228fa010c023002e00a400e80210026005c011873901561b641db826f14d9008600b813d0041007e00d8067003d00a61e083ab0155008600b873900460c4c069802103d5007e00e802700461b9c085807b017205ac09080a9052e470a009c01d0046007c1e3873902de009c00b863b002607acb2296e6803f0074013801700461ce431d802900261a5c00f80aa8053007401187390c76273200fc39b003a05bc0f6964503d5005e00d805500ce01d402a80150052102417687df0f0a00e402d801700ea007c014840905da1f7c3c2805300f202360138e0c80a7) (ReplayFast.packedGroup 6 0x17c2eb8479012e13ec418878101060ccc12780412261000e0048047000e42443c182950126000c00540118012011c00390910f1621fc00585d704fe491a004c0110102001c2fa863d0011004600980070f7e1e1484880270022001c00987bf0f0a424400e40138026001c14a8021000e0a5431e801c8027004c00b801d801606bc046856f035213240d580070bea009c70b81250bae11f420c92491b8e0e6c032829d00ea4f8cafd80d715bd005e009800b000e42440c0878b035e21fc3f1803f0092021c03e82b30326066c03b856f00d63fcc9e78521248d004e0058007002e42440c0878b035e1f8c02482b30326066c03b856f0025005e0138010802718f404540118c7a007a005c00700220184026801321220a5401b800b0f161e0c3c681af10fe01b400e85950b1e18f4039806f0126106400b95b90bae11f447e883109fa01fa00ec04d000e004c005800f0c7a005a009c027005d0046030843d008e001c22b9033004e00bc05c82952d0e01741998004800f001c32080190052007c0408029000e004421e8457245e012c00e80b9002616340444011801600e40d7808b273e1e243e181812dee013c2b7849500ee066c0d081930062009402a801103521364038867908aa01eca4d402981e6001a00ac0150051004e0098112800300040e7401d8026007400a80448117004c7fa4089817a08ca043c00103b5021605e81d68103004c0d9407f802654c203dc0bd27e901e600094bc80ef00040ef4075802a16c2039c01d19a101be00e8ccc80db00747f0406b802a3eba034c0151f39019e00a8eaa80c3007400a8fa680bb007475f405b8002078a02cc0131fbd01560098f2a80a700547dc404d803a048200cc0150031012e0098d0080930004174403f80020bb201dc0131ea900de00e8fc48067004c75d40318026029a017c01d1c09001e00e8145000e10f4023812f08ae017c91e80b91fca5a1c9cf8ecf0f0e1df4409802d866600da003cfd50026001c31e8ffc800f00740008145025e1064049802d1ff6001c23e816b1fca33d4678939f09ea0604027878b0f061f2493e849d092e1f8ca5e9464805b06bc7f84007803a00040d484c9035e0514097847d02d63f9403b939f22ce1e2c3c1807d0fc620a41228b0e800b4fdc3c388130efa00bc22b8c57098647540869258800703442fb95268003007400980010036000c54e8005006201441998033035606a40d7808b1fea001c017803b1fda00b458b8f2f0ade1254034403b8c7603d2019c00100062a7400f80130002000c0188333003600540178033267e1e1c3be8813007200dc7dd403980263f6201bc02f0086042462b810d23a900ce00e801300063fa2018c013000600547dd80b90026001c000801b000a000c00881b3245e3f62008c013003a2a7405e86ad035606bc0088e1b0c760c54152831b03865c742e64011802606bc7fa81a90992006c00a800b00223efc018863b1f8100c6009802f267e1e0c414856f2c323c1c0c3809e8023004c00d81af1fea002c2b7802f267e1e0c05c8013083206bc7fa81a9099206cc00d8257002200c431d8ffc8063004c7ff4011905213d4049951508fa02742a9400b802600747f44005803a004c0018005035e3fd4000801b000e0044018800d002a17d47f485b101ae356c2b78ade800b007400980010036000c0038011006200340d990910f161f3c14a80151f463f2c7aa800b0b2e4d6409881cd000a21bc24a831f2e0a3c4a018c0130366006c0f3959501ea16340d5800f1fbd00460098033000606cc000801b000e42443c4903f0f0e1df43c19015005e005402f845700223d2c01895cd00fd00c600e801300020ccc02880151f5a04c40ec81cd2ada3c1c9d891292675004600e8013000e000c00a8001003600cc22b8fad030232a420d802f036642443c1809300be097c3c4903f0f0e1df480a878b0f9e0a5420280e504ae082c0ec81cd006200dc00881e527623c1c0c3937b0736544405a93a0806f00bc0a0820d04121a1c2c887728067007400980030366000400d800721221e2481f87870efa1e0c14a802f0126005420084050066106c02f902504be020491e824f04a604cc0ec81d32b3a3d2c7af8c77279e49642ca858f00625bb2019c033002600740038001000606cc00d81d3030205cca9b8fcb1ebe3c7404581a88067004c00181b30002006c00390910f0e1df414a8401080a039400a803305c202140ec81cd15a62c14538821d078a0f2c1d98b7d16862e045ab950b0d961f9c04487fd02f653e2019c0130366006c848878b0fc60a54173824f2b3a003600995fb0365001e009800100062a7470c4003800219040038003153a3852001c01d0c82001c7f280151f6e000400d863d0012000c159939f0f0e1df4409898300360ccc07a829d035603fc7ea400780060acc000801b0c7a19040048007052a42443c587e305ce5734afd4007803a00040038a9d1c09001e0018001003618f4320801507fe009c05a8e170bae001c05780ad006e0032003c01d002a009c6f784191c2e0acc0d581af0b7218d49b88e0d0fa20c443348dc701ba00ca001c001003618f432080090006009c003800d803a005400d8009001a06bc01d8e051f4e00e47f2403b802a006c004800d035e00ec7db8fd51c2a00d40788c56807706bc00d80150076))) (q (ReplayFast.packedGroup 4 0x4001812480030024023800721221e2c3f18003001601a431e8053001e04b403c858d000202e4aca80668007004c0018009004e00446fd80070012011c81581e70171004601a8009008e001c005809321221e0c3c3877d1026004491781a7008604248ea80b904a6125c00a802d1d8d005620c803500be097c22b881b000e002c23b952711a65162008c009008e001c84887890f86002c2fa8fcd0302008c2b7805b00ee04c40d08f0d2ada061c03a95e914f9000e00980090016001c00b80031f9a00547eb40038012011c00390910f0e204c01a80110212000c7f940178012011c003800b002e017c22b801d173602e401391b90cae36ca00ec0271c2d005e01380091bf5004e00980170c7a00240238007001657ecaf48043001e3f5a00bc63d0026005c0048047000e42443c587e3052a573401f40178012011c003801321221e2c3f182950016005c75a849f01aa0124b298f0c802f002c0d380111da1004e013800900c600240238007001640cc9748db3033a005c0098051035a06c4076930b01b62f9c264808503de00ac33c8057092a37ec1428e16802f002402380072bf657a401e8dd28027001c00984c903ce005c2eb8e16802f1064004800b1bf6385c6e3847912aa30d2009c63d00a2002401a8419000e002c6fd8e171b8e) (q (ReplayFast.packedGroup 2 0x11c003800321221e1c409878b0f9e21fc14a80050002002c007803b001a165c80793bf2582554c0f2813100b200cc05f81fb0766039a007c0030012011c08780058012000c0078005000200e4000800b034e0092007c001003100161998009008e001c0018295000200e400280188007009c00f8001804e) (ReplayFast.packedGroup 0 0x6c00080190012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36840 : (runProg 6 (evenMask 217) (s36840,get4 s36840 0) p36840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h80 h85 h94 h100 h102 h103 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u120 := (R (R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104) u112 112)
  have u72 := (R (R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104) u112 112)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,Z4950,Z894,Z894⟩,⟨(R u16 Z1614 16),Z6169,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7008,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z163 u8 8),Z3817,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1077 85),(R Z5176 u112 112),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1974 37),Z6476,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),Z7185,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z498,Z4168,Z498,Z498⟩,⟨(R u120 Z1242 120),(R Z5457 u112 112),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z2291 37),(R (R Z6700 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u94 Z3193 94),(R (R Z7358 u52 52) u116 116),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u16 Z686 16),Z4492,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1424 91),(R (R Z5772 u100 100) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2516 121),Z6853,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3359,(R (R Z7656 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,(R Z5039 u112 112),Z929,Z929⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6218 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2825,Z7041,Z2825,Z2825⟩⟩,⟨⟨(R Z272 u38 38),Z3861,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1128 85),Z5262,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2136,(R (R Z6555 u52 52) u116 116),Z2136,Z2136⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7235,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4252,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1323,Z5507,Z1323,Z1323⟩,⟨Z2341,Z6738,Z2341,Z2341⟩,⟨Z3236,Z7389,Z3236,Z3236⟩⟩,⟨⟨(R u16 Z728 16),(R (R Z4563 u100 100) u112 112),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u85 Z1487 85),Z5954,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2574,Z6882,Z2574,Z2574⟩,⟨Z3413,Z7739,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z971 91),Z5080,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,Z6259,Z1773,Z1773⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7090,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3891,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1168,Z5338,Z1168,Z1168⟩,⟨Z2160,Z6592,Z2160,Z2160⟩,⟨(R Z3100 u116 116),Z7280,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z605,Z4340,Z605,Z605⟩,⟨(R u27 Z1371 27),Z5605,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2380 u102 102),Z6767,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3270,Z7525,Z3270,Z3270⟩⟩,⟨⟨(R Z773 u80 80),Z4644,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u94 Z1541 94),Z6006,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R Z2618 u52 52),Z6923,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3471,Z7768,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1013 u52 52),Z5129,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1879 37),Z6381,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2935 121),Z7161,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4096 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,(R Z5398 u112 112),Z1206,Z1206⟩,⟨(R u108 Z2252 108),(R (R Z6673 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3149 121),Z7314,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z654,Z4416,Z654,Z654⟩,⟨(R u91 Z1392 91),(R (R Z5710 u100 100) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,Z6805,Z2427,Z2427⟩,⟨(R u120 Z3301 120),(R (R Z7557 u52 52) u116 116),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4732,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1565 27),Z6078,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2722 u21 21),Z6976,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3547,(R (R Z7833 u52 52) u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z904,(R Z4972 u112 112),Z904,Z904⟩,⟨(R u16 Z1626 16),Z6179,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u120 Z2781 120),Z7025,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u72 Z172 72),Z3824,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5191,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2096 121),(R (R Z6480 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2956 57),Z7205,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z506,Z4188,Z506,Z506⟩,⟨(R u120 (R u72 Z1246 72) 120),(R Z5472 u100 100),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u101 Z2311 101),Z6717,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3198,Z7364,Z3198,Z3198⟩⟩,⟨⟨Z704,(R Z4516 u100 100),Z704,Z704⟩,⟨(R u91 Z1428 91),(R Z5787 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R (R Z6870 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3376,(R (R Z7674 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z5054,Z933,Z933⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,⟨(R Z2831 u56 56),Z7050,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3866,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u94 Z1132 94),(R Z5295 u112 112),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2141 u44 44),Z6567,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7252,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4272,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1330 u30 30),(R (R Z5544 u100 100) u112 112),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2350 u38 38),Z6747,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3247,(R (R Z7393 u52 52) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z733 16),(R Z4584 u100 100),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u94 Z1529 94),Z5963,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2586,Z6903,Z2586,Z2586⟩,⟨Z3420,Z7756,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),Z5087,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,Z6273,Z1788,Z1788⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7114 u52 52) u116 116),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3930,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u85 Z1177 85),Z5367,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2170,Z6599,Z2170,Z2170⟩,⟨(R u57 Z3111 57),Z7284,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4360,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1379 91),(R Z5633 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,Z6774,Z2388,Z2388⟩,⟨Z3277,Z7529,Z3277,Z3277⟩⟩,⟨⟨(R u16 Z780 16),(R Z4664 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u94 Z1545 94),Z6010,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2639,Z6929,Z2639,Z2639⟩,⟨Z3483,Z7785,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3784,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,(R Z5141 u112 112),Z1018,Z1018⟩,⟨(R u37 Z1883 37),(R (R Z6386 u52 52) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2939 121),Z7166,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,⟨(R (R Z1225 u8 8) u56 56),Z5406,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z6678,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨Z3161,Z7318,Z3161,Z3161⟩⟩,⟨⟨(R Z668 u69 69),(R Z4432 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1396 27),(R Z5732 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6824,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R Z3313 u112 112),(R (R Z7562 u52 52) u116 116),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u1 Z840 1),Z4909,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1572 27),Z6097,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6992,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3564,(R (R Z7839 u52 52) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,Z4988,Z908,Z908⟩,⟨(R u94 Z1645 94),Z6194,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u120 Z2792 120),Z7029,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z191 u100 100),Z3835,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1107,(R Z5215 u112 112),Z1107,Z1107⟩,⟨(R u121 Z2109 121),Z6545,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2976 121),Z7212,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z510,(R Z4216 u100 100),Z510,Z510⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5488 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),Z6726,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u94 Z3203 94),Z7368,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u94 Z714 94),Z4532,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1447,(R Z5846 u112 112),Z1447,Z1447⟩,⟨Z2548,(R (R Z6874 u52 52) u116 116),Z2548,Z2548⟩,⟨Z3384,Z7679,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z938 27),Z5061,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1737 u38 38),Z6237,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2839 120),Z7056,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z326,Z3875,Z326,Z326⟩,⟨(R u94 Z1141 94),Z5311,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2148,Z6580,Z2148,Z2148⟩,⟨Z3052,Z7256,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨Z1347,(R Z5570 u112 112),Z1347,Z1347⟩,⟨(R Z2355 u38 38),Z6754,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3259,Z7397,Z3259,Z3259⟩⟩,⟨⟨Z763,Z4600,Z763,Z763⟩,⟨(R u94 Z1533 94),Z5981,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2590 u116 116),Z6912,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3441,Z7760,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,Z5093,Z992,Z992⟩,⟨(R (R Z1813 u100 100) u103 103),Z6292,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 Z2925 57),Z7135,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u1 Z415 1),Z4064,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1188 85),Z5372,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2197 108),(R (R Z6659 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3123 57),(R (R Z7288 u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z639,Z4380,Z639,Z639⟩,⟨(R u91 Z1383 91),Z5650,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,Z6778,Z2401,Z2401⟩,⟨(R Z3289 u56 56),(R (R Z7535 u52 52) u116 116),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u16 Z787 16),Z4684,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u94 Z1549 94),(R (R Z6014 u52 52) u116 116),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2645 u116 116),Z6949,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3505,Z7789,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3791,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1036,(R (R Z5150 u100 100) u112 112),Z1036,Z1036⟩,⟨(R u101 Z1899 101),Z6391,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),Z7171,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z480,Z4136,Z480,Z480⟩,⟨Z1232,Z5416,Z1232,Z1232⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R Z6689 u52 52) u116 116),(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,⟨(R Z3180 u30 30),Z7337,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u16 Z672 16),Z4448,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1400 27),(R Z5737 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u16 Z2445 16),Z6842,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3322,Z7643,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z866 65),Z4919,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),Z6131,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6998,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3570,(R (R Z7843 u52 52) u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,(R Z5005 u112 112),Z920,Z920⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6199,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2817,(R (R Z7033 u52 52) u116 116),Z2817,Z2817⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u85 Z1122 85),(R Z5251 u112 112),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2124,Z6551,Z2124,Z2124⟩,⟨(R u121 Z2980 121),Z7229,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4228 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5496,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2330,Z6730,Z2330,Z2330⟩,⟨Z3219,Z7385,Z3219,Z3219⟩⟩,⟨⟨(R Z719 u80 80),Z4552,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u94 Z1476 94),Z5872,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2561,(R (R Z6878 u52 52) u116 116),Z2561,Z2561⟩,⟨Z3390,Z7735,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z959,Z5073,Z959,Z959⟩,⟨(R (R Z1761 u100 100) u102 102),Z6254,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2858 u103 103),Z7066,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u72 Z380 72),Z3881,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1156,Z5324,Z1156,Z1156⟩,⟨(R u108 Z2156 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7263,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z582 16),Z4320,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1357,(R Z5591 u112 112),Z1357,Z1357⟩,⟨Z2374,Z6761,Z2374,Z2374⟩,⟨Z3264,Z7507,Z3264,Z3264⟩⟩,⟨⟨Z768,Z4620,Z768,Z768⟩,⟨(R u94 Z1537 94),Z5991,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2594,Z6916,Z2594,Z2594⟩,⟨Z3447,(R (R Z7764 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,Z5101,Z1003,Z1003⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6365,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2931 121),Z7142,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,(R Z5383 u112 112),Z1199,Z1199⟩,⟨(R u108 Z2205 108),Z6666,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3138 121),Z7292,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z644,(R Z4395 u112 112),Z644,Z644⟩,⟨(R u91 Z1388 91),(R Z5671 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,Z6801,Z2407,Z2407⟩,⟨Z3294,(R (R Z7553 u52 52) u116 116),Z3294,Z3294⟩⟩,⟨⟨(R u16 Z796 16),Z4704,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1558 27),Z6024,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2706 37),Z6957,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3512,(R (R Z7793 u52 52) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,⟨(R Z1040 u116 116),Z5162,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1970 37),Z6400,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2948 57),Z7179,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z485,(R Z4152 u100 100),Z485,Z485⟩,⟨(R u120 Z1236 120),Z5431,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z2284 37),(R (R Z6693 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3184 u30 30),Z7341,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z678,(R Z4476 u100 100),Z678,Z678⟩,⟨(R u27 Z1404 27),(R Z5760 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),Z6846,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3351,Z7649,Z3351,Z3351⟩⟩,⟨⟨Z883,Z4938,Z883,Z883⟩,⟨(R u91 Z1596 91),(R (R Z6156 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2760,Z7004,Z2760,Z2760⟩,⟨Z3577,Z7847,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z896,Z4955,Z896,Z896⟩,⟨(R u16 Z1616 16),Z6170,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2778 u38 38),Z7022,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z164 u8 8),Z3818,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1083 85),(R Z5177 u112 112),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u57 Z2067 57),(R (R Z6477 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),Z7186,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z499,Z4172,Z499,Z499⟩,⟨(R u120 (R u72 Z1243 72) 120),Z5458,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u101 Z2304 101),Z6702,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u94 Z3194 94),Z7359,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z689,Z4496,Z689,Z689⟩,⟨(R u91 Z1425 91),(R (R Z5773 u100 100) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2519 121),Z6854,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3372,Z7657,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,(R Z5040 u112 112),Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6219 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2827 u56 56),Z7043,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3862,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R (R Z5270 u100 100) u112 112),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨Z2137,(R (R Z6556 u52 52) u116 116),Z2137,Z2137⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7236,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4256,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1327,Z5508,Z1327,Z1327⟩,⟨Z2342,Z6743,Z2342,Z2342⟩,⟨Z3240,Z7390,Z3240,Z3240⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4564 u100 100) u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u85 Z1493 85),Z5956,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2577,Z6883,Z2577,Z2577⟩,⟨Z3415,Z7740,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z973 91),(R Z5081 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1775,Z6260,Z1775,Z1775⟩,⟨(R u120 Z2900 120),(R (R Z7091 u52 52) u116 116),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3914,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R Z1170 u21 21),Z5341,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2161,Z6594,Z2161,Z2161⟩,⟨Z3105,Z7281,Z3105,Z3105⟩⟩,⟨⟨(R u108 Z606 108),(R Z4344 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1374 27),(R (R Z5610 u100 100) u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6769,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3271,Z7526,Z3271,Z3271⟩⟩,⟨⟨(R Z774 u80 80),Z4648,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u94 Z1542 94),Z6007,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2632,Z6926,Z2632,Z2632⟩,⟨Z3472,Z7782,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3775,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1014 u52 52),(R Z5131 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1880 37),Z6382,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2936 121),Z7162,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z455,Z4100,Z455,Z455⟩,⟨Z1212,(R Z5400 u112 112),Z1212,Z1212⟩,⟨(R u108 Z2253 108),(R (R Z6674 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3150 121),Z7315,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z660,Z4420,Z660,Z660⟩,⟨(R u91 Z1393 91),(R Z5714 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2429 u103 103) u112 112),Z6819,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3303,Z7558,Z3303,Z3303⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4904,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1566 27),Z6080,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2729 101),Z6977,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3550,Z7835,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z905,Z4976,Z905,Z905⟩,⟨(R Z1628 u30 30),Z6185,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2784,Z7026,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z173 72),Z3825,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5192,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2100 121),Z6485,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2973 121),Z7206,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z507,Z4204,Z507,Z507⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5474 u112 112),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u101 Z2313 101),Z6719,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u94 Z3200 94),Z7365,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u94 Z705 94),Z4520,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1429 91),(R Z5788 u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,Z6871,Z2537,Z2537⟩,⟨Z3378,Z7675,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z934,Z5055,Z934,Z934⟩,⟨Z1726,Z6226,Z1726,Z1726⟩,⟨(R u120 Z2833 120),Z7051,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3868,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u94 Z1138 94),(R Z5296 u112 112),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u108 Z2144 108),Z6577,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7253 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4276 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1331,(R Z5550 u100 100),Z1331,Z1331⟩,⟨(R Z2351 u38 38),Z6748,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3251,(R (R Z7394 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z734 16),(R Z4588 u100 100),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u94 Z1530 94),Z5964,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2587,Z6905,Z2587,Z2587⟩,⟨Z3432,Z7757,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z982 91),Z5089,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1789,(R (R Z6277 u52 52) u116 116),Z1789,Z1789⟩,⟨(R u57 Z2915 57),Z7132,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z406,Z3950,Z406,Z406⟩,⟨(R u85 Z1178 85),Z5368,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2181,Z6600,Z2181,Z2181⟩,⟨(R u57 Z3112 57),Z7285,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨(R u91 Z1380 91),(R Z5635 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,(R (R Z6775 u52 52) u116 116),Z2389,Z2389⟩,⟨Z3280,Z7530,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z781 16),(R Z4668 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u94 Z1546 94),Z6011,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2641 u116 116),Z6930,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3489,Z7786,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3786,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1026,Z5142,Z1026,Z1026⟩,⟨(R u37 Z1885 37),(R (R Z6387 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2940 121),(R (R Z7167 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z471,Z4120,Z471,Z471⟩,⟨(R (R Z1226 u8 8) u56 56),Z5407,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z6680,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨Z3166,Z7319,Z3166,Z3166⟩⟩,⟨⟨(R Z669 u69 69),Z4436,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5733 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2434 u103 103),(R (R Z6825 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3317,(R (R Z7563 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z852 u21 21),Z4910,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1580 91),Z6099,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2738 101),Z6995,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3566,Z7840,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z4995 u112 112),Z909,Z909⟩,⟨(R u94 Z1647 94),Z6195,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u120 Z2794 120),Z7030,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3839,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1108,Z5216,Z1108,Z1108⟩,⟨Z2112,Z6547,Z2112,Z2112⟩,⟨(R u121 Z2977 121),Z7213,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z511,Z4220,Z511,Z511⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5491 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z6727 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u94 Z3204 94),Z7369,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z715,Z4536,Z715,Z715⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5850 u112 112),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2551,Z6875,Z2551,Z2551⟩,⟨Z3385,(R (R Z7682 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z941 27),Z5062,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1758,Z6239,Z1758,Z1758⟩,⟨(R u120 Z2841 120),Z7058,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3876,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1148,Z5316,Z1148,Z1148⟩,⟨Z2150,Z6581,Z2150,Z2150⟩,⟨(R (R Z3073 u44 44) u52 52),Z7259,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z570 16),Z4304,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u94 Z1350 94),(R Z5571 u112 112),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2361,Z6758,Z2361,Z2361⟩,⟨Z3260,Z7502,Z3260,Z3260⟩⟩,⟨⟨Z764,Z4604,Z764,Z764⟩,⟨(R u94 Z1534 94),Z5984,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2591 u116 116),(R (R Z6913 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3443,Z7761,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z995,Z5096,Z995,Z995⟩,⟨(R (R Z1814 u100 100) u103 103),Z6353,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2927 57),Z7136,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1189 85),(R (R Z5375 u100 100) u112 112),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2198 108),(R (R Z6660 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3132 121),(R (R Z7289 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z640,(R Z4384 u100 100),Z640,Z640⟩,⟨(R u91 Z1384 91),Z5651,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2403,Z6794,Z2403,Z2403⟩,⟨(R Z3290 u56 56),Z7536,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u16 Z789 16),Z4688,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u94 Z1550 94),(R (R Z6016 u52 52) u116 116),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2646,Z6950,Z2646,Z2646⟩,⟨Z3508,Z7790,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3792,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u116 116),(R Z5156 u100 100),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1901 101),Z6392,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),Z7174,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z481,Z4140,Z481,Z481⟩,⟨(R u72 Z1233 72),Z5417,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2276,(R (R Z6690 u52 52) u116 116),Z2276,Z2276⟩,⟨(R Z3181 u30 30),Z7338,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u16 Z673 16),Z4460,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1401 27),Z5750,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u16 Z2451 16),Z6843,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3327,Z7646,Z3327,Z3327⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4920,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1590 91),(R (R Z6153 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6999,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3572,(R (R Z7844 u52 52) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z5010,Z921,Z921⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6209,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2819,Z7035,Z2819,Z2819⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3858,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z5258 u100 100),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨Z2126,Z6552,Z2126,Z2126⟩,⟨(R u121 Z2981 121),Z7232,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4232,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5497,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2332,Z6732,Z2332,Z2332⟩,⟨Z3232,Z7386,Z3232,Z3232⟩⟩,⟨⟨Z724,(R Z4556 u100 100),Z724,Z724⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5874,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R Z2563 u52 52),(R (R Z6879 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3403,Z7736,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z964 91),Z5074,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1762 u100 100),Z6256,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7067,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3882,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1157,Z5326,Z1157,Z1157⟩,⟨(R u108 Z2157 108),(R (R Z6587 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3090 108),Z7264,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4328,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1364 27),Z5599,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6762,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3265,(R (R Z7508 u52 52) u116 116),Z3265,Z3265⟩⟩,⟨⟨Z770,(R Z4624 u112 112),Z770,Z770⟩,⟨(R u94 Z1538 94),Z5993,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2606,Z6918,Z2606,Z2606⟩,⟨Z3449,(R (R Z7765 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3757,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1006,(R Z5108 u112 112),Z1006,Z1006⟩,⟨(R (R Z1842 u44 44) u52 52),Z6377,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2932 121),Z7143,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4084 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,Z5388,Z1201,Z1201⟩,⟨Z2207,Z6668,Z2207,Z2207⟩,⟨(R u121 Z3142 121),Z7308,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z645,(R Z4396 u112 112),Z645,Z645⟩,⟨(R u91 Z1389 91),(R Z5690 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2420,(R (R Z6802 u52 52) u116 116),Z2420,Z2420⟩,⟨(R u120 Z3295 120),Z7554,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4708,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1559 27),Z6026,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2708 37),Z6958,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3539,Z7794,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z151,Z3813,Z151,Z151⟩,⟨(R Z1041 u116 116),Z5163,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1971 37),Z6469,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),Z7182,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z488,Z4156,Z488,Z488⟩,⟨(R u120 (R u72 Z1237 72) 120),(R Z5436 u112 112),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u37 Z2285 37),(R (R Z6694 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3187,Z7353,Z3187,Z3187⟩⟩,⟨⟨Z680,Z4480,Z680,Z680⟩,⟨(R u91 Z1421 91),(R Z5767 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2493 57),Z6850,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3352,Z7650,Z3352,Z3352⟩⟩,⟨⟨Z885,Z4940,Z885,Z885⟩,⟨(R u91 Z1597 91),Z6158,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2771,(R (R Z7005 u52 52) u116 116),Z2771,Z2771⟩,⟨Z3579,(R (R Z7849 u52 52) u116 116),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,(R Z4959 u112 112),Z898,Z898⟩,⟨(R u16 Z1623 16),Z6171,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7023 u52 52) u116 116),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z166 u8 8),Z3820,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5181,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u57 Z2074 57),(R (R Z6478 u52 52) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2954 57),Z7187,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z501,Z4180,Z501,Z501⟩,⟨(R u72 Z1244 72),(R (R Z5466 u100 100) u112 112),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z2307 101),Z6714,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3196,Z7360,Z3196,Z3196⟩⟩,⟨⟨Z702,Z4504,Z702,Z702⟩,⟨(R u91 Z1426 91),(R Z5778 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2523 121),Z6855,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3373,Z7658,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R Z5041 u112 112),Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6220 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2829 u56 56),Z7044,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3863,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z5276 u100 100),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R Z2138 u44 44),Z6558,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7248,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4264,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1328 u30 30),(R Z5514 u112 112),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2345,(R (R Z6744 u52 52) u116 116),Z2345,Z2345⟩,⟨Z3241,Z7391,Z3241,Z3241⟩⟩,⟨⟨(R u16 Z731 16),(R Z4572 u100 100),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u94 Z1527 94),Z5961,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2584,(R (R Z6897 u52 52) u116 116),Z2584,Z2584⟩,⟨Z3417,Z7754,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z977 91),Z5082,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1786,Z6269,Z1786,Z1786⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7108,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3918,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u85 Z1175 85),(R Z5345 u112 112),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2162,Z6596,Z2162,Z2162⟩,⟨(R u57 Z3106 57),Z7282,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4348,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1377 27),(R Z5616 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,Z6770,Z2382,Z2382⟩,⟨Z3274,(R (R Z7527 u52 52) u116 116),Z3274,Z3274⟩⟩,⟨⟨(R Z775 u80 80),(R Z4652 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u94 Z1543 94),Z6008,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2633,Z6927,Z2633,Z2633⟩,⟨Z3473,(R (R Z7783 u52 52) u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3776,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1015 u52 52),Z5135,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1881 37),Z6384,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2937 121),(R (R Z7163 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,⟨(R Z1222 u8 8),(R Z5401 u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2259 108),(R (R Z6675 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3155,(R (R Z7316 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z665 u69 69),Z4424,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,(R Z5715 u100 100),Z1394,Z1394⟩,⟨(R (R Z2430 u103 103) u112 112),Z6820,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨(R u120 Z3305 120),Z7559,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z830,Z4905,Z830,Z830⟩,⟨(R u27 Z1570 27),(R (R Z6086 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2732 101),(R (R Z6978 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3551,(R (R Z7837 u52 52) u116 116),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z906,Z4980,Z906,Z906⟩,⟨(R u94 Z1634 94),Z6188,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2788,(R (R Z7027 u52 52) u116 116),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z178 72),Z3830,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5193,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z6533,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2974 121),Z7209,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z508,Z4208,Z508,Z508⟩,⟨Z1254,Z5475,Z1254,Z1254⟩,⟨(R u101 Z2316 101),Z6721,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3201,(R (R Z7366 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z706,Z4524,Z706,Z706⟩,⟨(R u91 Z1430 91),Z5829,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,Z6872,Z2541,Z2541⟩,⟨Z3380,Z7676,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z35,Z35⟩,⟨Z935,Z5056,Z935,Z935⟩,⟨(R Z1734 u38 38),Z6228,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2834 120),Z7052,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3873,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u94 Z1139 94),(R Z5297 u112 112),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2145 108),Z6578,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7254,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4280,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1344 94),(R Z5567 u112 112),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2353 u38 38),Z6750,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3257,Z7395,Z3257,Z3257⟩⟩,⟨⟨Z739,Z4592,Z739,Z739⟩,⟨(R u94 Z1531 94),Z5968,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R Z2588 u116 116),Z6907,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3433,Z7758,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,Z5090,Z985,Z985⟩,⟨Z1791,(R (R Z6278 u52 52) u116 116),Z1791,Z1791⟩,⟨(R u57 Z2923 57),(R (R Z7133 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1186 85),Z5370,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2193 u44 44),(R (R Z6657 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3117 57),Z7286,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z621,Z4368,Z621,Z621⟩,⟨(R u91 Z1381 91),(R Z5636 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,Z6776,Z2392,Z2392⟩,⟨Z3283,Z7533,Z3283,Z3283⟩⟩,⟨⟨(R u16 Z783 16),(R Z4672 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u94 Z1547 94),Z6012,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R Z2642 u116 116),Z6931,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3491,(R (R Z7787 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3787,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1027,Z5145,Z1027,Z1027⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6388 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2941 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z475,Z4128,Z475,Z475⟩,⟨(R (R Z1227 u8 8) u56 56),Z5410,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R u108 Z2272 108) u112 112),Z6682,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3172,Z7333,Z3172,Z3172⟩⟩,⟨⟨(R Z670 u69 69),(R Z4443 u112 112),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),(R Z5735 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,Z6826,Z2438,Z2438⟩,⟨Z3319,Z7564,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z859 65),(R Z4914 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),Z6100,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2740 101),Z6996,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3568,Z7841,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,Z4999,Z910,Z910⟩,⟨(R Z1657 u80 80),Z6196,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2804 u102 102),(R (R Z7031 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3840,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1111,(R Z5228 u112 112),Z1111,Z1111⟩,⟨Z2117,Z6549,Z2117,Z2117⟩,⟨(R u121 Z2978 121),Z7214,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4224,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5493 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2325,Z6728,Z2325,Z2325⟩,⟨Z3205,Z7383,Z3205,Z3205⟩⟩,⟨⟨(R u94 Z716 94),Z4544,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1470 u30 30),(R Z5851 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2558,Z6876,Z2558,Z2558⟩,⟨Z3386,(R (R Z7683 u52 52) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z945 27),(R Z5066 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6245,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2845,(R (R Z7064 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R u72 Z334 72),Z3879,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1154,(R Z5320 u112 112),Z1154,Z1154⟩,⟨(R u108 Z2154 108),Z6584,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z3074 u52 52),(R (R Z7261 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u16 Z576 16),Z4308,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u94 Z1352 94),Z5584,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2362,Z6759,Z2362,Z2362⟩,⟨Z3262,Z7503,Z3262,Z3262⟩⟩,⟨⟨Z765,Z4612,Z765,Z765⟩,⟨(R u94 Z1535 94),Z5989,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2592,Z6914,Z2592,Z2592⟩,⟨Z3445,Z7762,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1000,Z5099,Z1000,Z1000⟩,⟨(R Z1817 u103 103),Z6362,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2929 57),Z7139,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1190 85),(R Z5380 u100 100),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2201 108),Z6662,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3136 121),Z7290,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z642,Z4388,Z642,Z642⟩,⟨(R u91 Z1385 91),Z5652,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,Z6797,Z2404,Z2404⟩,⟨Z3291,Z7538,Z3291,Z3291⟩⟩,⟨⟨(R u16 Z790 16),Z4692,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u94 Z1552 94),Z6018,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2700,Z6953,Z2700,Z2700⟩,⟨Z3509,(R (R Z7791 u52 52) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3803,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u116 116),(R Z5158 u112 112),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6398,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2946,Z7176,Z2946,Z2946⟩⟩,⟨⟨Z482,Z4144,Z482,Z482⟩,⟨(R u120 Z1234 120),(R Z5424 u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z2278 37),(R (R Z6691 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3182 u30 30),(R (R Z7339 u52 52) u116 116),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u16 Z675 16),Z4464,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1402 27),Z5751,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2456 u40 40) u44 44),(R (R Z6844 u52 52) u116 116),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3339,Z7647,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z872 65),Z4925,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1591 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2753,Z7000,Z2753,Z2753⟩,⟨Z3574,(R (R Z7845 u52 52) u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z5011,Z922,Z922⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6213,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2821,Z7037,Z2821,Z2821⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3859,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5259,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨Z2134,(R (R Z6553 u52 52) u116 116),Z2134,Z2134⟩,⟨(R u121 Z2982 121),Z7233,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4244,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5498,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2335,Z6734,Z2335,Z2335⟩,⟨Z3233,Z7387,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z726 16),(R Z4560 u100 100),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5890,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R Z2565 u52 52),(R (R Z6880 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3410,(R (R Z7737 u52 52) u116 116),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z967 91),Z5075,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z6257,Z1765,Z1765⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7085,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u72 Z385 72),Z3883,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1158,Z5329,Z1158,Z1158⟩,⟨(R u108 Z2158 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u108 Z3094 108),Z7278,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4332 u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1365 27),Z5600,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6763,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3267,Z7509,Z3267,Z3267⟩⟩,⟨⟨(R Z771 u80 80),Z4628,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u94 Z1539 94),Z5995,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2613,Z6920,Z2613,Z2613⟩,⟨Z3469,Z7766,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1011 u52 52),Z5115,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6379,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2933 121),(R (R Z7159 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1202,Z5389,Z1202,Z1202⟩,⟨Z2214,Z6669,Z2214,Z2214⟩,⟨(R u121 Z3143 121),Z7310,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,Z4400,Z647,Z647⟩,⟨(R u91 Z1390 91),Z5705,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2421,Z6803,Z2421,Z2421⟩,⟨Z3297,Z7555,Z3297,Z3297⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4724,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1560 27),Z6028,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2712 37),Z6972,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3545,Z7795,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z3814,Z161,Z161⟩,⟨(R u85 Z1070 85),(R Z5172 u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1972 37),Z6472,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2950 57),Z7183,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z492,Z4160,Z492,Z492⟩,⟨(R u120 Z1240 120),Z5440,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z2287 37),(R (R Z6695 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u94 Z3188 94),Z7356,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u16 Z682 16),Z4484,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1422 91),(R (R Z5768 u100 100) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2497 57),Z6851,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3353,Z7654,Z3353,Z3353⟩⟩,⟨⟨Z887,(R Z4945 u112 112),Z887,Z887⟩,⟨(R u91 Z1598 91),Z6160,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7006,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3589,(R (R Z7850 u52 52) u116 116),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,Z4963,Z901,Z901⟩,⟨(R u16 Z1625 16),Z6177,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u120 Z2780 120),Z7024,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R Z167 u8 8),Z3823,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5190,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R (R Z6479 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2955 57),Z7203,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z504,Z4184,Z504,Z504⟩,⟨(R u120 Z1245 120),(R Z5471 u100 100),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 Z2310 101),Z6715,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u94 Z3197 94),Z7361,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u94 Z703 94),Z4508,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1427 91),(R Z5786 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2525 121),Z6869,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3375,Z7673,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5044,Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6222,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2830 u56 56),(R (R Z7049 u52 52) u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R u85 Z1131 85),(R Z5292 u112 112),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2140 u44 44),Z6560,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7251,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4268,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1329 u30 30),(R Z5535 u112 112),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2348,Z6745,Z2348,Z2348⟩,⟨Z3245,(R (R Z7392 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z732 16),(R Z4580 u100 100),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1528 94),Z5962,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2585,Z6901,Z2585,Z2585⟩,⟨Z3418,(R (R Z7755 u52 52) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3743,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z979 91),Z5086,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1787,Z6271,Z1787,Z1787⟩,⟨(R u120 (R u104 Z2905 104) 120),Z7113,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3926,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u85 Z1176 85),(R Z5366 u112 112),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2168,Z6598,Z2168,Z2168⟩,⟨(R u57 Z3110 57),(R (R Z7283 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4352,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1378 91),(R Z5632 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2385,Z6773,Z2385,Z2385⟩,⟨Z3276,Z7528,Z3276,Z3276⟩⟩,⟨⟨(R u16 Z778 16),(R Z4656 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u94 Z1544 94),Z6009,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2636,(R (R Z6928 u52 52) u116 116),Z2636,Z2636⟩,⟨Z3475,Z7784,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3780,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R Z5138 u100 100),Z1016,Z1016⟩,⟨(R u37 Z1882 37),(R (R Z6385 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2938 121),Z7165,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z462,Z4112,Z462,Z462⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5402 u112 112),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2265 108),(R (R Z6676 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3158,Z7317,Z3158,Z3158⟩⟩,⟨⟨(R Z666 u69 69),Z4428,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1395 27),(R Z5716 u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2432 u103 103) u112 112),Z6823,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨(R u120 Z3308 120),(R (R Z7561 u52 52) u116 116),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u1 Z833 1),Z4908,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1571 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2734 101),Z6980,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3563,(R (R Z7838 u52 52) u116 116),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,(R Z4984 u112 112),Z907,Z907⟩,⟨(R u94 Z1636 94),Z6193,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u120 Z2790 120),Z7028,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u72 Z184 72),Z3833,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1095,(R Z5201 u112 112),Z1095,Z1095⟩,⟨(R u121 Z2106 121),Z6535,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R (R Z7211 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z509,Z4212,Z509,Z509⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5479,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),Z6725,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u94 Z3202 94),Z7367,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4528 u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1446,(R Z5845 u112 112),Z1446,Z1446⟩,⟨Z2547,Z6873,Z2547,Z2547⟩,⟨Z3382,(R (R Z7678 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z5057,Z936,Z936⟩,⟨(R Z1735 u38 38),Z6231,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2837 120),Z7054,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z324 u8 8),Z3874,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1140,Z5310,Z1140,Z1140⟩,⟨(R u108 Z2147 108),Z6579,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7255,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z560,(R Z4288 u112 112),Z560,Z560⟩,⟨(R u94 Z1345 94),(R Z5569 u112 112),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2354 u38 38),Z6752,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3258,Z7396,Z3258,Z3258⟩⟩,⟨⟨Z761,(R Z4596 u112 112),Z761,Z761⟩,⟨(R u94 Z1532 94),Z5973,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2589 u116 116),Z6911,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3434,(R (R Z7759 u52 52) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z5092 u100 100),Z989,Z989⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6279 u52 52) u116 116),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u57 Z2924 57),Z7134,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4056,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1187 85),Z5371,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2194 u44 44),(R (R Z6658 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3118 57),(R (R Z7287 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z630,Z4372,Z630,Z630⟩,⟨(R u91 Z1382 91),(R Z5637 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2398,Z6777,Z2398,Z2398⟩,⟨(R Z3288 u56 56),Z7534,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u16 Z784 16),Z4676,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u94 Z1548 94),(R (R Z6013 u52 52) u116 116),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R Z2644 u116 116),Z6947,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3495,Z7788,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,Z5147,Z1029,Z1029⟩,⟨(R u101 Z1898 101),Z6390,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),(R (R Z7169 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z478,Z4132,Z478,Z478⟩,⟨Z1229,Z5415,Z1229,Z1229⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z6684,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,⟨Z3175,Z7334,Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4444 u112 112),Z671,Z671⟩,⟨(R u27 Z1399 27),(R Z5736 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u16 Z2439 16),Z6827,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3321,Z7565,Z3321,Z3321⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4918,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1585 91),Z6129,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6997 u52 52) u116 116),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3569,Z7842,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z918,(R Z5002 u100 100),Z918,Z918⟩,⟨Z1659,Z6197,Z1659,Z1659⟩,⟨Z2806,(R (R Z7032 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3841,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,(R Z5240 u112 112),Z1114,Z1114⟩,⟨Z2122,Z6550,Z2122,Z2122⟩,⟨(R u121 Z2979 121),Z7228,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4227 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5494,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,Z6729,Z2329,Z2329⟩,⟨Z3211,(R (R Z7384 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u94 Z717 94),Z4548,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5852 u112 112),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2560,Z6877,Z2560,Z2560⟩,⟨Z3388,(R (R Z7684 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z954 27),Z5067,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6248,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2850,Z7065,Z2850,Z2850⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3880,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1155,Z5321,Z1155,Z1155⟩,⟨(R u108 Z2155 108),(R (R Z6585 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7262,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z577 16),Z4312,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1353,Z5585,Z1353,Z1353⟩,⟨Z2365,(R (R Z6760 u52 52) u116 116),Z2365,Z2365⟩,⟨Z3263,Z7506,Z3263,Z3263⟩⟩,⟨⟨Z766,Z4616,Z766,Z766⟩,⟨(R u94 Z1536 94),Z5990,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2593 u116 116),Z6915,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3446,(R (R Z7763 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨Z1001,Z5100,Z1001,Z1001⟩,⟨Z1822,Z6364,Z1822,Z1822⟩,⟨(R u121 Z2930 121),(R (R Z7141 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z429,Z4076,Z429,Z429⟩,⟨Z1194,(R Z5381 u100 100),Z1194,Z1194⟩,⟨(R u108 Z2203 108),Z6664,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3137 121),Z7291,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z643,Z4392,Z643,Z643⟩,⟨(R u91 Z1387 91),(R (R Z5665 u100 100) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z6800,Z2406,Z2406⟩,⟨(R u120 Z3292 120),Z7552,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u16 Z793 16),Z4700,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1554 27),Z6020,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2703 37),(R (R Z6955 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3510,(R (R Z7792 u52 52) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3810,Z139,Z139⟩,⟨(R Z1039 u116 116),Z5159,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1969 37),Z6399,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2947 57),Z7178,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,Z4148,Z484,Z484⟩,⟨(R u72 Z1235 72),Z5425,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z2281 37),(R (R Z6692 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3183 u30 30),Z7340,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z676,Z4472,Z676,Z676⟩,⟨(R u27 Z1403 27),Z5752,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2488,Z6845,Z2488,Z2488⟩,⟨Z3341,(R (R Z7648 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4930 u112 112),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1592 91),(R (R Z6155 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2758,Z7003,Z2758,Z2758⟩,⟨Z3575,Z7846,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z5020 u100 100),Z924,Z924⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6217 u52 52) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2824,Z7039,Z2824,Z2824⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3860,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),(R Z5261 u112 112),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2135,(R (R Z6554 u52 52) u116 116),Z2135,Z2135⟩,⟨Z2998,(R (R Z7234 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z544 91),Z4248,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z5506,Z1307,Z1307⟩,⟨Z2336,Z6736,Z2336,Z2336⟩,⟨Z3234,(R (R Z7388 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z727 16),(R (R Z4561 u100 100) u112 112),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u94 Z1483 94),(R (R Z5938 u52 52) u116 116),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2573,Z6881,Z2573,Z2573⟩,⟨Z3412,Z7738,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z970 91),Z5077,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1771,Z6258,Z1771,Z1771⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7086,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3886,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1167,(R Z5333 u112 112),Z1167,Z1167⟩,⟨(R u108 Z2159 108),Z6590,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u108 Z3097 108),(R (R Z7279 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4336,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1368 27),Z5602,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6765,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3268,Z7522,Z3268,Z3268⟩⟩,⟨⟨(R Z772 u80 80),Z4640,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u94 Z1540 94),Z6005,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R Z2616 u52 52),Z6922,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3470,Z7767,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1012 u52 52),(R Z5120 u112 112),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6380,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2934 121),Z7160,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1203,(R Z5397 u112 112),Z1203,Z1203⟩,⟨Z2222,Z6671,Z2222,Z2222⟩,⟨(R u121 Z3144 121),Z7311,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z648,Z4412,Z648,Z648⟩,⟨(R u91 Z1391 91),Z5706,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2424,Z6804,Z2424,Z2424⟩,⟨(R u120 Z3299 120),Z7556,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4728,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1564 27),Z6056,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2714 37),Z6973,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3546,Z7796,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3816,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1073 85),(R Z5175 u112 112),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1973 37),Z6473,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2951 57),(R (R Z7184 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z497,(R Z4164 u112 112),Z497,Z497⟩,⟨(R u72 Z1241 72),Z5442,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z2290 37),(R (R Z6698 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3192,Z7357,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z684 16),(R Z4488 u112 112),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1423 91),(R (R Z5771 u100 100) u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2511,(R (R Z6852 u52 52) u116 116),Z2511,Z2511⟩,⟨Z3355,Z7655,Z3355,Z3355⟩⟩,⟨⟨Z892,Z4949,Z892,Z892⟩,⟨Z1606,Z6168,Z1606,Z1606⟩,⟨(R (R Z2776 u38 38) u56 56),Z7007,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3591,(R (R Z7851 u52 52) u116 116),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36840 ok36840)
