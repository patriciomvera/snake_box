import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s36657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 2751782947) (lf 1080980469271134236) (lf 2751782947) (lf 2751782947)) (node (lf 1728707) (lf 122057804513374) (lf 1728707) (lf 1728707)) (node (lf 13208400238163494748198) (lf 14899511390) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 900812294652502148) (lf 13422362635) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288719399) (lf 9371900854828492554298) (lf 3288719399) (lf 3288719399)) (node (lf 1794243) (lf 7305550239107557474312) (lf 1794243) (lf 1794243)) (node (lf 16980549861) (lf 8117450185926272122912) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 1144039662764933220) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 98417297686540) (lf 1564839) (lf 1564839)) (node (lf 122609976533143) (lf 7305550241306580729868) (lf 122609976533143) (lf 122609976533143)) (lf 16175079617)) (node (node (lf 122606352326799) (lf 123158187999296) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 13289021510) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701911) (lf 108861181181966) (lf 69825498701911) (lf 69825498701911)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (node (lf 1333096279248805926) (lf 1144046257217454108) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 12027736550504451858498) (lf 891820486345408580) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 131956832010408) (lf 114362497499206) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 630578722608611336) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972559) (lf 6936669400828223897608) (lf 14966972559) (lf 14966972559)) (node (lf 2056315) (lf 999902482375884860) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639513) (lf 936825696293617676) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 6493947545257412608012) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 18144022470681) (lf 138552693194836) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 882803943590625306) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 8117288046444081840142) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3440961))) (node (node (node (lf 1543577607) (lf 3424633) (lf 1543577607) (lf 1543577607)) (node (lf 101716705222793) (lf 954849990474891294) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 990900777659367494) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974449) (lf 7674638252865355120666) (lf 1974449) (lf 1974449))) (node (node (lf 14161240211) (lf 1008913530458210348) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 98417297653768) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 882795696045457416) (lf 6107619411) (lf 6107619411)) (node (lf 2072701) (lf 7674737344151785357360) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 139648580960286) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325083) (lf 846775145766289422) (lf 12819325083) (lf 12819325083)) (node (lf 16846151899) (lf 846766899294863372) (lf 16846151899) (lf 16846151899)) (lf 3358995)) (node (node (lf 106113677910169) (lf 16913399932) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 882793495881351200) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 7305793436785970806798) (lf 15101321377) (lf 15101321377)) (lf 3195211))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 7896107278036934131756) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455598217) (lf 5903588682303826657288) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056403) (lf 882795697656070176) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 107214866939962) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1112510063367127048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482325) (lf 7674728314962298044424) (lf 16443482325) (lf 16443482325)) (node (lf 8523833439) (lf 8191345269503022563398) (lf 8523833439) (lf 8523833439))) (node (node (lf 52229017165851) (lf 105564793733166) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 1343539) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839366271999406669852) (lf 7305793435686459179020) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3326241)) (node (node (lf 95119098552483) (lf 6641602571436743295004) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559225) (lf 107764153352260) (lf 12953559225) (lf 12953559225)) (node (lf 8634112179769926238370) (lf 120956614574106) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424599)))) (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 9371909845535072895004) (lf 11745435815) (lf 11745435815)) (node (lf 55531042021381) (lf 1112503468981616688) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108012517094375590) (lf 114361021104176) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (node (lf 4228243471) (lf 1080987069293789256) (lf 4228243471) (lf 4228243471)) (node (lf 14027432133) (lf 87970057289736) (lf 14027432133) (lf 14027432133)) (node (lf 16443547829) (lf 8191246169420499304480) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590831888008332066826) (lf 95667712540696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023591) (lf 1112485874379390988) (lf 2023591) (lf 2023591)) (node (lf 14430150809) (lf 84671790792716) (lf 14430150809) (lf 14430150809)) (lf 139654084690112)) (node (node (lf 105014032031887) (lf 139650862661696) (lf 105014032031887) (lf 105014032031887)) (node (lf 103915996946589) (lf 13960110160) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364451359) (lf 738675010813771790) (lf 69825364451359) (lf 69825364451359)) (lf 3473719))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 7822176178857304195102) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504384708614) (lf 990899682174271556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389435437) (lf 122059750096976) (lf 8389435437) (lf 8389435437))) (node (node (lf 1215997190170861578) (lf 131951864864796) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1369129474381430824) (lf 639585921863368712) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 22549241928) (lf 8117261021547782684680) (lf 22549241928) (lf 22549241928)) (node (lf 8523833435) (lf 999906880422395972) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129505521691) (lf 139648446742556) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 999876089398845452) (lf 12953526441) (lf 12953526441)) (node (lf 6241869851) (lf 7674539165976971395084) (lf 6241869851) (lf 6241869851)) (lf 3178765)) (node (node (lf 53330676293663) (lf 139652339056726) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 990890334647713818) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 882795696448110606) (lf 53332689952801) (lf 53332689952801)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 1135039058096914462) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477224663142137864) (lf 1112511167039520838) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 811091) (lf 8117414153830718210074) (lf 811091) (lf 811091))) (node (node (lf 5838675991) (lf 1144021519279570988) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 846751504722788360) (lf 1532083) (lf 1532083)) (node (lf 14698602707) (lf 999889286357303304) (lf 14698602707) (lf 14698602707)) (node (lf 8389566525) (lf 8191345257408394657840) (lf 8389566525) (lf 8389566525))) (node (node (lf 121506840682637) (lf 16107503656) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 891811142040076302) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 990882087370981388) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 864779649745649816) (lf 7084261376612771282968) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738221944865) (lf 1112497970349654048) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101305041) (lf 7674737325460087685134) (lf 15101305041) (lf 15101305041)) (lf 3211601))) (node (node (node (lf 9740205143286557491204) (lf 13087506460) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879686309) (lf 900814491527741484) (lf 11879686309) (lf 11879686309)) (node (lf 1712329) (lf 7231754255613330292744) (lf 1712329) (lf 1712329)) (node (lf 1728691) (lf 999889287967916064) (lf 1728691) (lf 1728691))) (node (node (lf 1261038684137005078) (lf 1026937276360065108) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 516153) (lf 1112467182681440268) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 8117459179931387346952) (lf 1761367) (lf 1761367)) (lf 17114816735)) (node (node (lf 52229017165839) (lf 138550143057966) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714830349899919687724) (lf 11811577904) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 139103053717709) (lf 7674737324360576057356) (lf 139103053717709) (lf 139103053717709)) (lf 3408169)) (node (node (lf 95119098552453) (lf 8412490002516081475612) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115288670369) (lf 108863664980038) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603345245797105732) (lf 103364830920736) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 9371954881531346681884) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 882808885621522483) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175128745) (lf 108864268189756) (lf 16175128745) (lf 16175128745))) (node (node (lf 9887652997285959254020) (lf 15302418532) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702671) (lf 1144046260975550548) (lf 11879702671) (lf 11879702671)) (node (lf 13758931085) (lf 107761266884616) (lf 13758931085) (lf 13758931085)) (node (lf 974951) (lf 882802294994272304) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 92369446043676) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 882803942651101196) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 103363488743436) (lf 14295834777) (lf 14295834777)) (lf 3227907)) (node (node (lf 122608365592719) (lf 16107765832) (lf 122608365592719) (lf 122608365592719)) (node (lf 7084401006900703232156) (lf 14765416540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610245099679) (lf 7674539167076483022862) (lf 122610245099679) (lf 122610245099679)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 11879653543) (lf 7379472335485979164702) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 999906877402497092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 200119438573612) (lf 792723704705843226) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 113261375774854) (lf 878296495940796446) (lf 113261375774854) (lf 113261375774854)) (node (lf 864788446912544936) (lf 9127780360) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1008921229322191048) (lf 6936696422425988169736) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980599019) (lf 990906278237405264) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537319477261) (lf 102265185058846) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 12013649934) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 6493974566855176880140) (lf 6107586587) (lf 6107586587)) (lf 3293453)) (node (node (lf 53330676293657) (lf 15033368672) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 792721498770374688) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401323032608) (lf 999889286759956494) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 15772115117) (lf 1080980470076440616) (lf 15772115117) (lf 15772115117)) (node (lf 14027399367) (lf 1112510068198965328) (lf 14027399367) (lf 14027399367)) (node (lf 2007267) (lf 8191237158922709663770) (lf 2007267) (lf 2007267))) (node (node (lf 10268893319) (lf 878304193998700596) (lf 10268893319) (lf 10268893319)) (node (lf 11363716799950966136882) (lf 891787500996575240) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995625029) (lf 7674638242969750470664) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598973) (lf 8191345264005464424508) (lf 16980598973) (lf 16980598973))) (node (node (lf 990879889489084556) (lf 105564659515436) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064504349) (lf 999897533097164814) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605909) (lf 7305703363693911605260) (lf 68725718605909) (lf 68725718605909)) (lf 3244315)) (node (node (lf 1008911880453079192) (lf 8264852999531353325596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11806208975238511067168) (lf 990879885126164512) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101206689) (lf 8191345238716696985614) (lf 15101206689) (lf 15101206689)) (lf 3342673))) (node (node (node (lf 110511187370119) (lf 11543273516) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611185293) (lf 9371909854331165917228) (lf 11611185293) (lf 11611185293)) (node (lf 181425458921482) (lf 8190984947447971807240) (lf 181425458921482) (lf 181425458921482)) (node (lf 8121131109) (lf 7674638256163890004000) (lf 8121131109) (lf 8121131109))) (node (node (lf 88520954929289) (lf 131956428505099) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 16577036300) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248573974) (lf 8191345235418162102280) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114833137)) (node (node (lf 86441664369572614550798358) (lf 105565599039546) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557187765) (lf 12616958003) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265136760400524181660) (lf 8191291194421656813580) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3408175)) (node (node (lf 125906229436549) (lf 9371720694350722990108) (lf 125906229436549) (lf 125906229436549)) (node (lf 7121298999747529801888) (lf 114361223118928) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16443547845) (lf 120957017227296) (lf 16443547845) (lf 16443547845)) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 9298185919634883772444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 891816092325429308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131956832239816) (lf 108864805060676) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 112160656171140) (lf 1966275) (lf 112160656171140) (lf 112160656171140)) (node (lf 12819226767) (lf 139654083887224) (lf 12819226767) (lf 12819226767)) (node (lf 14966989007) (lf 122054918258696) (lf 14966989007) (lf 14966989007)) (node (lf 2023639) (lf 999895885306118192) (lf 2023639) (lf 2023639))) (node (node (lf 837756402579759250) (lf 102265050841116) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543129) (lf 891789700019830796) (lf 4362543129) (lf 4362543129)) (node (lf 123159665344664) (lf 120955675049996) (lf 123159665344664) (lf 123159665344664)) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 123159530176596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298010295745849426076) (lf 90170288660506) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8265145767599913156766) (lf 6936696425724523053070) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277117))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (node (lf 11879653541) (lf 9371720695450234617886) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 936857582130823238) (lf 1646665) (lf 1646665)) (node (lf 24562679854) (lf 990882088310505498) (lf 24562679854) (lf 24562679854))) (node (node (lf 5570256915) (lf 1135014319085289502) (lf 5570256915) (lf 5570256915)) (node (lf 1080969475564880040) (lf 720650710592782344) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080987069898653896) (lf 8117288043145546956808) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114816731) (lf 7305793455477668479024) (lf 17114816731) (lf 17114816731))) (node (node (lf 10478164998020239958042) (lf 123155906297886) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819341499) (lf 806232303759261710) (lf 12819341499) (lf 12819341499)) (node (lf 14832853203) (lf 7674566187574735667212) (lf 14832853203) (lf 14832853203)) (lf 3244303)) (node (node (lf 10625756967207516225560) (lf 15301804132) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325103) (lf 846764698862321696) (lf 12819325103) (lf 12819325103)) (node (lf 15101321425) (lf 8117360104038119899150) (lf 15101321425) (lf 15101321425)) (lf 3424585))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 128655344124076) (lf 6862999537914772619308) (lf 128655344124076) (lf 128655344124076)) (node (lf 13490512009) (lf 1112511168515915868) (lf 13490512009) (lf 13490512009)) (node (lf 2023651) (lf 8191291202118238208026) (lf 2023651) (lf 2023651))) (node (node (lf 10671546503) (lf 1144021519816441908) (lf 10671546503) (lf 10671546503)) (node (lf 134702859493557) (lf 936823497270362120) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832804051) (lf 7305757404690416893960) (lf 14832804051) (lf 14832804051)) (node (lf 16980353213) (lf 8117504248913009967172) (lf 16980353213) (lf 16980353213))) (node (node (lf 990895282853224588) (lf 125355869110316) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221977629) (lf 16577151002) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767837) (lf 7231970430594467725324) (lf 53332555767837) (lf 53332555767837)) (lf 3440927)) (node (node (lf 1351843) (lf 6346436651858344083484) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 98418103189552) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806307) (lf 103364428267546) (lf 6778806307) (lf 6778806307)) (lf 3473749))) (node (node (node (lf 900803497552822404) (lf 13087703092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511117) (lf 131952939040812) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925325) (lf 738668413341253640) (lf 1925325) (lf 1925325)) (node (lf 8389566549) (lf 7305757417884556427296) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780617) (lf 1135030264486920288) (lf 10805780617) (lf 10805780617)) (node (lf 2023609) (lf 806232303625043980) (lf 2023609) (lf 2023609)) (node (lf 14967038151) (lf 738668413609689100) (lf 14967038151) (lf 14967038151)) (lf 17114603713)) (node (node (lf 122606352326811) (lf 16107651130) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665309) (lf 13154803780) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976408625308) (lf 11007016974) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326257)) (node (node (lf 8412526037914533249156) (lf 8412553052910864777244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 120958292885596) (lf 680003) (lf 680003)) (node (lf 1099004218327990436) (lf 13154680900) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211615))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 3154452519) (lf 954848890963263516) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 135804585541726) (lf 1859779) (lf 1859779)) (node (lf 15504007367) (lf 103365904662576) (lf 15504007367) (lf 15504007367))) (node (node (lf 106507) (lf 13423370312) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 131953878564922) (lf 4228259887) (lf 4228259887)) (node (lf 1925315) (lf 8117206978352254140424) (lf 1925315) (lf 1925315)) (node (lf 16980549845) (lf 8191237162221244547104) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 1135033563021803622) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564823) (lf 90169349693452) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 7674485122781442850828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139654890127584)) (node (node (lf 122608365609119) (lf 126456722931776) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 13288529990) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690001951) (lf 114358739402766) (lf 53332690001951) (lf 53332690001951)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 1134992876326813724) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12027664485213765386246) (lf 1112497972765573188) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131956697792680) (lf 120959567364166) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 25840603750407) (lf 878304192119652376) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416605737) (lf 1112466082901360648) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 7231817306008113594376) (lf 1712209) (lf 1712209)) (node (lf 8523849851) (lf 891820489365307460) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 16107405340) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1112503466565697548) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 6936669403027247153164) (lf 6376104027) (lf 6376104027)) (lf 3227913)) (node (node (lf 35736342749213) (lf 123159664394326) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 1112496870435356698) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 8191075022739054264334) (lf 1843297) (lf 1843297)) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 12416589993) (lf 9298113863140357341214) (lf 12416589993) (lf 12416589993)) (node (lf 1477224663142154308) (lf 999907975236206643) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16174948529) (lf 8117360110635189665818) (lf 16174948529) (lf 16174948529))) (node (node (lf 945853788618670227) (lf 131952938606636) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417827) (lf 806241099449761800) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 891802895300214792) (lf 14430150867) (lf 14430150867)) (node (lf 8389615709) (lf 8117459201921619902512) (lf 8389615709) (lf 8389615709))) (node (node (lf 121506572230797) (lf 102265856147496) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845856923) (lf 882803942785318926) (lf 16845856923) (lf 16845856923)) (node (lf 14967070875) (lf 882795696313892876) (lf 14967070875) (lf 14967070875)) (lf 3391763)) (node (node (lf 123708011454623) (lf 17047617662) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 1112496870838009888) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 7674728318260832927758) (lf 15101305041) (lf 15101305041)) (lf 3293515))) (node (node (node (lf 40134925950983) (lf 107214463729675) (lf 40134925950983) (lf 40134925950983)) (node (lf 4094042157) (lf 8265042159511796252716) (lf 4094042157) (lf 4094042157)) (node (lf 1646789) (lf 738667313829609480) (lf 1646789) (lf 1646789)) (node (lf 2056371) (lf 891802896910827552) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768329) (lf 1135014320964337722) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098981675520925874) (lf 999873890375589896) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443416773) (lf 8117450172732132589576) (lf 16443416773) (lf 16443416773)) (lf 8523833407)) (node (node (lf 18144022421519) (lf 109962840309806) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 1466532) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839492374438441861148) (lf 7674728317161321299980) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3391779)) (node (node (lf 99517145063587) (lf 6862963500321660567580) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557105825) (lf 107763146350660) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 122056126218266) (lf 1876069) (lf 1876069)) (lf 3473751)))) (node (node (node (node (lf 155655) (lf 3375461) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 8412724189696705167388) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910847266882) (lf 999895880608145456) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175128805) (lf 120958090969136) (lf 16175128805) (lf 16175128805))) (node (node (lf 1206980094170578948) (lf 15033171979) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142112670088899641358) (lf 1080989269122383956) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832771277) (lf 11006967816) (lf 14832771277) (lf 14832771277)) (node (lf 16443416757) (lf 8191291205416773091360) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957989897477251082) (lf 123155503644696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023575) (lf 846753699786547212) (lf 2023575) (lf 2023575)) (node (lf 15101255833) (lf 87970325725196) (lf 15101255833) (lf 15101255833)) (lf 138554573062336)) (node (node (lf 122606218076303) (lf 116561655005256) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971885) (lf 13959618640) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418591) (lf 6493947546356924235790) (lf 69825364418591) (lf 69825364418591)) (lf 3506487))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 1080956280149180446) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 1112510067393658948) (lf 127008023060679) (lf 127008023060679)) (node (lf 24428642404) (lf 122060555403356) (lf 24428642404) (lf 24428642404))) (node (node (lf 113811198828687) (lf 107212853674012) (lf 113811198828687) (lf 113811198828687)) (node (lf 1369129474381414440) (lf 1112467182413004808) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 22549364817) (lf 8191047997842755108872) (lf 22549364817) (lf 22549364817)) (node (lf 8523833403) (lf 936857585150722118) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537051025421) (lf 92369580261406) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 999897532962947084) (lf 12953526425) (lf 12953526425)) (node (lf 6376087635) (lf 8117261023746805940236) (lf 6376087635) (lf 6376087635)) (lf 3195149)) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 1112510064575086618) (lf 4228243487) (lf 4228243487)) (node (lf 53332555735073) (lf 891802895702867982) (lf 53332555735073) (lf 53332555735073)) (lf 3227973))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 12550791341) (lf 7822257249148155150376) (lf 12550791341) (lf 12550791341)) (node (lf 13490512069) (lf 990906273405468723) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 7305793443383040573466) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 954870335063883822) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 882803942382665736) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 6936768480020026228744) (lf 14430134419) (lf 14430134419)) (node (lf 8389369917) (lf 7305793462074738245692) (lf 8389369917) (lf 8389369917))) (node (node (lf 121508719763613) (lf 138549740404776) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 891790799531458574) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817045) (lf 999889286625738764) (lf 53332555817045) (lf 53332555817045)) (lf 3522841)) (node (node (lf 1008894837821505688) (lf 7379472332187444281368) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11806208975238779568176) (lf 936836688792412192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709890896033) (lf 8117459183229922230286) (lf 123709890896033) (lf 123709890896033)) (lf 3244369))) (node (node (node (lf 9740205152082650513412) (lf 10603749406) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12685025453) (lf 8265096202707324796972) (lf 12685025453) (lf 12685025453)) (node (lf 14027399305) (lf 7305541231908302716936) (lf 14027399305) (lf 14027399305)) (node (lf 9224480056518695862450) (lf 6936768493214165762080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1261038683667218440) (lf 1035944475614822484) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 466983) (lf 9395658764) (lf 466983) (lf 466983)) (node (lf 52232641470535) (lf 8191246156226359771144) (lf 52232641470535) (lf 52232641470535)) (lf 17114816703)) (node (node (lf 17044242358287) (lf 105565196386356) (lf 17044242358287) (lf 17044242358287)) (node (lf 95509714830349899919622172) (lf 12013928496) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 121510330736797) (lf 8117459182130410602508) (lf 121510330736797) (lf 121510330736797)) (lf 3457321)) (node (node (lf 125906229469349) (lf 1080958479038251036) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953526449) (lf 108862657978438) (lf 12953526449) (lf 12953526449)) (node (lf 15369789637) (lf 107762877497376) (lf 15369789637) (lf 15369789637)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 8486529180390187106332) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 882808893070671932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175112393) (lf 114361826410556) (lf 16175112393) (lf 16175112393))) (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 1135023662652391508) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738445) (lf 108860778528776) (lf 14832738445) (lf 14832738445)) (node (lf 974935) (lf 891809494249029680) (lf 974935) (lf 974935))) (node (node (lf 102814874558611) (lf 94568469331996) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639449) (lf 1112496869495832588) (lf 3825639449) (lf 3825639449)) (node (lf 15101141145) (lf 107761535320076) (lf 15101141145) (lf 15101141145)) (lf 3252619)) (node (node (lf 7010483411371519295630) (lf 13422755912) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697964) (lf 14764925020) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699579599) (lf 8117261024846317568014) (lf 140202699579599) (lf 140202699579599)) (lf 3440955))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 7895981169550786134046) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 1112511166905303108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 200119438573612) (lf 882795697253416986) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 113261375897743) (lf 878297595452440606) (lf 113261375897743) (lf 113261375897743)) (node (lf 8855301943827497320616) (lf 16577003528) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080978823360118984) (lf 7231844327605877866504) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980599003) (lf 999913477492162640) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521677) (lf 105563719991326) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751533025091634) (lf 9530433550) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8255135771) (lf 6936696424625011425292) (lf 8255135771) (lf 8255135771)) (lf 3326221)) (node (node (lf 10625612834976808796184) (lf 138553498501216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575599) (lf 806241101060374560) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 7231916388498450808846) (lf 15101321437) (lf 15101321437)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 15772115119) (lf 1134999473396580392) (lf 15772115119) (lf 15772115119)) (node (lf 14027399367) (lf 999913478498795600) (lf 14027399367) (lf 14027399367)) (node (lf 2007251) (lf 7674737332057157451802) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 1008913530995081268) (lf 14429659287) (lf 14429659287)) (node (lf 11363716799950966136882) (lf 1112497968739041288) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327672045637) (lf 8117360100739585015816) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067049149) (lf 7674737355146901635140) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990895282853224602) (lf 109962706092076) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860085) (lf 10335182874) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294557) (lf 7674638245168773726220) (lf 51133398294557) (lf 51133398294557)) (lf 3277083)) (node (node (lf 1008911880453062808) (lf 8412426952121298173980) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11806208974138999439392) (lf 1112510064977739808) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1843361) (lf 87971265249306) (lf 1843361) (lf 1843361)) (lf 3375445))) (node (node (node (lf 110511187370117) (lf 13087637548) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992653) (lf 1080987067414741036) (lf 12684992653) (lf 12684992653)) (node (lf 1695949) (lf 78074452492296) (lf 1695949) (lf 1695949)) (node (lf 8121131093) (lf 8117360113933724549152) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 131956428505155) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 693631311851765772) (lf 1564857) (lf 1564857)) (node (lf 14967038163) (lf 78074720927756) (lf 14967038163) (lf 14967038163)) (lf 17114833089)) (node (node (lf 88521357615255) (lf 116560715481146) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187741) (lf 12617932860) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811344028) (lf 8191345237617185357836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178801)) (node (node (lf 6641602578041397330052) (lf 8412499009715336232988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 114360216117328) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 122056528871456) (lf 16443547813) (lf 16443547813)) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9371972895929856196636) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 891816088298897468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131956832239784) (lf 114362363281476) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 112161729912964) (lf 983107) (lf 112161729912964) (lf 112161729912964)) (node (lf 855780697969049742) (lf 1144052859924365436) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 5903651732698609958920) (lf 14027448463) (lf 14027448463)) (node (lf 206716307161204) (lf 882808892064038972) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 981871590655615122) (lf 109961632350236) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120705081) (lf 1112497969007476748) (lf 8120705081) (lf 8120705081)) (node (lf 117661972889752) (lf 122055186694156) (lf 117661972889752) (lf 117661972889752)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 125358553464916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808193998979228) (lf 98417297801242) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161194654) (lf 7231844330904412749838) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309885))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 7379562407478526738462) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 1112503470458011718) (lf 44535120453701) (lf 44535120453701)) (node (lf 24562876462) (lf 999889287565262874) (lf 24562876462) (lf 24562876462))) (node (node (lf 10109185075051814371347) (lf 1026927928699289640) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1080969475564863656) (lf 806232303356608520) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5839167571) (lf 8191075019440519381000) (lf 5839167571) (lf 5839167571)) (node (lf 17114816699) (lf 7674728336952530599984) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521223397517) (lf 16107421726) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559963) (lf 1112477078420455438) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846135515) (lf 8117288045344570212364) (lf 16846135515) (lf 16846135515)) (lf 3260687)) (node (node (lf 10625756967207516209176) (lf 138553766936676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 1112492472791433248) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 8191147080333092323342) (lf 1843423) (lf 1843423)) (lf 3457353))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 128655344107682) (lf 7379508371979579588652) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490512009) (lf 5239505895649074839560) (lf 13490512009) (lf 13490512009)) (node (lf 2023635) (lf 8191345245313766752282) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 954870335869190202) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025317) (lf 1112503466297262088) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 8117414143935113560072) (lf 14295916741) (lf 14295916741)) (node (lf 139104664395965) (lf 8191291225207982391364) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1302559) (lf 16107536428) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 10737836064) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 7305757406889440149516) (lf 68725987057693) (lf 68725987057693)) (lf 3178785)) (node (node (lf 15235063971) (lf 8412471988117571960860) (lf 15235063971) (lf 15235063971)) (node (lf 12953575601) (lf 103366106841148) (lf 12953575601) (lf 12953575601)) (node (lf 6913024035) (lf 107762474844186) (lf 6913024035) (lf 6913024035)) (lf 3490133))) (node (node (node (lf 900812293645844612) (lf 13087752250) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915460010125) (lf 1080980471284400186) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695939) (lf 6493893499862860808200) (lf 1695939) (lf 1695939)) (node (lf 8389566517) (lf 8117414157129253093408) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1144037463741677664) (lf 12416458905) (lf 12416458905)) (node (lf 1564851) (lf 720652914179440652) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 6493893502061884063756) (lf 14967038103) (lf 14967038103)) (lf 16980517089)) (node (node (lf 88521357582479) (lf 12483231802) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 13154312260) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 96766553096206) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 8412526040113556504708) (lf 1080966175619760156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 811075) (lf 120957285883996) (lf 811075) (lf 811075)) (node (lf 1892455) (lf 13288898630) (lf 1892455) (lf 1892455)) (lf 3293535))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 9298113862040845713436) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 882803945067020336) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 107763951239216) (lf 15504007335) (lf 15504007335))) (node (node (lf 122891) (lf 14227767363) (lf 122891) (lf 122891)) (node (lf 3288719375) (lf 1135039059975962682) (lf 3288719375) (lf 3288719375)) (node (lf 1925339) (lf 8190993954647226564616) (lf 1925339) (lf 1925339)) (node (lf 16980549813) (lf 7674737335355692335136) (lf 16980549813) (lf 16980549813))) (node (node (lf 50029859676187) (lf 138551552344184) (lf 50029859676187) (lf 50029859676187)) (node (lf 2023615) (lf 792710503654096908) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 8117206980551277395980) (lf 15101255893) (lf 15101255893)) (lf 139654890127552)) (node (node (lf 87421577519247) (lf 16107700288) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 16577511494) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701855) (lf 120955809267726) (lf 69825498701855) (lf 69825498701855)) (lf 3408183))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145800) (lf 9372080982320913285148) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12027736542807803314182) (lf 936856486645727300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925347) (lf 122059079008326) (lf 1925347) (lf 1925347))) (node (node (lf 1215988393071165446) (lf 878296495806578716) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1369121227842879528) (lf 639585917299965960) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 184724396580936) (lf 7305604282303086018568) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389615707) (lf 936856485639094340) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143888236557) (lf 10469965852) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622761) (lf 990890333708189708) (lf 12416622761) (lf 12416622761)) (node (lf 6241869907) (lf 7231817308207136849932) (lf 6241869907) (lf 6241869907)) (lf 3260681)) (node (node (lf 53328528793629) (lf 125358687682646) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523358271) (lf 891811142845382682) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051153) (lf 792723703900536846) (lf 53332690051153) (lf 53332690051153)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 11879653513) (lf 1080987066475216926) (lf 11879653513) (lf 11879653513)) (node (lf 1477220814650114056) (lf 999907980940656710) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16174948529) (lf 8191147086930162090010) (lf 16174948529) (lf 16174948529))) (node (node (lf 1677910035) (lf 107213927415852) (lf 1677910035) (lf 1677910035)) (node (lf 417811) (lf 1112485874110955528) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 936838891574001672) (lf 14698586323) (lf 14698586323)) (node (lf 8389615677) (lf 8191246178216592326704) (lf 8389615677) (lf 8389615677))) (node (node (lf 121508719730843) (lf 109962437656616) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 1112496869630050318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 891802895568650252) (lf 14698569883) (lf 14698569883)) (lf 3490067)) (node (node (lf 106113677893785) (lf 16912449656) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 891800691847618592) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 8117450176030667472910) (lf 1843421) (lf 1843421)) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 13087473688) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702989) (lf 8412616112101741101100) (lf 3288702989) (lf 3288702989)) (node (lf 13490495625) (lf 6493884492663606050824) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 936838893184614432) (lf 1859795) (lf 1859795))) (node (node (lf 31338296188937) (lf 1008916274136809483) (lf 31338296188937) (lf 31338296188937)) (node (lf 1098979476296319140) (lf 999897532694511624) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134705007206597) (lf 8191237149027105013768) (lf 134705007206597) (lf 134705007206597)) (lf 8523604031)) (node (node (lf 52229017165847) (lf 16107552814) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570745373) (lf 1343607) (lf 68723570745373) (lf 68723570745373)) (node (lf 12839492372788973043740) (lf 8117450174931155845132) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3457315)) (node (node (lf 125906229436579) (lf 7822194192156302082076) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953559217) (lf 135802840711236) (lf 12953559217) (lf 12953559217)) (node (lf 6778806341) (lf 11007164448) (lf 6778806341) (lf 6778806341)) (lf 3490135)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 1080987066340999196) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 999895882286219312) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023721) (lf 122057602613296) (lf 15504023721) (lf 15504023721))) (node (node (lf 1206988890263601156) (lf 15033172035) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702695) (lf 131955623395412) (lf 11879702695) (lf 11879702695)) (node (lf 14027432077) (lf 96766150443016) (lf 14027432077) (lf 14027432077)) (node (lf 991351) (lf 8191345248612301635616) (lf 991351) (lf 991351))) (node (node (lf 85232590957988797898440714) (lf 16107372568) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 846775145632071692) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 11007000588) (lf 14430052505) (lf 14430052505)) (lf 3162371)) (node (node (lf 122608365592731) (lf 123158724870216) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905971869) (lf 16577593424) (lf 139100905971869) (lf 139100905971869)) (node (lf 12913153249393756520478) (lf 7231817309306648477710) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3522871))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 11342766245) (lf 756691606870229022) (lf 11342766245) (lf 11342766245)) (node (lf 127008023109831) (lf 999906875724562483) (lf 127008023109831) (lf 127008023109831)) (node (lf 24428445740) (lf 6936696432321592819738) (lf 24428445740) (lf 24428445740))) (node (node (lf 95668115988614) (lf 1134992876326060043) (lf 95668115988614) (lf 95668115988614)) (node (lf 106114751783081) (lf 9127223304) (lf 106114751783081) (lf 106114751783081)) (node (lf 184724396580936) (lf 738678308946051080) (lf 184724396580936) (lf 184724396580936)) (node (lf 13946306041455445753914) (lf 990900780679266374) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 51129237069837) (lf 94568603549726) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 1112511163147206668) (lf 12416524441) (lf 12416524441)) (node (lf 8255168603) (lf 8191048000041778364428) (lf 8255168603) (lf 8255168603)) (lf 3244301)) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341871) (lf 999897533902471194) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348640) (lf 936838891976654862) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260741))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 15772016813) (lf 1080966176425066536) (lf 15772016813) (lf 15772016813)) (node (lf 13490512069) (lf 990906279244038224) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 7674728324857902694426) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 1008913530592428078) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 891787497708085256) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 7231916385199915925512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020088513050675216444) (lf 8117450201319434911804) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 121508719730829) (lf 98967589650476) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 1112497969141694478) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 6936768482219049484300) (lf 68725987057755) (lf 68725987057755)) (lf 3162395)) (node (node (lf 8265006124671624773784) (lf 6346391615862070296604) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806208975238779568160) (lf 936847139521822752) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101304993) (lf 8191246159524894654478) (lf 15101304993) (lf 15101304993)) (lf 3260753))) (node (node (node (lf 9740205152083657170950) (lf 13087522846) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879686285) (lf 9298113870836938735660) (lf 11879686285) (lf 11879686285)) (node (lf 14027399305) (lf 7674476113383164837896) (lf 14027399305) (lf 14027399305)) (node (lf 2007157) (lf 7231916398394055458848) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598984) (lf 1135024766928781398) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466967) (lf 12013633548) (lf 466967) (lf 466967)) (node (lf 52232641372183) (lf 8117504215927661133832) (lf 52232641372183) (lf 52232641372183)) (lf 17114587327)) (node (node (lf 52228882915343) (lf 16107601972) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 11812134960) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103053717661) (lf 8191246158425383026700) (lf 139103053717661) (lf 139103053717661)) (lf 3506473)) (node (node (lf 99517413499013) (lf 774704905868115996) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953526433) (lf 135802974928966) (lf 12953526433) (lf 12953526433)) (node (lf 15369789605) (lf 108862389141536) (lf 15369789605) (lf 15369789605)) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 1080989265364287516) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 882808889044140092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175112361) (lf 120958896275516) (lf 16175112361) (lf 16175112361))) (node (node (lf 112711552966797) (lf 1966091) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015240155279) (lf 9372081013107238862932) (lf 105015240155279) (lf 105015240155279)) (node (lf 990906280989720716) (lf 114358336749576) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2089207) (lf 936845490522816560) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776339) (lf 95667980976156) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 891789696731340812) (lf 8120639541) (lf 8120639541)) (node (lf 123159665344712) (lf 108861046964236) (lf 123159665344712) (lf 123159665344712)) (lf 3326211)) (node (node (lf 8191075032088930599054) (lf 138551887888456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697948) (lf 16577691740) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699579551) (lf 738678309348704270) (lf 140202699579551) (lf 140202699579551)) (lf 3522875))) (node (node (node (lf 13221568645) (lf 3473779) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222821) (lf 8264916051025648255006) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 936857579513495603) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523669551) (lf 891802896508174362) (lf 8523669551) (lf 8523669551))) (node (node (lf 927837191354310790) (lf 1035935127282958366) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1080961229026328744) (lf 693629112828510216) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080987069898670284) (lf 7305631303900850290696) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16980598971) (lf 999920074561929308) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384602653) (lf 109961766567966) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 16577052686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 7231844329804901122060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162383)) (node (node (lf 10625756950164884652056) (lf 139653010145376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575583) (lf 792721503333777440) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212113) (lf 7305703364793423233038) (lf 123710025212113) (lf 123710025212113)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 102266259734690) (lf 1144006672785539112) (lf 102266259734690) (lf 102266259734690)) (node (lf 114912455614601) (lf 999920069864292403) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007219) (lf 8191246166121964421146) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 1026927929504596020) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460663054386) (lf 936823494652878856) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 12544308438262509879364) (lf 8191147077034557440008) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549853) (lf 8117459212916736180292) (lf 16980549853) (lf 16980549853))) (node (node (lf 8117414157133615939724) (lf 116559775957036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 12013748250) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605853) (lf 8117360102938608271372) (lf 68725718605853) (lf 68725718605853)) (lf 3326235)) (node (node (lf 1306097771362959395) (lf 9297870667660967264284) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 106115691421857) (lf 999887084515123232) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101206689) (lf 11007115290) (lf 15101206689) (lf 15101206689)) (lf 3391829))) (node (node (node (lf 110512261243017) (lf 11677491246) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511141) (lf 9298167914032467279916) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679555) (lf 5682236760618164142088) (lf 1679555) (lf 1679555)) (node (lf 8121131061) (lf 8191147090228696973344) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893321) (lf 123153356161035) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 806229005090111500) (lf 1515687) (lf 1515687)) (node (lf 14430134471) (lf 5682236762817187397644) (lf 14430134471) (lf 14430134471)) (lf 17114734817)) (node (node (lf 88521357615247) (lf 123157785346106) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 12617441340) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811278492) (lf 84671925010446) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3211569)) (node (node (lf 8412526040113757855906) (lf 7822257242551085383708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 135803646017616) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 11812503600) (lf 15369543845) (lf 15369543845)) (lf 3342685)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 131951865298972) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 891820483057057843) (lf 1630279) (lf 1630279)) (node (lf 1080990369708572840) (lf 120959433146436) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 112161730035853) (lf 1597560) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450033) (lf 630578718045208584) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 738675010411118600) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583224) (lf 891816091318796348) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 981886983952629915) (lf 116558702215196) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825541145) (lf 936825693676134412) (lf 3825541145) (lf 3825541145)) (node (lf 123159665246360) (lf 5903651734897633214476) (lf 123159665246360) (lf 123159665246360)) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 16107864148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 135800693145626) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 7305631307199385174030) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 1080969474288910366) (lf 12416524453) (lf 12416524453)) (node (lf 40136939708425) (lf 990900775847247923) (lf 40136939708425) (lf 40136939708425)) (node (lf 201219084435502) (lf 7231916395095520575514) (lf 201219084435502) (lf 201219084435502))) (node (node (lf 10403111059) (lf 954870334929666092) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 720650715156185096) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 792723703497883656) (lf 6107603027) (lf 6107603027)) (node (lf 16846119099) (lf 8117450194722365145136) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638235) (lf 10604183582) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107355) (lf 98417297702926) (lf 12685107355) (lf 12685107355)) (node (lf 14832853147) (lf 8191075021639542636556) (lf 14832853147) (lf 14832853147)) (lf 3293455)) (node (node (lf 88521357631641) (lf 16108011622) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325179) (lf 882793492458659872) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 7231970431693979353102) (lf 15101321377) (lf 15101321377)) (lf 3490121))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 128655344124066) (lf 9297969755648862617644) (lf 128655344124066) (lf 128655344124066)) (node (lf 14027399365) (lf 76974940848136) (lf 14027399365) (lf 14027399365)) (node (lf 2023603) (lf 792723705108496416) (lf 2023603) (lf 2023603))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 14429642887) (lf 14429642887)) (node (lf 134702859460773) (lf 990866690986631176) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785989) (lf 8191201120230085984264) (lf 121510330785989) (lf 121510330785989)) (node (lf 1139548161054572732) (lf 8191345268403510935620) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18144022454287) (lf 11543707692) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311901) (lf 12013797408) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 8117414146134136815628) (lf 68725718556701) (lf 68725718556701)) (lf 3211553)) (node (node (lf 1368227) (lf 1080956280014962716) (lf 1368227) (lf 1368227)) (node (lf 12953575585) (lf 135802303840316) (lf 12953575585) (lf 12953575585)) (node (lf 15504023779) (lf 108861986488346) (lf 15504023779) (lf 15504023779)) (lf 3359063))) (node (node (node (lf 7379454317793297612932) (lf 12885450816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 846773498580074636) (lf 954865383637680186) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794255) (lf 6936615357632695353352) (lf 1794255) (lf 1794255)) (node (lf 7852564565) (lf 7305793446681575456800) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393353) (lf 125357412778084) (lf 12416393353) (lf 12416393353)) (node (lf 1466535) (lf 1112477078286237708) (lf 1466535) (lf 1466535)) (node (lf 14430036119) (lf 6936615359831718608908) (lf 14430036119) (lf 14430036119)) (lf 16980517057)) (node (node (lf 122606352326807) (lf 138550948364346) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399599773) (lf 16577495108) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701915) (lf 103363622961166) (lf 69825498701915) (lf 69825498701915)) (lf 3391797)) (node (node (lf 8412526040113757855876) (lf 9297996768450533867548) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 135804451323996) (lf 1614019) (lf 1614019)) (node (lf 6913024071) (lf 13959987280) (lf 6913024071) (lf 6913024071)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 8265105201110486532124) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 891811144321777712) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 108863462883376) (lf 15503777959) (lf 15503777959))) (node (node (lf 221195) (lf 14228676692) (lf 221195) (lf 221195)) (node (lf 3154436111) (lf 1144046259230720058) (lf 3154436111) (lf 3154436111)) (node (lf 1053962173398220994) (lf 84671522357256) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16443547861) (lf 8117459193125526880288) (lf 16443547861) (lf 16443547861))) (node (node (lf 85231410240267290920763402) (lf 139651063988344) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1368215) (lf 806241099718197260) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 8190993956846249820172) (lf 14430150857) (lf 14430150857)) (lf 139654889996480)) (node (node (lf 122606218076311) (lf 138551351017536) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 13959299123) (lf 106115557073053) (lf 106115557073053)) (node (lf 52232909938719) (lf 122055320911886) (lf 52232909938719) (lf 52232909938719)) (lf 3424567))) (node (node (node (lf 873787397950718084) (lf 3211631) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1333096279248805896) (lf 7084306415907579953182) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 98531217821732469624815622) (lf 1112503470323793988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056427) (lf 120960238452816) (lf 2056427) (lf 2056427))) (node (node (lf 1215997189164187654) (lf 878300893853155356) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1369129474381430828) (lf 806222407751811080) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184724396580936) (lf 7674539163777948139528) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389615675) (lf 990899681167638596) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477275) (lf 138548935098396) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622745) (lf 1112510063635562508) (lf 12416622745) (lf 12416622745)) (node (lf 8255152219) (lf 7305604284502109274124) (lf 8255152219) (lf 8255152219)) (lf 3326217)) (node (node (lf 53328528793625) (lf 16107880534) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 936847139119169562) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051105) (lf 846766899429081102) (lf 53332690051105) (lf 53332690051105)) (lf 3178821))) (node (node (node (lf 1543626759) (lf 3506553) (lf 1543626759) (lf 1543626759)) (node (lf 12416524425) (lf 131951999516702) (lf 12416524425) (lf 12416524425)) (node (lf 1477224663142154248) (lf 999907976914124870) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1007667) (lf 7231970438291049119770) (lf 1007667) (lf 1007667))) (node (node (lf 2080579607) (lf 1135001672419401772) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 846751500763291656) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 990882087102545928) (lf 14295916691) (lf 14295916691)) (node (lf 8389566557) (lf 8117504237917893689392) (lf 8389566557) (lf 8389566557))) (node (node (lf 103914654638221) (lf 123156577386536) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 891790796242968590) (lf 1548349) (lf 1548349)) (node (lf 16846119067) (lf 936838891842437132) (lf 16846119067) (lf 16846119067)) (lf 3408153)) (node (node (lf 123708011454617) (lf 1080949682676662296) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356162593) (lf 891811143248035872) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304993) (lf 8191237152325639897102) (lf 15101304993) (lf 15101304993)) (lf 3178833))) (node (node (node (lf 9740061028098481635332) (lf 10469531676) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094009357) (lf 1080973873275011116) (lf 4094009357) (lf 4094009357)) (node (lf 13490495625) (lf 6936606350433440595976) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 990882088713158688) (lf 1859763) (lf 1859763))) (node (node (lf 1261025489527685128) (lf 131954817695755) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1098981675319574692) (lf 806222408020246540) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098999269653364932) (lf 7674737322161552801800) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14093884496544902398014)) (node (node (lf 34636831121423) (lf 11677925422) (lf 34636831121423) (lf 34636831121423)) (node (lf 95507501207548606221221916) (lf 2023588) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12839492374438441811996) (lf 8191237151226128269324) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3375401)) (node (node (lf 99517413531813) (lf 8264916049926136627228) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559201) (lf 108862657577011) (lf 12953559201) (lf 12953559201)) (node (lf 7852564549) (lf 96767761055776) (lf 7852564549) (lf 7852564549)) (lf 3539287)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 9298167905236374257692) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 1112511165563125808) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175128777) (lf 107764756545596) (lf 16175128777) (lf 16175128777))) (node (node (lf 1206988891270258698) (lf 15033983072) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12819243183) (lf 1135039061720793172) (lf 12819243183) (lf 12819243183)) (node (lf 14832738501) (lf 103363220307976) (lf 14832738501) (lf 14832738501)) (node (lf 1040503) (lf 846773497975242800) (lf 1040503) (lf 1040503))) (node (node (lf 87421711769747) (lf 86871887822876) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 882782497342382092) (lf 1515577) (lf 1515577)) (node (lf 15101239449) (lf 96766418878476) (lf 15101239449) (lf 15101239449)) (lf 3195139)) (node (node (lf 122606218043535) (lf 126457259802696) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 14764703795) (lf 139100905906333) (lf 139100905906333)) (node (lf 12913288357932668993566) (lf 7305604285601620901902) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3359035))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 9297915704756752678942) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 999906881429028932) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 24428642348) (lf 8117288053041151606810) (lf 24428642348) (lf 24428642348))) (node (node (lf 113260302033030) (lf 1134992876326379548) (lf 113260302033030) (lf 113260302033030)) (node (lf 106114751766697) (lf 12013600776) (lf 106114751766697) (lf 106114751766697)) (node (lf 8855446076609906966728) (lf 6493974564656153624584) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114833147) (lf 999907979934023750) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569883) (lf 98966650126366) (lf 51131384569883) (lf 51131384569883)) (node (lf 864792845361676440) (lf 9529876494) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6376087579) (lf 738678309214486540) (lf 6376087579) (lf 6376087579)) (lf 3260685)) (node (node (lf 53330676293661) (lf 16107962464) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341855) (lf 135800693194784) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457250336) (lf 990882087505199118) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 3309947) (lf 10134560903) (lf 10134560903)) (node (lf 12550774947) (lf 1080973873006575656) (lf 12550774947) (lf 12550774947)) (node (lf 110514274869385) (lf 990906275217506384) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 8117450182627737239578) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 1135014320159031342) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 891811141637423112) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 7305703361494888349704) (lf 1744981) (lf 1744981)) (node (lf 16980599005) (lf 8117459208518689669180) (lf 16980599005) (lf 16980599005))) (node (node (lf 846764701413228684) (lf 102266124582956) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064504365) (lf 990890333842407438) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555816989) (lf 7231916387398939181068) (lf 53332555816989) (lf 53332555816989)) (lf 3195163)) (node (node (lf 1008911880453079196) (lf 7895918118056491204636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11806208975238779502624) (lf 936836691409895456) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1843409) (lf 8117504219226196017166) (lf 1843409) (lf 1843409)) (lf 3293521))) (node (node (node (lf 9740205152083657170948) (lf 13087604776) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12684992677) (lf 8265105209906579554348) (lf 12684992677) (lf 12684992677)) (node (lf 1646729) (lf 8117197971152999383048) (lf 1646729) (lf 1646729)) (node (lf 8389599349) (lf 7305703374689027883040) (lf 8389599349) (lf 8389599349))) (node (node (lf 1261038684137005064) (lf 1035951072684589152) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 93696104730989123072213014) (lf 9396215820) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 8191291192222633558024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1148555360443547838)) (node (node (lf 52228882882575) (lf 138550545711156) (lf 52228882882575) (lf 52228882882575)) (node (lf 95509714830349899516968988) (lf 16577331248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811344076) (lf 8117504218126684389388) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3359023)) (node (node (lf 125906229502117) (lf 9297933718055750565916) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953460897) (lf 114360215797811) (lf 12953460897) (lf 12953460897)) (node (lf 125909316706469) (lf 114359947362336) (lf 125909316706469) (lf 125909316706469)) (lf 3195229)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 1026906485001322524) (lf 15503515783) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 1112496872717058108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16174882985) (lf 122058407919676) (lf 16174882985) (lf 16174882985))) (node (node (lf 94568470126724) (lf 1966147) (lf 94568470126724) (lf 94568470126724)) (node (lf 11745419407) (lf 138554572243064) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 120955406614536) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 990888686051360816) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 98966515908636) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543145) (lf 891811141905858572) (lf 4362543145) (lf 4362543145)) (node (lf 1008923978503880856) (lf 114358605185036) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 139651399532616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401632412) (lf 14899634270) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918371161194702) (lf 6493974567954688507918) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195197))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 1080958479172468766) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 936857586157355078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 24562876518) (lf 936838892781961242) (lf 24562876518) (lf 24562876518))) (node (node (lf 1812127763) (lf 131951999082526) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564880044) (lf 806229004821676040) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898670280) (lf 7674566185375712411656) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114816747) (lf 7305757426680649449520) (lf 17114816747) (lf 17114816747))) (node (node (lf 51131384569869) (lf 117658348077086) (lf 51131384569869) (lf 51131384569869)) (node (lf 11585104750433446281242) (lf 806229005224329230) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14967087323) (lf 7305631306099873546252) (lf 14967087323) (lf 14967087323)) (lf 3211535)) (node (node (lf 10625756967207516225564) (lf 16107995236) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 846764694902824992) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212065) (lf 7674638246268285353998) (lf 123710025212065) (lf 123710025212065)) (lf 3375433))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 128654538801314) (lf 9372080988917983051816) (lf 128654538801314) (lf 128654538801314)) (node (lf 1646791) (lf 999920075568562268) (lf 1646791) (lf 1646791)) (node (lf 2056439) (lf 8117504225823265783834) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 107214464286772) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 936847137911209992) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287651155091538) (lf 7231970428395444469768) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16980549821) (lf 8191246189211708604484) (lf 16980549821) (lf 16980549821))) (node (node (lf 990895282651873420) (lf 123156845821996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860061) (lf 10335739930) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 8191147079233580695564) (lf 68725987057749) (lf 68725987057749)) (lf 3490077)) (node (node (lf 11208532131) (lf 9371657643955939688476) (lf 11208532131) (lf 11208532131)) (node (lf 12953575613) (lf 1112511164489383968) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 96767358402586) (lf 6913040483) (lf 6913040483)) (lf 3424597))) (node (node (node (lf 756688309476966532) (lf 13087653934) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318390243469) (lf 9371954890327439704108) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794253) (lf 5903597689503081414664) (lf 1794253) (lf 1794253)) (node (lf 8389566565) (lf 7231970441589584003104) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349897) (lf 123158389522528) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515671) (lf 720652909616037900) (lf 1515671) (lf 1515671)) (node (lf 14430134423) (lf 5903597691702104670220) (lf 14430134423) (lf 14430134423)) (lf 17114734785)) (node (node (lf 105014166282395) (lf 125356808634426) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 13153894451) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298154428528259072156) (lf 87970459942926) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3309873)) (node (node (lf 8412490009117514285188) (lf 8264979100320919928860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 120957285662771) (lf 581699) (lf 581699)) (node (lf 134705543946405) (lf 12617809980) (lf 134705543946405) (lf 134705543946405)) (lf 3162463)))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 1135039057962696732) (lf 31339370061833) (lf 31339370061833)) (node (lf 56630687899719) (lf 891820490371940420) (lf 56630687899719) (lf 56630687899719)) (node (lf 126459139653800) (lf 122058944790596) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 918828892453707908) (lf 16913031292) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941189365801) (lf 806221308240166920) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893165199) (lf 6493947543058389352456) (lf 13893165199) (lf 13893165199)) (node (lf 206716307161144) (lf 990895283121127484) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 981886983818403986) (lf 123155772080156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639529) (lf 936847138179645452) (lf 8120639529) (lf 8120639529)) (node (lf 123159531028632) (lf 738675010679554060) (lf 123159531028632) (lf 123159531028632)) (lf 3178761)) (node (node (lf 1318945) (lf 14228062292) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 846775146571595802) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 7674566188674247294990) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 11342749833) (lf 1080980469405351966) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453641) (lf 990900781685899334) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974481) (lf 7305703371390492999706) (lf 1974481) (lf 1974481))) (node (node (lf 14161207443) (lf 963877534184423468) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 1112477078017802248) (lf 434227) (lf 434227)) (node (lf 5704933395) (lf 846766899026427912) (lf 5704933395) (lf 5704933395)) (node (lf 9372081034554964132026) (lf 8191237171017337569328) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506840682651) (lf 138549069316126) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845873339) (lf 792711603165724686) (lf 16845873339) (lf 16845873339)) (node (lf 14967070931) (lf 792723703766319116) (lf 14967070931) (lf 14967070931)) (lf 3326223)) (node (node (lf 106113677910173) (lf 1966200) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819226783) (lf 882803943993278496) (lf 12819226783) (lf 12819226783)) (node (lf 123710025113761) (lf 7305757407988951777294) (lf 123710025113761) (lf 123710025113761)) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 9297996777246626889772) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 5682227753418909384712) (lf 14027399365) (lf 14027399365)) (node (lf 2056419) (lf 846766900637040672) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 1026927929907249210) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163571364) (lf 990890333439754248) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832804037) (lf 7305793433487435923464) (lf 14832804037) (lf 14832804037)) (node (lf 2089087) (lf 8117504250012521594950) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121435) (lf 138550008840236) (lf 34636831121435) (lf 34636831121435)) (node (lf 33538661785629) (lf 16577200160) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492374438441861204) (lf 8191201122429109239820) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3277089)) (node (node (lf 1859747) (lf 6420241642551826022428) (lf 1859747) (lf 1859747)) (node (lf 106115557171361) (lf 107763145932851) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772475619) (lf 114359544709146) (lf 15772475619) (lf 15772475619)) (lf 3408215))) (node (node (node (lf 900812294652502150) (lf 13087801408) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433647) (lf 9298113878533520130106) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 7231763262812585050120) (lf 1925327) (lf 1925327)) (node (lf 7852433461) (lf 7674728328156437577760) (lf 7852433461) (lf 7852433461))) (node (node (lf 828750302635278472) (lf 1135032463510175844) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466519) (lf 90169349136396) (lf 1466519) (lf 1466519)) (node (lf 122609976631495) (lf 7231763265011608305676) (lf 122609976631495) (lf 122609976631495)) (lf 16980385985)) (node (node (lf 105014166282383) (lf 139650460008506) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 13288128563) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690034719) (lf 107761669537806) (lf 53332690034719) (lf 53332690034719)) (lf 3506485)) (node (node (lf 1368103) (lf 8412670146501176623132) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 122056797306931) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 14765293660) (lf 6912794663) (lf 6912794663)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p36657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158a82dc0451f913c16177864b1e0a1e120fec23d061907d60fe801703e9416634086dca0af061418650558a7219aa829c46f00f13ebe7d78630a0a3091c186478d85de1e943c6474f909a1d3a801c6252005413e1868057052e02d2826c6230c4217743044f7387fa123c23380351ee541161fe8489082939262e485749c5b150c0c590449a4738b46998d2302523572716ce2d024a04cc7244e2d9cf604b4716504b8e421cae426872aa093172425750478b7212ba774c3fd0076105a414c2c91dd11fc63f888290f59411608d9043803602ba820c6cb0c5d17562ea9022a07b0a641865021876a40f40cd4e2f8656408407f434585920eec1a24d1d9a3a04c409381351a5534767178137025e3472717cd3b025638ba81fc2c9068940f617b83f0a0770f2415350398c4e19aa81bc2711e5140d6138903383b2096a818cd17026e389a3bcc79d0ef140be261866aa05b16cc2ba48339066192a815c01d03ed40a638089eaa04f406c335481b8fde1f22037c81b109a1f22036c06f000201b2812c0e103a1408e23484b6a0430c0c1f847b990861ee280fc84110051f8642187e0a03b07640fc501b8806189424350198c4e405e312866aa02b18fc2575013809a02c27c7c5371f1d4046026803100f5403e2e285748ec31e743b0500d879206da805cfad0e15402610e806aa00f0ff401a8465082d1f5600e825c8e8f1d1c3ea50058a860472801c1df04b91946328865f0db9400623684b69fff12347f2c0371fc93ff6201866a9ff703840334ff984e23ce27fbc1d904a93fd60ec81f29fe304ec7f880988f2f21343cb4ff39f5a07427f8c47702353fbe00a811e9fdb121412e4f2f84e23cba7f5c4cf0ac93f8e01b81d91fc53fa62a181208f3320a43cc47338f3a1cca7f3c4df0ae13f96138809e8ebf20a43af4fc384ba3f0c12c47ef909a1fba40ac815108621827f1c27103e53f8629b859c9fbf04d42b14fdd87fa124401c85f5082d3f6e02680ae9fb3150c08d4fd78926052404c4fd5805602327e9c7770f9d3f4623b84731f9f1a6434a85969f9b11e414b81dd04ad3f2e0ec80269f9300ac0354fc7867a04727e2c3e70e0d1d4e41487529f87076413e4fc183b209727dfc4f90b2d3ef601a807c9f771b4436b866a9f73014c22784329f6f09bc7dac1d903ed3ece7d3808c9f631b2c13381370c5e3bcc0474faf90421fca7d6c3dd07da0c327d5c4751f530b3416580269f4f3bcc3174fa58d8218ba3bbc7fd0eed3e8e0c085989edf00bc7b74fa182f605fc1864f9f8b5612b2410c7fd10413e76248809e8b3f00ec20c459b8b3e11f42cd4f9b88fe12142cc4f99806a119420c4f97858e0c9c1714f9580d21cd639a884b0e3d3e4e31f84b49f2334c40968e729f1f16dc2ba47c58f8a11c27c6c7a90f913e2e017808d094e3e26399879d0fa1216e046872d00d61c8e41d87228f231e4442d4f878e6e3e16426881a9f073af42208cd29f0304cc72143358582040c19a4f7f85820cd27bec2f705e6064a7bdc85d10b53de6297816d02113dde3d7808c9eeb1cdc3d4c84d0f513dce26f84149ee31d343944f6f811610343d7c7330f3a1eba7b6c30703251e8e3d187a510b11e3e42e878e993704b464d4f6b9bd6344c7b4c1251bb53d9e07c80789ecb13e42cc4f6381f207327b0c4d90cd50b46346831505a11f7634686731dda1a743c887dc9e0708841778f030ecd1e0634282e48e371c6c3c042d3857e0b4a7afc8550fa93d76163838506461a14171479190ba20f238bc7170f220cca112c31f0d1a08923b5c82f0ed53d6e3d0884190862102173c2c705cd0896112869d1eb31dac41788449eaf0b1c19182e29eab04946ec4f53863e1a3415f867505a31a74168877d107d06661e18192832b065418181989ea337640968e1490631c6c3d14817905e205a3a3c8550e8d1c7638e88310c953d3e3a3877d90aa1df23c1c71d0f060bba783cf071dd93d360998dd29e971abc3354f498d120b927a3c0f900f93d1621d8ace8e9304b40928df08e331c643a44f4385921a5435d866a85c30b1c17042e5858e0b927a0c6a706670b041994f3f88de01ea79ec85d0fb93cee6368c69087631aa79cc1d904ad3cde0eb82189e6b14f408d42df858e0b7a1e8c6830db90e861d083d105de3c0c3cf4f3382923cc601c80989e5f00dc7784f2d87d60f6c1864f2b89f210c240ec81d0f5720ec3d544f18d2613c2773c0391dcd10ce1ff84329e5300e4248809a9e4f09dc04d4f25890a165a791c08d054a1cac42687749e4302bc058807b00f2036c1df832d1dd51c4e046872d0e261eac2074f1f8e5e3c7641487f09e370cec0bb81189e330efc1864f17850a029a78ac49b09653c4e3658630811b020c04640a7810a029a788c26d1de13c3e14880b09e1b007400b8f0b848a01ea784c4ef1e0f192c3ef8f0590aa20ca3d8c84b0f613c0e42e87829e0308dc03d4eff8096029a77ec23f00f53bee3948ef990961cd277bc0f106191d36425874c9deb1d3c42687369de720843fe87309de3123404d44b9893602c225bc4b708e612e2777c5570cf21b32402c80710093bb625d84ee9dd71a5c106830c9dd30ef435d83449dcf124420b4ee5874606a41e84ee3842a18221e5c50301a6147a118c24304620c320f4c31106920f2a0f0c1e103d2009a34dc68d0d35) (ReplayFast.packedGroup 6 0x14bc08451658b8a15ba8b1c05500ae0c3282bc18920ad4586298853309ae1f6c3df515f897613bc26b8f5f0fbd457627c849d0a8616ec2cc47538a5205743a98108a2b700740fc5159899e20ba8abc0e522ab1e343f3515382b602928a8d14d036a1d7c39d514f80ba0c328a6c1690149452e27984cca293012c0ae8125228f029477d808aa28b13a421491438bf6187a84fc1d9213d450601f80688f5f1ebc045513f84ae096c10483b9053544f63038434a277077c2f05139a25e3bfa87ac03321e944de12f8fb4a26b0a3412b513382da02a2898c18109423f6a855c0f921551ebe3d7840ea25f1cdc395808ca25b1a24173512b8e661f12894c5e3081d449e2a38343023d449610d806aa247076c30185e0a24300840fb511f81f6074a88ec25f0119446e2a2866aa23305b405250f3806a43ca88bc68b05c544562e9870aa227174c888c70b221f1c2440bc6af0ddd0ef61de86bb0ddd1d9640b8764a21b02bc02a830ca217077c12d510989421672883c32505c5441626d84e30cd5440e294810ca203148c2b04ef781ee3bda280c50101bd43fe399808aa1fb0ee481f50fb8e56022a87cc439086543de01b8277012d43d611f8076a1e7113c0298078a1e308f419750ef8ba6147a876c6bd0689036618680d501b2009a875cef901491d4e3a9873b014943a634384e6a1cf178c2268ee6a1cb105c20a90e389b61a1c2f5866aa1c340fc80150df84fe029a86ec46700f1436e0298026a1b3030c01350d78a1210c286ac4f9085d40961e29024a1a703e403f50cf806e433a868c7ed0ac1433e1388096a19b09b404b4f3189223cc2865c26d1e51432601f8f16a18f174c28e50c58fee204a861c5bd0b3143062fd84e9085142fe23e8291016542f629187c4a177127c02c827f016942e6294810aa16f005c12b45f78bde17dc33550b5905618e2858c74d0a5242c408450b38e9a14a408690b1801e1e12857c46700fd42ae01990aaa15b17ec36f8636a15708dc03b50a78c9641f63ca8332a0e70f6483e4fcb8056022a7c9c61305753de601f80a49edf09947ea4f65807e029a795c47f04ad1e8e3d186cc9e43127c02c80b49ddb03e428e4e2d811a0004053485d850a3bfa42ac16d101a214e00580a4909f0a1431d484d88ae10ca425c22f04820c32421c49f00b202ba41dc03f0e523be40534837893a20da41cc05307fe3f2a0eac1d50f1520de29b8f64906b00ac8394833809a3c82417c0831edd1c4e017871287971a641e542d18cea0b42412c269214d203e2e78f92901b021c7bc4807893a3caa300c6910c0110361fa840c88230fd4208440b87ea102a207c3f5081d13be34984ee8faf1a4c776469f8d1a1a7a34ec68d0d391b9e34786e688530fdc214433785820cda083c087020d0436043810c8217021c085442187ee1082213c3f7084d10961fb84248213021c08440a9810a02a216ac2bf05a9029604280a488470fdc21141e9873e07a2045c0830115023e041808e8123020c04847a5894238b23cac7a50f291d2e3d2874a8ec7210c3b1479d90861f5a38ac79d0e291d563ce87548e7f1e7439f4471909a11c2008c84d00211d0e40387428fcb201c3f247db900e1f6a3dec8070f791d5e403875683ab20bc0ea47fd905e203a3ddc82f0f751fde42a88328f1321543c4474190aa1d02387c8550e1d1fae42a88528fd32154406453590ba14d205dc85d01751dbe42e876e8d5b1ff4356479b8ffa1e6a388c83b0e211ed641d87b48f0b212c3c2470d90961c323e1c84b10491f0642587f68d5b213c356464b9072192a3dfc8370c951e2e41a864a8a6b1fa429a47898fd614d2238c7c108e11e1e3e184708f0b1efc23842ef8f160bba3b2c78905dd1d8e3c382ee8e8b1e1417741d58eca07523a0c76303a902ee3a080ba8e871d1405d470f8e8602ea008c70f00211c5638a80108e231c44008470d8e1a004277fc0851dfd42a601a84169f330ff47cc459f87fa167a21bc3ff086d10be1ff842e8ddf1a5437744cd8802133220ac3fd0829030e16680c285c70b1c1714ee38d2e3b8a304c6970c1110d61ff843488630ffc21845e188061782209c3fd0825106e1fe841a88330ff420c441787fa105a281c6990a05425e1fe90969dcf0ff477350a7852205d4059847f1e7142962678570a147016424f8f0e849f0084127811ea14309a479c509f84d207da84ec6410e11426e0f986891ead426611c81f6a12f00ec24784e50bee106a84ac5c71fcd415629d9054a127086c2f181f69f9700cc7e55091848a01da7f3c48f1fcd423e24e8f64a11b11cc23e857085270a4c186482b8ffa20aa845c0e10a3142262f585f10cd5421e247908587fa137c20d508384d20a440ec82551e7211fc313834501653e8e25085370b6e3e8a840c27f0c7141fe2499076a0fb0fa483a408188de020283dc6b504b5072e04287210e6e01a405280e102b6072a83ac04f20e941e6249814920ef09b404e506b810641aa83ac051061941ce7e48069063a3c0a838c6c10bc618ca40ec81d0c5941be249814920db00c404c5065887600bc83284a8a0d700ac83547278f3a1c9a835d06520c53cce2478f32a0d313a40708516a0cf04fc79a50658f921cac0455063887e12a2040c0f9048a01fe03f8013010141861fe848f09be00ec20a505f8916172425a505d8d96)) (q (ReplayFast.packedGroup 6 0x44f602e913ca29f016c8a7530589221052907c143241d4c0e42a8728a603125c24c8502a11713a484552ff8a6e12742cb52fd8256215220dc039083548169028068a5f70f2c28a52f9808a10f403452f780861e0a97ac23903e94bce11092f19eb21a72977d01d04f94bb632184aea48b0b543be9244a5d712ec26b5245907e491288ec72b223945c636f9170a5d3049492852e780b2127c21852e58896104a971c441094d4b86009915aa5bf126425852dd8c86188a96dc48f08354b662e39248a5af05b47bc52d5806e4b4e138809aa5a3123c20952cf923624742038920935726344cc840713554b3624d80aea597124c0a4809ca59319cc34e4a5f8926053404f4a5d83ae12040198051004d29662fb803b083527861638a5914be29741ab89e094bf29641a9835113dd296616482c714be29641b189e2a56b0b2416392b4a58f1b5438552c582960e5a961cecb04c63ae2068c0cf0339033606880cd004d4b06220802d00d14afe1398e12a57b00bc0464f95807e3e5405352bb967a00fc56052b982964ade36c8572a56b052c1f386d907294ace3e384a890ab1d3477c8854a5631cac957c7c909514ab601f804b18d51ebe01787aea557035c01352a983b24a9e01981f8a54b1a2c7a18706a5471a2c1724e8f84ce3a3a950d0550daa13842b9529f8daa1a1c2b9529d89c2415294dcf7b10010e861508203074146ce7c684a89a8309941318d408ceb19d48d9471b8e36216294cc78f10a14a5e237851ca52b00bc7bb840ca527012c01f8ccea52300fc035528f890a11dc04f801704b54a36095808ea51700fc916471387ea1c4a944c2a70eee479277ac2a723be3bfa406cef510194a1e83a807c81bf005400980dea50b140c215c42b0a3d43ae01f90eb0e514a0e132862ea503056c2cc527f80b2201a93ec12d0a52042293dc03100f149e678f8560a4ef148c238476f8ede1d9a2bcc04b084915ce2b984770af146561429194a4eb0494939c265011d49c623c825ca4df00bc903526d80f201ec1049178a4d7126c2585269829a09e404e4fa79f4e0242933c04b084549962a181790b31498e01a844f106549861f381d2a4bf3e24255525d805600fc7b280a51f9201a41d580c7053e080c41a525b88763e7a92cc47908ee0cf408f92578042096a92ac0450845494e7c6840ca4a300bc045524f8026006c29e8143090e047c128809e9e9f0cf408f478b8ed61e2a075c2d51e9e03aa78cc6710d3520263a58808841f009c7d4820f061903b606381a701d91ace3318657042a3c62358c6b10d66121a926c43b094d492e1fe848f090d492624981490ae1491e1fa84410e25491633a869ca4871aac7bf5241876240fa91fc6790aba1b3291ec059093e02c291dc0530862142c03c5239874a0f3291bc489215148d61c68f96a46704441a252319eb60f32917c5d30a3148b625491f3014d475e042816d0a5e475c0525099807607642fa9098a457000404552298b4a1292913c825210548968f59062a44709a40ec84850a7a14ec79c825b051e40fa910c277013d47a609991e91f3d487e1e186eea43b1b042b7521b806e3f5a90cc5710af2148436092178f0a20643174f27806e3c9a8e2c0450a46471290ac18103a1484e29b91e6a42304fc907c53d0ae148362428570a41748247c48f9ea41300ac903c1330115481639384a6a40714f408f520181f603cc186471fa1d61c7a8ffcf1d0abd47f6388872ca3f712840c080aea3f300ec2fa841aa3ef05e40e751f5a1d61f1a8f7c5ab02ba47bc25351f38e7e1f428f8c7850f8d47be3e38ef91ef147b60ae80a48e4f1c9c3e8470f8e1e1d128f5c7b50f9547a67c4808aa3cf12842cc51e58f9e12a2779c02b0c5a3bcc04651e39f1202328f0c52908e144260c09108a2ab455427751df9df21dca8eec01b00f9476e2a1819aa3b31ea420651d78e7e1f127bac02d087a3de47ba840e83df1a240f751d5a16a1e1a8e9c44d1fb9474635a903ea39f09b48e7418f831e02ba8e7c291013602c423c801d04ad465e2a09196a39b20843c351cb8a82121a8e4c04b0149471e27e8430a38b149c292802d087a108c03480c9081a103c211842509a6175c78451c388de01fa0f7c1ef05c147067ed83bf2025064625081911fb546fe2c684e9086146f6179903ea3770a1405451b988b220ca3f8c7f1081920ce24f8053086620cc21851b780a60ffc22c8806a30b00c48c251b58926050c04c47f18fe244028d9c3150d3946c602690538062414a8d7c5df086d46b60a1853d2357121c2e291a98aea15c434186b10cd5469e02c91a587fe115c40351a38ae2133c20651a18872201a4d6c98d1346107c4d6519f8942062c7ed519d8c4e44128cdd101229a466639f87f4a32f189c243519582ba02a48c9c639232320ac39e518f82ba3de28c6c4df2317112c20a51898bea07e28c3c26d013d4616136809aa30700e424884df08c610528c0c5b30add45fe0c880b2a2fb0134787517b81c201f2828c23320a145e607e80f5061945de237804d00f201ec07e80f5046640f418681890159434629491670b4e1d348684293815e0a4c058503d852e40f28bac18f03220c32149c3bf052545ce019804d1e0144062d39100a2e3056c2d0516f8e421cac7e5516d89fe13320f2c1e5004d45ae2fa859ea2d31e54325516782c2) (q (ReplayFast.packedGroup 6 0x151c88d50fd84b643f412b545d8b5212aaa0ed41d0819516e0108118a8b31f2499e5457a4be022aa2ac4a1030202caa29c4a10169514616b81f4a89f1a24170510d9f424432a26c4d90aed512e0998b8ea8931a6406d830c87270e4c088839aa88f1f0c3e35445893645f2a21c02f087650f299cd3f50f8d3e362078f8d24513e267c493808743099c99c4317862e0e82075c31301d5439623190e48ea704a43a950b3810e42ca858c0872161493e249924e8ad315a41e850d1825243427d8c0831f613c2e2368f0aa75f17049d754418ce21a72946c26725193a3e1328e8e8a03016c28040bb858a02ea3a1c2c50e851d06161874085a30afc168534180664d029ddc3a927754c76137931ca573173495c5269892649a284cc269213150fe246809ca4870ea4921514b8a7e452a40ec81d081d4e8e24993a2a7670e0c9d9530580724c1220dc491083544ee312913aa5470c9c95152358d0a48d2a1ec4a928773e34207543988de188aa1bc53d027e15d2a1ac3b3053550ce11f807ea863148c2c6542f825a50b2403c3ff100d50b616282c1220547f616282c3005e47f492853cb80664f2a852d323214a4942a15c27f1e7150a61fa8085058a0b0c01f8441005a12a438a87d0a317133c8c54f9d80723e72a13c44f215148de2309236a84b00ec8c65423808a4b02a10c43f26354e5e2459396a30314dc8c0541f8a7a05142bb541d9f1a129278dc13d1e3550660bc9418a83709ac19c828f04a950662a1813d02353c060198f00a82f12648245415a2f201f2a09c26528234e047c493ac9ecf01347b3540f82fe4142a06c03508ce3c2aa05c04d21e9502624b8430a80f1274243540580624332a01c11b08fa02ba0e5c03f0395500611882baa7ff00fc8a64ffd88023ff29fed32520c54fee22e8ee6a7f3178c31650d5893a13e486a90ad0b354fde02c9278a33b0ff4243901b23394fd61fb93e0a7e714f409f9094a7e3148c2b2520f806a113c20a518d891e4632876c493241d045e08b90eca7df16a425353ed8c8641229f5c43d24cd4fa601c84df26091ffe0b485a70a461ffa9f3c4f90a2d4f9624c84b4a7c7174425b53e18a461e128a8c0e102d245429bcc49926f14dde2369376a65316943c287ed2651348e35386cc9a3b347469153df8b0603ba9eec68b1f2d4f6e33893d9863e1a72190c32125914f5e18f869ea76f0ea49db419d81b606729eac78f1e814f4e6eb812d1a1d4f46337869ca79f19ec16953cd8d0a0b829e5c23703ed4f2635186e6a78f43ac7e553c58d3a4f0e36693c18fd620fa9dfd1f322654ef636c8574a7771aac373516f805600fc8b7806aa7730c9434481eb05c94ede35585850dcd4ed602380490ec51e663cc872ea7671a2c7ab53b1911e009a7f8c17502763fc404c801b08e602ba9d7c6ed030616723ffc7ff0b19477e05491df054d3f4e7e982a6a75b04cc04753ab80660b5c11d81f2a753168c2ce53a7854a0c5c15353a584e6297a9d1c14d26fd4e860a1809ea73f098409b808ea73b08b49cdc6071e6d3d3e29e8f4ea7331b6c335538d8a6e12649c64fc78a7a05147e353978b8649aa9cad38f25ef0c3481e833904a9010602092f6a7270164013539183f618540f9538f85ae08f40f9538d8b6a16729c5d0c9050a4e1a9c4cef925654e1e8ef82a4a70b09cc04e537f806e4dfa9c1c48d01314e062d584aaa6ff09ec04f5353808a10fc9a9537d893e0164421843102b613a42c6537b8ba212c29bcc5bf09614dde24692dea6a74d4c83153758dfa074a9b9c32705bd4dc63e7882b0c6d4dbe24e90d4a6c34d84053536d89f24bfa9b5c05300f54da61a08254a6cf11e412d481b9036158a9b2d1f109493cae1368f2aa4ff0ffc93f4163808e058c052471f8e3e01a29b1c03f005612a43e487c70f961cac77c87231f960294034812302b603840e6502b802640aa9b0c73d105618ea9afc033213d3c460188f10a6bb125c22a935b80a610ca3ffc7ff0e7e02929acc25526af008408f5355807e12a49a9c72700d54d4621f90630e4e416a778c0311de14d3e090802104a94d360a38279012d4d2e249814320d905ce05e817302354d2619282dea68f09cc9a2c147012d403609a900ca68709bc79c53418456075c0f94f1f9e3e023a8d0c5ab02664824835872b1c321f2499e84ad2342387a99fc18109f202d421b859b04fe17ec36f863ca67b1694255533b806a106299cc6cb1f4d4cde10293358bae1802999c1671ef14cc619e8258a39f1cb439187290f6201140349069084542de43086e69e570a4485b809b0026005c79580b0a16f0a442398479216e473a997c3c905554c2e2468f26a5bf16e496f523b88d600c424b923b26154cb6294812902114cae09a85a72653148c82e5327806209cc778532580de18b2936c02d088210328e0d013238249b2991c02f08194c8623184df25a146fe29187c11df2169c8a68169007a46fa98fc7b11df2012c93380a509d24a02824c48b20914c760ec833d04b54c6e0228424a6331b04315531784ca0232852c12321494c56245880ea62702bc0e8805500ae3eb2988d20103a14c3e2e784b6a61b173c28f530b891a115425850ff8ac643fc3fa53098302210a93cc3ff0896201a7b8cf7101153ba693c808e85db113477440ef81961f5a073c0ef05da039a983c48d20d9) (ReplayFast.packedGroup 6 0x64468b41b3871207e20c8c393032206caa70c5290f0906460c88de5236346c4a72804d006203f407a829929c14ca62919328a9cf11bc11f9010a9cb404c23f8ff886b70d6c16854e1852e0c3413894e0a9b302f401354ad9bfe52dc6ea498f858e0b2c0fc419180620134237901100f208fc07a898f17b241440c894ad07ea52be74c8e31295e4fba4c7d01100620134a6c888308e63ea404d905104be263aa71c5ab1d9153867d5809aa9bf1284a6e498f843612a44c887cf0c221ddc4c782a504fe02b41e18635132d537623791c0a9b71d3c99654d9806201348e088831f5108ee11d822b0619535e237861ea9ab179486241b39a1e06cc6865499852e0a64a0a41b39a1606cc11f8033009a11bc03e80fd01ea20ce576903c836720cca3087d10ec21f247c287ef047e00cc026839308de01f407080fd01ea06cc059847308fa12840ec94d51a22346c13183c90b524cac31781bb1a321b04091900e836708fc019804d08de01f407a80fd28c2056c0ec94d51a22098ca4c81b30b5234240c58d1aa9ab51843e387b10f921ea4576826f03ee4bdc2f18f37081e17ec0008424a9a7346ca468d08a9a3033c186503b84c640eaa0ac46f282920ce4198d14822b035408a517b8dbe18ea0d9c7d10ec21f3c3bb83c9265e049c10d917b036552663e887610f9e1ddc1e4932f0372086c8bd483388b620cca4c54cfa1023c8285dc15b2175533601081f298772b6c79083b507861c1a56dc3c107661c1a1c9c393299a5204a678adb087a30eaa67c44108762b4aa40c49f290153361c98b8d0d321a5c21c804d086a10ec5c254cb998a10f475554c384c64102821c4a10316410c09054bf880e1592a5dc529297d0e4e1c98b890872110421d94bb153e2b3c1ff80591f5200dc56054bb90662c5c808823f17d120ce02683ff290e3ea40188b0087270e4c41994bb2985532621e8e20a98f150c0a0827b200a046c19d80bd298b07f4890528fa51e18caa61ce21087a3252a60c49302863f92a5fc1290ac15286668843d1d8143b6a5085c50d9e1b547b090eca743124c9d054bd887a35a2a5dc833087252ec808823f1bf952ee4198d16a56f05142e292b6a35707648d548338726110421d8833192552e624992d4a96f021c29491f1270107f611681fca96b4e0485887c6a96710eca38c44119254ea63e4882709564ea431d483388760e4c21c88330942470468a53a98dbe4ea2419c43b08820e4c20283f510663ceca388ccf19d651743e394b3291a3292a59d45d0f9e1ddc3e48f85198600dc7f7827103b23364131932f212618b2a54c1430a7a15da419c393295200c421c9011047e52b421d8e6308760fd4757883329635174a57d48d0f8d52b60189176a95310ec1c98d14a3570cf41378254872701648d58393234a52a286cc03703b24362a53c087294d52ae0b0852f0b1952a624f843900b210cc301843109fa13d4a4a8dfca51f52a41554fef84e60cf40a09259251e3fbc04f54a99f0a1dd2a53c52f23a946b624991aca94714f408e54a18926050ca4ec5c525390e4e24f843900b210cc30185fb086234e46a98843247a036c13f8299207a469427a81970c72209c4168f850ef2351c11e839304be098c709931d05ae189ca5081f4872718bc15386c1078a0f24709826f05ae0e4a8bfc30d207a45faa46c08728d546ae24f843900b210cc30185fb08621104a4e948d2356469427e84f5197a525602c83ff04e200dc0ec9495004e40f411e81f70be619ac0618627294546ae22084392355529619e8396a35701648d28059093e10c421986030bf613a427e84f523563324138803703b2525413f903d0c7208f441381f703e63e142f182d70c5a098c66e51aba35632b4138803703b2525413f903d0c7208f441381f703e63e142f182d70c5a098c65851ab893e0ffc2d4945d0f9e1f1c41587c10c7209fc790815b0b1a14842978523292a32748d58cc6a92b01641ff8271006e0764a4a8026a94709c401b81d9206a08f41a181f7294317cc335549f8776065aa46c05918c248f48d2827f291a31c28d5c493028646aaa4ec4392931526e13f948ca93301648d2849f2382525c6a59497093e470402c84330c0e180c2fd843109d234bc2d484f528ba1f3c3e3937110561f0436f863904fe02cc0ad858d0a4214bc2918d1f1a92415c2e280fd0a3e1384335862706861b3c35f549780b2127c21884f509fa10cc3038033047e20e403e80c301fa415c81e80b2a92b3c8412a8115877604540cb51c1809a00c48e05493a64a5172a48c639291f1f0c3b9548d8c72511ca2e548ba53a15c436d9054a53b15d494e8572a91304c46f75487809a00cc7d44f4d8e923d346f041e583e20792890c0152241521616382cb03f5449601e912520553d560988f54831f01540c75483826251ea149c0570525520634b869900b210daa3fc175023951f60988e14a8f737c409b8de8a8f304ac6435477852a05fc05654758a52148c6555473805e478e8f184a8a8e3110421d8cb4a8df1a5c21b546d99e249fc674510182664402a1dd43b27dd51ae2978784a8d3038410d806ca8a308d4a2854678ac6396629485231cb1519629781610215518e16682c9023d20ce5cd8439087620cc71a5461887612a2774c4cf1dd1517e09f817520863cd203bc23b00ed446e3448f968a8f)))) (q (q (ReplayFast.packedGroup 6 0x389c36581351bbe150c5cc87210f2e0dac1989042a6e300dc13d9485171a377c0c594c6a35b1284022842309d2377c0c58598a2bf37f464a915f07ea389c8d694e10f4d46b6294808707ea46b42388720a35b469c5ccce21008a00b45cc515fa97237f2784c4d309a23c22750c6c11f6934de13186e58d96485a276cd1701d7043c1c984ed01d637d40758de701d61b941fa84a90f921f1c69b87ef17ba382c706932b1fde380a69bc0eb191a1b9401b83f50f921f1c7c287a924da133c5ee8493028614f404f8d5f0aed2f76706948d1bad1b9664684a9005a1f243d4840f0bc6469c01694eb1c0d03ae37280eb1bc92e7627480e1173903ae07586e517ba016401b83ff1f52520424f91a508ae10c421984fd09ea180ca4a4bdd895237b401687c90f52103c2f194ea973b171428c4b99881e01ac5c7c5e31a6d1b9607583f50dca1a64a408b8f17da418c3e487cb1f0a1ea4391926d2846133c07085190b8a2ff4a618bdd1fde52dc5ce46e581d62e3c5cc91ad09520fd43e487cf0f8e3e1441587c10dca16aca6194b7093e01648d28457086210cc27485fb0c7209fc790815b28621e3671d8fef1d411b9601687c90f52103c2f2926d0cfa0fd45fb8bfb0fa21d843e387c10f9e20ac3bb849f00b2469422b8eb5086210cc2d4948d09d217ec71c93710c723fbc37286e104fe0a0474f8f21265e457c0ad821f01c616343c684bd0c9546b60758b8f173246b48318f9f1d5946b65c78b990f923e141fa8dff298637dc7f794ac97332e64254515f879240ec85d81b89abf097c7d24b99971e1f1c3e487a90f9e20ac6af80eb005a103c2f2926d0cfa1f048d3849f00b20ffc2a48457086210cc27484f50bf6180c31b86390d1e09fc790815b1c0216a4a5586e10b1a12f426b87d30e3a0af48d68b989abf03ac5c78dfb005a1f243d4840f0bc649b433e87cb0e461f1c3d8854907ea495498d94230bf6038c8af948d16c6375489d90ec971f03aca7684a9005a0fd43e487cf0f8e1f2c3d487770e46103c2f18d5f00b22e3c5d7821b00d64cbc00494f0a9e711e47fc54f180b2385493b91a51c2d2e3e01687a9081e17942f1926d0cfa0fd45d78fef043601ac0048785171e52dc93b91a51bc52e3e5c98b8f22c237826afc02d081e178c1fa94f11abd4cbe131932ea9e32ebc7f7821b26a6388ca5b8ddca9db53b425454ef83b61782a76c0eb005a1f243d4840f0bc61f1c1fa94ed00b2127ca77845704e22ebc219861114cd53be9d18493006e097c131809f234a385c0a1948d1bb153b601687c90f52103c2f187cf0eee4e8c0168d5f9abe53b2845d2552116508aa76ce1129d734dc9a954e58daa15ba075c0eb1911538604394e0a05b169465d4fb58a6e40b2075cc8b09523ed43e480eb00065394a74cf85191e530c64b54e58f923ed41fa8471192e14a47f78c8681d71f243e78fb50fa21d843bb87a90f2e1034207867d0bc65394a7485ab191e098c1e480eaa9d3357c66d54e587ea325c7f794b7190d3ed63e787770f923e147da8263265e534e10d862d2027178c5d74fb5a746323a6afc263265e34de10d8baf806e09c47da40eb8d96403409a81bb06de031c07549678bc6102a276caf11a1e13b4686465b87922542276c10f0726196c57b8c6115f600b425487c90f9e1f1c3d4882b0f6249b4207867d0bca259c13f86390c762ebc6af849f094234dc2768d3c975f196c1c9810f18c212a43e7882b12ce09fc31d86390f921ea4016840f0bca01645d78d369abf196c1c9810f18c212a43e7882b12ce09fc31c85fb0c761f243d4802d081e17945d7884d1a6d2ebe01684a90f921ea4207926d0cfa133c3e587230f8e1ec457d8af726a64954a1185ff043e13a425d80e1019214642dd8d3d0dc21b94782496789521f1c3e48f850f5249b4016840f0cfa17942f187cb0e461ec491e8d3726a64c6c92a94230bfe087c25d80c912ce3ce4892847f0161259e57d8af704be09bc3178d330d8a1fdc41f87450d3a0a0c4b3465b8726196c0168baf04fe12a43e487cf0f521ddc415840f207618e431d85e52026127c6af50138726196c5d7827f09521f2c39187cf0eee40ec3e487a9005a103c2f19013005a44941378d109abf1a4401684a90f921ea4207926d0cfa1f1c3d8847f0942534c6ad8b0b1abe13b69a992550bfe1b8437284ed043e12ec78254d387ea4c74a69501387262ebc13f84a90f9e1ddc81d8d11015e0e4c5d78299052e12a43e487a90f8e076413783f515da06441869057031e534a5d7c65b072612a43e487cf0f8e1f2c7c287a90eee1c8c016840f0bc61ec491e9013224a097c3178d15005a103c13785e524da19f43d88baea02700b420785e524da19f491e80b108fe3ce412f826f0c5e34545d7c02d26a64c6c92a9423043e087434884bb01c63444575903b0d8a0a0c782465b821e31720c8c23d05ae4e3c0fa80292251043e0c8810f16462fd4018865b061653a2087c191072653945b780310cb60c2c0269013021e2eba809c65b061653ac01883f509521f3c3e887770ec2404c13f903b17ba3fbc1398b9d14be52dc5fe501380620c14185804d202602b423984a102b6026c0cb8c0304e64d2c2d48bdd201a2ff2a75c03129d30134087c27103b2433c04d847308ea3f6c013810f018553965788191832253948d88dfca9cb) (ReplayFast.packedGroup 6 0x51b4652934729c2336440c94c2836b00c47b3418f808203b40da83f50fe2063c00980370fae47ec74c877b1d323a5c1fa92cb0926171c0a4825f1c62021ca4692190f4e133c936418f8fe200b41fa8ff11fae063c2bd86bb0ef748a45ee87c68d774d1c1fa8e43291a1e9c2078e970bc609c40ec8baf013607ec192847905c6193c87e418f9fe21fc441987f3094a168c70684a1030247ec0c794550d761d1402b829904e22f643bd48339fae3b2435d82711d2d1fce1fa87c729c2375a3f8c3f50fe2004c01b87d723f61fcc25487c90f8e3e143d4926d099e20cca708dd49067523471c92cb0b8e052412f8fa50ae51fce1fa8e3b0952021c3e487c708e21ea4a70852124da3ad426792d88fe300b41fa87f109521f243e387cb0f521c8c20785e30fe6169429187850ba6222a3f9cfd71fe2523471c8ba9175609c45d7809b1f9a449411e84731f4202ba3f8c4a90fe64d1c3e487f11f0a530c70b47f3a68e3f5c01684a90f921ea420785e30fe23ad47688271175e098c4a9861712b51fc63e587230f9e1ddc0c085bd23f6515435d803d04fe097c9609025054d1f9e274815b28611f5e009801502ea04eca0147ad894206048fd818f28aa015c14c877ba4021d6e2e98ff2836b0104076875b191a01040da80ec8ebb09ec9a2475b836a1d6c01b8c8a8eb70fd47f88fd7268e1d6c35d8751192e48a4a7487c88ea333746558cf104c61d4235dc09b08e64d1c7f881810b7a47ec00e86ba8eb70fd412f8271198e327465f8751810e1b9629486e48d77026c23b84790b3a096c35d90fc8e8b1a6434a859a8e4b098c78942df8d82133c2b941b5806211bc7b340ed808203b421c844108760b7c5848b0718ca06d46a8464b82f613b68288ef700fd0b7e220843b0872101416f8d1500b2127c218843309fa13d427686030c0e192c6378a9f29020fd499e87c90f8e3e14a7094c318be319c6318fad1f7604f419e826f072d192e24f8059086213f4a4080f9247a01fc123883289db127c02c84330bf610c427e948107ea13b491e945f04fe529c62f44ed81f23f6c87a807f02fe2c0482842df887213b402c849f0866201c63880f91fb6181c03f824705bd13b679d91311ad906d607c807f108648f412381b481db343c27680591a2a010439280ec89db03b402084ed07ea12a43e787c71056192c392948d0e8a16949f08d1508ae1d2e2e988e48e8b35ac695871702ea17eca67472589521f243d4926d099e1f2c39187c70f624954a1184e90e330384917464b89521f3c415864b1a2a346c24f85bd267d192e25487c90f5249b43e587230f8e1ec4016819f26a64954a11864b043e03243f3874b01d113b6076804109da006c0dd80590b8e12a43e387b10e321c943a28d4a8e3300b401e84a90f961c8c3e487a9081e178c00d81bb00b200742e391250e8a097c25487c90f5249b426787cf10563e140dd85c70e3235b425081810a6e167431786df0d8209bc31d856f105209fc938471989521f2c39192c101c21f243d4926d099e1f1c3d885c70e3113b627685c707ea12a43e487c71f0a1ea43d8926d099e1c946a5948d1a3e05d409f8fc70ae635047d247259f46469c27492551a8913b62e3802d09521f243e787a91056103c2f184ed0e4a09fc31c85fb0e2e1d140ba813f0a7a518c0b9947f20ce0ee41259121043607f49a98b1a8e8b0fd425487c7291a1d14693472589da12a43e487a924da133c3e385c707ea1c94a468745247a349a3a2c4a90f8e1f243d4926d099e1f2c39187b121151c960ba813f211a02d238cd25509d21462276c4a90f9e20ac2768d1a8e2f127c426464ba4aa508c06487d689db171c25081810a6e02d42ce827f22f50f1e29e81728727511c31d40ed81da31720ddc17520cd06d60bd903c821f4f7417186850ae503de36c870a80ef00cc07b807681db03b40878b0115e2043c0209131036a09f46a0846f1a96174c6a485a514c506d602080f908de01fc12382331f420f9c1fa81d10392168c09e84a50f8e3464a708d0881db010407c85c7021e06d413e8d4108de06ec03f8a6714c6272c18982470466185428e8a6914ca1a64338869d108e2c0438c8fa101da28c20dac1b500810dbe119846f06d7512428e42df965a2cac7d041bb88de01fc52d824705bd06d62e380f902964982087c04101d7013407c90f480830e4c08780eb09da38240208dee82cb185c5d740b98d8215ca020cc95173202e46fe8e13297238a402087210fde4cac71340419c520f24131802d170e2e2c71385a7265604d436587f30fea1fc43cd876109a60dbc1b5900d03760e9c0b280e505aa1dec02090090f0502e66fe80b91fde377a05cd3a31c520d1c016810102c206d439087250fde1d3c3d4875f1c4e4cb4206840f0b4e04a4a338b87171602e426985e528ca06dc361864b078e41f20dad3a31c5205840808347005a389c2d38129170e2e2c3f884d309a206d407280e30e2e01ac00580430ea24cb238bc02d1c5204a43f884d109a62e2c5c385a702c2040410d821d0ea25194809840f0f5a1d7c78e81b728ce0f1c36187170e891d463a8874d0f561d6c3f6840f036e519c2f283c70d863c120dac12900d206d400594db0eb92e666f78dfd192a457c8d38b991bbe150c3d387b11c4216ec8d64b99a972469c016840f0bc64dc470983c904c6)) (q (ReplayFast.packedGroup 6 0x7320eacfad221e402a020c1d5008200bc91e827f262e1cc44158b9883ab0dbc710804104ca38e421e87130bca179c01793170e5a1c8c7e6821d252a0dbc1fa93170e5a1c8c02280690e521ec4398882101061e14941931b24aa154425e86a50d2203240ea870d170e45843a187be83ab0b0c0ea4fdb827e14f4a3f4fcd887a416a71cc36f1c7232527b8c62d10461ccc98b47f1824a3dc43f846658cca3c16281851a9c730dbc6fe846f009a03b266ac1251bbd31462dd84fb252d2b160928e290316377a533c3b707e114b62968784911714f409047f1824a459a06fc4fb01bd0dbe020802f07ea1fc421c844108760dbc4458ccf00b2127c2188433100e181c27e85fb19aa299c5628bb38106023439887290e5620ac3c287c90c6e15f42554ac595862b1412f8267197a332c0ec92f705ae0f7c07d90f094cf32bca4d923c946342d43e7488b86de1fc421c804d18a2127ca40843109fa222c07c8fdb146201fa445c0410fe210e41b78c5107ea3c14445872b0f921cc44158729093e013421985fb010638e2445d48111162ecca4b8e5c911700bc046808b093e01342198607290249bc092888b17b23a3c74b8a671c613c168db8e0c98a31fc421d836f1c0d2f76261850286df01043f88439005e020c1fa8bdd033e0dbc02c849f086617ec13293170e621ca4395882110561f242558f05093e016421985fb07ea3142782c7850c7218bc31b86a50506153477ec6e7253616b2768c2d7065d0dbe02087f117ba10e421d9471005e207407c807f04360dbc91e827f04ca3c8a1b7c21b01f201340178265262e1cc439587770f920a9413f80ad02fe12ac2d1824717d20dba5eec0410fe210e401793170e6220ac5ee8e5380b2127c219923d19bb17ec8404bdd97ba52cc3f84c4d8876324a5eec041005e4c5c39587c90e6220ac39487f10872020c1fa804d17ba127c8db84330bf6313466e8e691c7331442554cdd805e4c5c39587c928ba46dc7004c518f0a15f431b4c4d97ba0ffca4387f108725204a4b4bdd8fe210ec6288e6317ba010401793170e561f2462687f098a32f74020802f262e1cac3e487311056208439482650fe210ec21c808307ea08fc6288e8909561e14316857d0bc6450c31b4c51805e4c5c39587c9189b10eca2e8e2497bb1fc421d8dfb009a43d407a80fd047e00cc02087f1087200bc98b87311042128439587c91056099425585a303b24a0c31686c10bc6187c95481f70bf61a5c163826f0c6e45fc36f830107e21c1a533c53d009a051419e8fc7023e415c0c48015048e5052531c51f28d2188a426cfad0ba6298a3f8c041109a1fc45338bab89521f3c415923d04fe2e6602c871714d317ec31c4a67805e020c1fa8c8d09521f243e387cb0e561ea43d8872301164c8c20785e708e212f42a98e070fb74d44a109423063a081411084d70fb61db2532c14b0ae5298e38587090d5e1bbc90f83c11e411d1e313825681d30324074874725d5296e0ba875091cb0c8c186484d809a239407c87f1109a127ca4084590862210c03f84fd146305fc5b590509397178c31148e5808221343f8802f236e020c1fa88e51d3239742d493ef295e3e2ca0e87c91d1e133c93b92b71d2d23964268459111752041ff9487292d213602087f11c0e37d4a2185e308de00cc11f861f031e075c0ed8608906708fc31147fb8bc61c4a3f8c0410dcb00bc0dad2b1262d063e01794430952178c3e4911d03ed03b60198efc808301040c787d70fe210e407681b50dca52841ff8059093e10c427e84f521b23a523fcc4cf21dd1b9602087f10872063c0da87d701da1b94653843d1ca60ffc02c849f086213f427a90d91c6d1b9602087f10872063c0da80ed07ea1b94009803723f6532c24f8433247a17ec13f94a71c511b9621c81b50ff61fe421e83f50dca3aac02c849f261210cc91e85fb04fe529c75946e5a68e384c13180870fae0764138809b1f9a11cc23a84791e7240d487e82990592195c330910d05ee436402c86e51dbd1fe604383f519da14a43fc8147219e33123fdc7fb1fad1d7601b875c903b00cc7b347d78fae3fc23f8c0ed0082063c3f8881d006e1f5c71b481d8fe201040c780ed1fe2377a3f8c18f01da1fec0438041031e03b41fa8fd70fe23ac42948e95268e1fe669b8e128fe3021c020818f0ff203b41fa875d1c26207429487f0903b1d747098fd71d8e31446268263236209c4676809b005a11cc40e80b3015e178c14c805503fa2eba3fcc04101da1fe40ba8dde8ff3063c07687f90ff700dc6fe47f98082063c0768fd71c4e37f4294808707ea1d7470987f18d96382413192168ef712840c080b48ea34c7419e86bb827a121408e418f9a2e03b602083f501da063c21c844108761aec3bd801300621f5c8fd8ccf193e335438b923d010e14bc3a8477b9fe23d9c7eb8c9f199e334c0438059093e4c2491e843328ea1d4613f85fb23a91aee21d844108720fd435d8013003200c401b87d723f6330c24f923d086609fc2fd8cc90ea21deca3a85a526fa1fe464e83f50fe11d4613f83f52596124c12684870a4247540438c9c8d7710ec220843907ea3fc47b38fd70d76324c02c849f108648f4218843302b609fc27485fb268e1d443bd94750b4a16343f9d0b50ff51fc604384708ef7529c65446bb9fae3d9c7f8857b2612) (q (ReplayFast.packedGroup 6 0x3c8411c8393005e0fd4a2384a90a421f2439587a91f96103c20681230bc6133c2a981f509ae39ec85084790aee3d7432082b289af07d4163812328a2415c9b58f4c844b068c050829d0eda080601783f5288e12a490587c90f8e1f2c3d487b10e46103c20685e7097a1f6c03540bb87ca0aca035c02f01060fd4a2384a924161f243e787c70f961cac3d4882b0e463f2c207840d024a179c25e806b008608947af84d680d701ac03480e309ae1f4c7af80bb044a0804386476d87263792112c8130ee24cd431c8637075a0a2a0d1c2250eda068c662823910b51db611281a31b062b1c3b6802f007e3f54396872300d6086c42dc641267d1db614e91d88aff1ea48944225834600bc2bf91e3053a00bc12f8c8b04720ac425487c90f52103c2f185e70c5207d47ae89691296080c11289c48aff0a74017808307ea43ec01f928b28be412c7ea92951f16216c18e87290e66080c1108ef90f8a1db4052854b100a15fc0d385aca8bf43ec25494290f9e1f1c3e5882b1df21c8c812925c83431f243e387cb0e563be43918fcb1ef206848a050fb834600bc8f1825f21f6097ca2f911d8c820f9415b50fb8472190415a41a3a99e068c64a827f053a00bc6c18ac720963f543948ef91dfe44720d1c02f21f631cc0d191e2a1f7533c01791e30c8209fc945825f04ce43eca5983e51af943ee12f945f1b560f949a882ba958f37f412f826729660f9470941a3805e0e4c32081a304fe097c13394b307ca2b1a0d1ccad23c609fc1338cbf07ca261425493470f92068c87d54cf8c824a6aa57c5fb26dd487e06780fe87270e4ca5786410ba60fbc384870b0d5e515488883bd243e51dc059801d08fe0972a65c1750241531e16482cb04b9395e09b812b1cad52ce11c8641057552be1488392a42b515414a85bd03021d148fd805709424852979c31f25e54856900910d07d24852a56c63923cb20ac8f2535184364d42a55c2910569529e1489454a947489c1f18291056152860bc908e8f030e5c3c08390a937007400b8078a92f3c742b2549580a610d2a42c5ed28d151b636986db20aa19ac26c84f5211a133400d8430a8d3180c89d535f846e4d7aa33c83501155196114828d05611c7e01f871e8abf148c2af545f84ce369aa23c08323e347c425454439df21c8c92e5403a40214729b8c7210e6e49729b5c1d91e72095423c837b0aed29962e38a64a68f12a48f980a8a68b09ac158533f84d20ad2991c26912b54c26134825aa56f14dc98f529b88ae2642938cd8724c346946c05253881e48662f1909ea3b300bc7ea8bef17e620d2825cfd5209645028d8c23721a546b634a8708a2ff3ea477b517b82f204f419e9004906b00fc394872d1df21c8c05280a7106a01a2833d06703a5459e8a78806a0cf033c0e743938102419c1c98c8aa2c305e486a51438ba63e943854ac989ea1452563c02f01060fd45648ac7095248b43e487cf0092012c3d484711056103420784bd0c7218ec2f385e50c02431635490c48857494c254442788b64daa1d0c13707410e4e845842b072611042138dfca1b3130c2734dc9a2be1a043114427887219041f782391b92097c15985d30e121c2c31186210d2a1abc1e086ef0bba085430491a5084e004c00e82c703e537261f78fd50e6220842e99142884f19041f785d30e161c2435782390c4618842ee85f30c0e19ac36e84f504ea431c15983c124010e4e845864107de0e4c2138dc922ce37f26e4c03f005e3f5494a87290e5a1ec4391806901c2478c26785d30a3e48bc22b84e924ce3aaa213cd79072708e432083ef0726109c12f82b304fe174c38486df0c6300fc9b04427872600fc8458641053a00bc7ea8713252a1cb42f184cf0e4601a403585d3084d0e4e11c908b0c820fbc318825f056609fc6c185d30e121b7c1c94631805e478c11c908b0c8200bc04687130e52178c3d890d90c36115c2fd8dc88857422c32083ef0b9a10ac133863108824582318c42b04ce1734845864107de18c48b0916784be00bc945827f0566086c9aa516181ee384a318c42b04ce422c01786311b5a369c25492b90f92133c8ec46318856099c12f85cd211619041f78239056609fc384870b0dbe1b647098393872612a2215c5cd07de422c017808d0e6220842158439088218c401f8439005e023439687230e6220842e6864107de4b1c20291430e121c2c357915f0436019c070851f218e15b40e68595243d457e31186210bba17e28a1c4390c8208e438590710c4518c6320870b0d8218c486cc5e30c4608e46d6442b805e023438992950bc643643968723005e00fc034806b099e17348458641053a109e10d80e1007e1ca43d8922f0c3613a42fd842708561cac3e484a9223b00fc39687230e523be461a8c39014a3d9441ac0c707560a1c41a510f84fe43c613482b29b934c6c6e450d9805e023439587c92116419c2548daca0cf19041f79066a11719042ea50678472419a83ec47b08ea12d2833c26905753d862708f60a0b7016421850398c7e4c3a812c68f0d2218da80ac53d028a15d2806c63f0c45402e37687088b9f18fc2e78a62a013122c2e49014a007097480190389fe708fc7db4ff188f24c727e6c52922c10dbe23780ec80830dbc0208e088fb31f64072876b044138e636f87069733174c38447bf827e528a3a1c3e7027a) (ReplayFast.packedGroup 6 0x389a15ac26b04ad02468518291012210e40409173080a013405880ad08fe128432082b4a073497c04642b5848a01fc07a8f0d05720f6c12e85c52872065c088929f22bd024604082910c8240e4122802f056a097ca1c85e30122412e39888210c5940e659a947b290604cc21d8ecea02f04840ab485b90b6322215dc2bb02660494654500da8f2323a800d1db023d3d5611b803303b2426c9af4f4f851e3352785c48b16ca16d439487a72149392626c84cc9b23446c0f94cd5846a08a41864c9b851e4da2429c15d10a64cb222ac05308aa50225dcc5c320012ede060811e972704cc70a4b7589e63e6a5b8c33d26b11b6e29e814b067a4b1408f86d30db60084060901704b52d9e83d90fc96cb12642da92b696c325a4028904c96b716f49f34b5782c23642597c4850aed298e0ee825c8ff7115c531471f82ba4cb20d6c45b086106960d281ad0e3d1c4e27c922e8577326c65c40cf80d609143898033019e190c2368f0b12d2014402782bb04be1fec96e42bb96663cb415d40cf80d61c4c0198245019e0e4c0178b2f166a384c1338b56965f2cbc3894b5781221cb43d5925296a719044e5840e966b5224709471396a61c4c2f18b3500d52d4e06782671bed033e03580cf0e26178c59a482f84ea20ba59ac2450c8250e2599c2c7059607ca417c3e529651ebe11b917326be184c41740cf80d61ebc026825f072645f4148847f094202b4998825704b2005c19c8197019e4242322c645261d25a634b86208f5f01ac3d7864308da26423d7c96916661ebc59a40f787ca03da562c4cf09991ebe035802f26be178c20787af0f4e04940998ef916a6377c5628e2696a700bca1e4b3580d600bc9af85e3081e1eac3e584a91b052cce4b48393165e37ba562d1ab158a3f1a597c02f00d64d7c2f1943c958f1f2c2544ac582b609fc05449698eda35e4562837512d237f2562cdfd04be25a409181251baa14f47e3833d02b6047c010825504fe4d1a4b4c02f2562022a472c27f0ee1216e0988c8e905f0a4499f47d3828a3d3a1bdc49706f51e6e644878b8266325a318d31d190d01ae2bf806a8b9f0cf49988255090a4d5a2bfc469207112e623485b9096d0dd60998dfe868b0b1c47242b388d24b720c8c06b032200bc046872d0e464a5426787130bc611a42e7419180d612e412f8643047252ac11c826704be0a7401783f50322022c3d7882f0bc6179c2f2902b06ea133c394802f01060fd41598d8527c2361c23485b9239e49c2159cd7d0a920acc1a281451ae90ace5998b2f0fa50646159826704be0a740178123024a04cc1a2819116ea2dc47aa878b1c2906460ec941b04be0acc11c813302460e4c2bf8f4d28962e445c98b9523564c7419e9371051a121408f87a9017a0644186457f84be0acc0928123053a00bc2bf8b5716a620d4318457f805e46ac19e853d04fe047c7b291210afe1cda318c48b01060fd45ab8b530c610d160ec8d7d166a35d46c28b3128360d1225cc06b04be1e6c24d82910972007412b84790967190c23484b28f370acc133825f07260a740178d791bee2d845b2946716ce2d8c0918125026637546ff833d24b23f1c29e811f004202f4060941b04b6066c31285b523511e2e29e848b106a1e6a1bac03f06e918c69b887a908e214843c5436d88d24032159c25f0eda0acc321823929550ace1c982670eda0a74017836d0c620acc5db8bb928f620d424592230f374dc43d4878b8b864292318c03f053a0dd6017808307ea47f41ba808a86f7114c82443758e6220ac812883485671db411c864302461db40ec825f07260dec13f91ab0566428412a8f4d08f212141ba8e4886f700fc1c9829d005e020c1fa86311eca3e5434787370e7a1ce43d4847110561c8c207840d097a1aa47e485e70bca18e418e820516b61e2c110436d872635da1a2d1ab067a14f4146811f002a02f49c7830c844b0a448d54115811a1cac3e487291df2412c7bc81a7094d01ae08a806b1929068e11c87da822b00bc0d1822506f61c4c2f1808d0e5a1c8c42d806b022a0a44850847f04d20a4489280b4822b0d1411c802f011a1cc43cd9295099e1c4c2f1839304d20a4485081d904aa07d423c84850c4e0cc416781151c2648cc098836d0d821b2c2bb8e26822b09a411c8114868b08e4017808d0e521d3494a84cf0e26178c0c5857b02b609a414890a103b209540fa84850c4e0cc41a28ac506f2377c9b590b91c4d216e0358dfc8fa7020c3e9437b80d60dec11c8dfc86f7068c035885a822b42840ec91ab08f212143128627283609540cb81150616036c1bd81f50bc633543d7437b85920fd416e837906f619aca2684cd1e9a456242dc2671c26097c3edc2910ee11f4e7e687848ee3190405d461b8c82186a112c06b0449154e1488f20844b0e4c6f7406b80d6068c112802f23c600bc1338c8b05224ac40458125191e46ac643422580d6089226bc5c5222108961c98c8880d701aca3942018c82188a035c1a3044a01ac26b80a1053a080226bc23904ce097c1488393053a00bc1fa9447095214843e4872b0f523f2c207840d0246178c267855303ea135c73c936b1d0d135e25487c90e563f2c1fa9447005e1ea42068553097a103c2f387cb0e461f1c3d887da80d7068c26b829d0142107403544d783460164a4082250472099c12f82912736))))) (q (q (q (ReplayFast.packedGroup 6 0x56c0ae816917423fa4617541da29a0294a0e8ae498af0b241668ba91fd2315aa28c26922e5462616582c7231145ce11b91729e0b2d747828b6b28a2512c5c04f459e8a2b2c21f8c1e9e8b11047a2545180b246945cb544b894601aaa18c5671e8a033a782cb6b09460bec17f857b1e0a065c421806b17013c165b5809128962e4478292290f921caca188f2b15d9513623193049e0b3cac7828aeca86348245574f0581222abc099809105fe0bc407f84390b5215ec3348fcb087e1ca439787c11e3a4404267943102b6210c7825431a86213a49738b80a89742ec0a184a30321436e16582cd07fe436aa23c1432175410e2a19042a83f01348ec541d82b63fa29cdc14521754dc602991d8a6d700f4013536985d20cca98cc27112a142ee29e9462822f045c7905097a1323ab282dc12929692e16004800d0f09159e22080ce8aa704d42b344d78316154a112d3e10e51068e1188dc8832301ac04881a31926068c035819109ae345482b8225170a388a82bcf8924112e165c28b810a6e137c2d98fe702463f2c3988dfb1042425a3edc48f09be415c8c0422580563894a2e87f10f9237743958fcb026237ec1128e108347064402c92790346135c0c894810122112c5578c990b52517482d85230fb6325a82dc059093e10cc2fd905b09d21f3c3e3882b0f82420e31c90bb0b19068e02c819124f2135c0c88059093e5204048844b20b610cc27485fb03462bb468d85a928ba1f3c3e3882b0f8218e413f8f2102b650c43ed8d188347016424f844b0866416ca4080910346420c25587c90e5648248d0d0991bfd420e2d585a91c55068e27e844b091e418499084df0346178c2d184ab0f921cac7c28fcb0c5604c409286c11bee507c6ea5057a6324b427b4c5e30c55068e30184f50345135e0488c95032201ac7108d1700b249e40358e2100b2127c226905b09d200ac71484d720f6389c04585a70e521f04a18815b015d135e048806b1c42016424f844d0866180c5c48b8d09ad2bae118904c8fb7118c9b541a387fa123c99084df0be2068a26bc44d231a123c99084df002a17c49b441a3a50a03fc17890550cd61ac42b74191834601ac0488191192202441fa8c9318ba2acc557849f00b200bc067843920b610cc27e84f90bf6181c64c87f11766321c12f826726e2323c12187da8323068c03584d71c32024422081911a29135e5758d130056135c8f184a91bf2099c3e48e0f0e560a448d58f691f95135e02c83ff234238740158b79093e520421c905b086613f430391a71c3e1fc46ed937105e60fac32084d695d70244220802d032212a43e487a9081e178c68689df8472115c100476f85220a2e13587ae834737f4145827503450a2e0358e212106384c14582671a2d0a2e709876f04720a7414881d904d22bac145825493b313d43ec42db85b617cc0fa428b85920284a4080591e424e6c919818b20ae0ef4187828a8edf522468b428b93b2277c4f88203075a0a2c3b78220a6e3415c186829501694b6e31788210f9e418a95bc02b23c5421ea7087c69c9310ec067461b8bc617ec10d861a966708e45994b71a4ee1f249144aef8fee20fc34d44d1899e4c12035cf2b00d6134468b4aeb852207641a182548fb30304724410f864e043a371c43920c11ab601d908689a301ac0488c9509a2024495b44d1a6e201ac26844d384720802268d0991c3501ae035809118ba01ac5b8843b26e20a7401692db09a2152425493530f921f1c3e587a90f621c8c936840f28424954a11867d0bfe1f6497544d1805a10ec14e8aeb15de346425485ab26a61f243e787c70f9650743d487b10e461344269840f238a5084a1185e50bfe039407182210522076413482550ece0cc438e87830d861b8c3565445899e2e7296dc06b1a15479e2a1818b23cd01ae0358b70a43b03048a54b7196e24dc484c8d12a12f123c84b803b25b6178c2f7862b20aa4872a06c71d101617a25b8d371281a2dc4048909919212dc621f802b288a50248f1906b04be099c0928e0f16e2376aa22c43f2416426470e540da6e242646f554098bea4c829f3c5f508c6188a9b8d3711bfa01ac68653998c8203da035c43b012201aa9b8cdf91bfa02449b88c8aa633178c98c53719a1a10fc0158de524164e5c6ff848f09be118c20a801704ce41ac6fb812526e237529cbc43f23c54dc6148826b067a09529b5c48f09be4c8420a85f10bd600549b4d0550b8a19042b7851f0a2a1b3c069866b01fe452c9acc2f3065644429abc01522954d1e12a934588f2189c00b90e4a67f190449153318e622084996c62d0bc64c8296ec5fb0436188295bc43d00d54a7e1359330a52b09e40a0943ea5170cf40ac527188d24e5a4e5c641139548be18f82208acf1b2c2b34b7185221ebe29e814516e102463d78090a44709a4a514f67806a11947b351fd903218b28ecc3fd006a3ea28e7c47d02411fc609280830fe2022c007946b0e510246048804d281a37e28bfc2671d3502467958090a2fb11dc36f85968123024402682451e7d024604880331a1945ce0198b329a7b16ac2d28d3ca2b3143c03f5129a6e601fa87dc291268942e6039917e9ea30fbc2e681d29bc33d4409581371bc14296099947c8123033ca228090a1371b6480a50918da64e62048c291087202440268f0d016211fc15a507b8266) (ReplayFast.packedGroup 6 0x11bc8774ba9810204225d2c09100812e8616482c707c609d41c84b49892204ec8364b3989d203848634abb88c6105a4c1c1790241197612f829104a9042632e8109053a128c4c1804105960b1c1328abb283e2f840198b390e62208411f93f903f12ce64c18abb02120a742518041283e2f84a438481177e1974132808f24ea048ca318ba09577042432e826515761f243958fd5155d2aee25481090cba09944c1843915760ffc02c923d093e10cc7d4827f0bf600a40468adfa16a1cc255dc43902121974132898305922ce455d8bc717d25174622904320c217d45d28c3f0b3e04942d585291dd12aee83184ab15822aec2d5906115bd2ce67a284a8961b1ddc81d4af9807617d40fd465d8cba2bb24c1c65d0212260c57c828515cd2be60848b0d04ca2ce4041898304fe0b34a638479090a2be4398872b10421f243179381095212ac3608b4f0b4615d42b7812309be2d0c832844116922a9c41c8b3c95f3042414e888b161a099459c808f15f22cf2586c983050a042257cc13104de2dca572c7c90f8e1cac77c8e2c93072d74084829d1116097c4c18b3115ca38b405487310e561ddc3e482a715eb06a42554ae58e6e1cf477c872b0eee1f1c04782a7035e12aa4c1c109053a222c12f865d05f60bfc57c8ae715ca477c05483c91df22c343e3938109562c944c1946695cb2b9c0ae8af493074e6c0c9465d9306522432e8109053a2ea45df8c1f15ca2d0c4458fe9009609cc0528c1318af1cf43bb8bf9850a40ea572cbbf00620a7417d82f1009a3eac7d4809b04e62b925d4c109053a128c0208ba9130e2cf25d4c1091306522414e84a300822e7c4c38be8973f10ec599c04b156d2b961f88c13079221fa4c1c1090cba260c560829d09462f842208041167a4aec55bc285245926260208b789307042414e82fb05e2260c1f8865d13122efc60983c904c64c624c4c109053a128c020898784e2222a4c1c03704f60b244b8c09b12d711e481a465d8cba25861398f2891170bf417d82cb05920a6c12a465d82122d7414e82fb05e20fc44458ab71e5209c41268109079219744b08285167919761e4865d0cce0bf416482c700b218244b0896b12e226144c183530c6a261c3788988956f3ca41388bda911704245ae82c9206a2f6c16582c904ba09fc81a865d007a222c560903b0ee61ddc77c87cf20c62fa402c80a71679222e32e829d05fa0bec026829a82132dac782810916b919761fe80391f5104260848b30869f09dc01b8b32841f159c5a19099167904261a7820f02ba04949e381090cba2abc12f82cb059245cc5f4805304aa476413f8be101523bec928465d869e083c0ae810904be0bec17f81010326107402591491c92001401487530cba45cc5f08f7317f1197617e82ff00be222a084c2fb05fe083c0808193069e04940ae808f0e521cac77c874d10aa1f2405291c910a6002c08485210cba2adc25380cf0b462b9460f908f185d2b969b88f73187d2ade1a7820f024a023c32e815d0e523be4052803d2392215417d82ff0202064c445803308722fa44038c00911721b47d4465d841e05741a781250e523be4052803d239221549e38acf234a2b92107c34f11160fdc025820f173e1974015843f0229197632e8ab6973f083c445804b069e2e7c3948ef9175202925cfcb9f011e048c8ed4ba9869e222c724820f00960fdc7f4865d173e1cac7b987c9299d197604282c9059a476c091808f0e523be4052815b2839083e445841d069e069412f820f22e62d8a107c2fd05f60bc4165865d05fe0b24166805f28622b04565825500760ff410741a5805610fc0d092b1094e06947e5488b869e52ac4458ab7174a159c5d0844b1736418482b8ba8911752ac1a7808505f60bfc8ed8123296a1ca43958ef90f92222c5678c57007a0034a6d91a50335536e16482cd283b0484290878498af0b24166941c911700fc9e3914d02b6222c9c08c56a96b048c7e58aae973f2e6c8b9827504be2e7c098808ea95752d45c0834f29b6222c9b88ba1080a033ca558439048a0802445c2c9059a222aa6dc2fb05fe46dc0cd54b597020d3c04482fb05960bfc16482cd16aa476c0ac91b703360484242826b04b552ae3338655059a20e42fc434f869e2bb4a5a94ab0062436ca7494db00962fa2a6dcef9014a056ca7494db173553a613b9172a9b70b24166812108ee4612a55d4b52956536c01f8aaea9b73be416582c9059a0294053815b04fe3fb409054ab869e2bb4a5594db296a3be416582c9156e00fc053827f02a609e412a54dba3b62d52a5ad4ab0f8e52d2a67d381175152d69c08b90a9673ca4798827902a552ae576834f288e2d52a3ec49323090d3e1a7947d164a517ea2f94a38b5651aaa3ec2fb05fe04040c9947ca91300c486d547d82ba0b2c166947d006221b44358027007a029439b8b91290702148f0547d97222abc497c15d1ef21cdc01f80850a521d4c0078470869f0bec17f8101032651f40ae926905920b1c498892f16e60d3c136892ca8fb0bec17f810103260574166947d231e472454f8b1710722c02a3ecef928ce51ae3e384aaa8cf3be43e387371f0a168c2d48b2b0a6e423c58b84a9087610e43ed8b10a8bf3be43a6885295eb056c16482cd15ce2bd40b481210a862caa8edc2fb05fe0b24166811923b6518a7f4c2c9059a)) (q (ReplayFast.packedGroup 6 0x4e0293ed325095148ae29b81492129421601c8493210944be24d880ea1a7406c8d44ccb89f2423c0c18ccaa14f021477c8785014a14849404feb805e44bc8a64f0b89324c5275bc5371e1539ae29e9534999744f4a014c1b82ba1d4c052800f29061cda3dbc03101350f4e0b491ba821b1edc39587c9021a10e4254410d8e5a1c8c39487b10b46306c015810d19960f4c21f804524aa01a4274922a87a71cac3e487290e6220841e98eb6821b1cac3e4872f1e3a169470b85a3025a14a420e84f90a2a133c0868564999714a409686410e52022408080870a921e140ab88a898371ca42d28e170b56168c29480871996306c73591b70102543473c4e6b8e5e3c74394812d0a52021c65894f90aca133c28a950d09f23362665c72b0f921cc4410872907a70f4c9414c1b8e561f243978f1d0e5216ac0968529199639ac07c90ef07a63faa3dbc5ab025a023c04592510efe099470180290f6e397c6588e77047e17d484f47b78102335c84c8cbe87a7306ca70410d98360434a708728821b04b42948087011649443bf80050f8a12a43aa844524fa04343db878f07a5306e2d28e170b4604b400383f707f60fe404587310e5220ac3a690b1216650bc254815b074e10e486a86c30d8e306c853507383ce29c24b8c27112e1412e104829a909717dc52c866b0e2b1a2c0fd436b85860b1438a41998b6614dc27c8807211e4bfc02d81988483412c047422f81f2434c120822f1096060c1b5484ba1a603e43a281d120e60f6403c80df109554de37683bf0b39483623c920c8d7b1af487e5497a92e207a32fc64f0cbe17e2a9ac3ff092e121aa99c30105e60922a98c8531f3d54be8e491f324991ffe09987feaa5b0494a9647f1805e1fc2a35c78528d554b642a872925d11e7e3cf83338f1e0ccaa95c543211d52862de854329414b7e244845d25bd54a699284aaa40b011490255278c4a4242a92c48d26f1528e23b91caa79b01fc03d930380a245e28e5c3fd2396439294cd173025a4c0a7add2991efd29de101829f044129c619293cc94df0824a5148178782205a1e9c3a71e810f3e1e982e9079d28e623e847f0d7d28d67ad8674946728cc5378a350b1629da519ca711466160451c4a718b0616145384d4d9a823a3c6a6549580a6113c01a90f300f614243069494a7df453477c87c708724fbaa91d3ef23e64532a90d14d23e65172a8fc49120d9447e2e9911ea373307c8dc546584d25192986c46926194b8e1fb948ca49f007c92751898b6e4b8a33fc03b23110b5633f82d486670ea419947d98a721f6216dc23d05b527662a289d8aa3b00bc6fc5263a83e498a984c1d926111c5e02c8716a7a30c7c9e84bcd82122f328d4c4852351546e22e9060aa33190c25c52ed893216e497655178a864672a8ac499101d48ae070851ca37f1dcc15247ffa37e1ffc394922aaa27133c3fa551182ea210aa0ed41d10b941a626f9068a5c714dc92451f5807e47d497145bf88ee1662265c5bf0995543e0428ef90f0a00348a6511f87da447aa86c3f70f09542e096815d21621ca49038001000a1d4aa84c1d91b21541e21d9472a1af113c029823f0bea3ef4a13933b08e6435aa82c05301d9540e07c950188de50caa7fc4671fb9214e3e488530f8d450623786208e4f12a43939140a9fb118c31054fb9f6653e636094f787de190488a54f58ace010208ac02b0229481621f9204a39b473431654f18c5a53b67c3885ca9d7117c987519b8912466a5b3c1d916cd402622e93e89773190c5dc445388a6402286ec03521b94f8e236863f27c540ce1379032836706cc0fb54e99dc60854333830ca9b7005400d807a81a30efc06854cf803a005c03d54b587660efc0e843b98772096aa55c3bf0535528e1df9448a9131ef4423478185e60f541dc8780a70f0994748537ba70e029a2efc3ff028614f42e189d9090e493c8d485df0865466e22e937a8feb4404099919b0fea00043999206a90f09cc7ce54678b4a148c2b08f1d0f9a4cf2a29c5e3083550c636f92fea8430a1415354078a860ffca03541d9df2528a429c74f1df2214a9fcc0530866183403d53e5805e0fd4041939b8a521e143949172906b1ca477c90c910694e160a69384a72710e49f45371a4f2004c8c6536b8316167298cd381244b1f24910cf8529851dfe0968fca8eaf05049bf4313809a514a169c15d239104e616981390eae1dfa16ac31305a9476e6a6828519f9437e77c90dea3b33c5c8f984aca36302c41df80aea2b700cc8ad807c86671aac1995173825a022a265c48d27c9035e26580d701853eae01b9220974317149de44b5893612d25cdc10918492b2e9129420841f2e6c0848393041e3d147d58acb005645cc39b872b011a3f2c13381231742304a8b9cf4502120e4c7d58acb21763d927d5c439236204225cdcb9b167a083ea28820f154d2e6e084839305960b2416684a90f921f1c3958ef91f562f848b9922d014a09fc0ad94c704aa121412f826b0242023c5ed812b173545ce01e91d925753eae25487c71df204241c98fab04d23fa48b9827f1eca2b2a7d5cfab217709fc7f4c2cb059209a412a4fab80760ff425487c71df20b2c166936b014d3d1601d823923113c1602c849f0865260e2a182c9059a260a774c441095247cc8644c1f85960b341ff9392978f04fc85d4bbf81f2) (q (ReplayFast.packedGroup 6 0x821aac04d0159043e4b88911123100869ee8009100227d41da8021021e1e5c4b5832706aa07bc1b4896313f2274c50d89ff142e282c2c2898b0dfd258e9ee8021021e1e5c4b589630ce219f45014963801220044fa83b50042043c3cb896b06d224a648c8971124a244637f892886d3043c3cb896b00421c044914355821e1e5c4b5802113ea0ed45028801126a00241b4891106aa1c0450f862913d50d569ee89630cfa0d544da8629139a27c44f185850dfe27b24dac9fd144a275437f8a2292234f7448889ef13ca27c44f186a70666214477789e692233fdc6a6429f853e24421b4c10f0f2e25ac0108a05100224d400483691c060c9c4da89f3143627a414f8a1513b618d43088a1286d3043c3cb896b004228140048327136a0da24f3d02913cd262e3398679144525ae0e2814e8f2f25ac2498a071f2e1e5c34493730066262a503c96b0926281a507c31f2591078e0f181e704a928267098cd7087e3b2a4eaca0f13aa161451249f78a6a3c621aac9f706aa283a4b5c10f058e27d41828fad02a600249b9896b140f3f949b9410f93ea0ed400493dd021e11e4242811d0242071491a8f97002a1a249b9916502b2262e4c58bae93af169c2d28e709317079c04d4971923e243c2c289288f233a042d48ed88dff1a6c29ac7912775043e50280091f824dca010c9f5076a28140048123004204749b984851f8100860108935038e1bfc0918a0500124f7429a810f1316120c23c8971013e004c00b89d693170024502825912e34dcc19381ef00421c040f385130c45043e0918d1d13163f0a010c12313ea0ed45028009021e046408e80211fd9043e091810f26e6164c1b3c03712e107b6091836703d926a6709812f1bbd25066548c6f0256336a49bc47308ee16722c5c58b135225042c089369353160c2c289a893eb0c9c4fa4a05864e0ecc4fac3450c9a0b8a4ebc327004e4dcc01980fe93a307041da81968a6b0c9c29a479983821e621aac35513cd1e5e1938796926b24d44e7c32707de268a4dacff7289d26ae091810f0b25075e0eb81f68b2737842c98d10934711bc07f499f840648bc18f867325e124d63208934931711e4597496393ca27d41aa8a04927311cc21949359f2e1a2432682c70c460f6c118458b936a268c2c58938923709a47fb47dd8196162c3ee4799876a1e62400c695076e0d123ccc49503251e5e0e280fe8ca73e6407f45939bc234240978d188a6b0b8c32980c2892b400408c4369943227e41aa89e8801300249b943678aba156c4cc42cfa45e19bc7ac869a80130c9c1d8800907e2076413493148427084c1678a070b162842167c5850b062822109c9d1139e16044eb40a380ae4b32004c1c50382071c19383b103b20cc49ee83c5059e0b8c0878f5d0c9a193c34483452482433c109825f03ce09a41258535001211dc08d801b043217ec051859f091210e41b483671c2612a43e487c70e561ec47ea8c8f1afa113c2bc8e1086cf10e41b381371b0a389c8f184a900561f1c64b87b1089e15e4711436786ce1e640474369887214d41b4879686db07b448f855712390da668c86cb03db249c4d085591365028e0e281c7021e125419382e30d120db2004c1c107620c9c171864d068a193c109824b038e071413481ed04a2079c12f90cf24821a243298f5d021e4f741638a5900120db41b48703077a15ec2a188990146121a1b4c1c10a6a071c0e281d9078a164c02e83688b27086429a860706d114d602b80ac86d30da421c860f1e6e006c01e80710236150c29a8d671ac6353c67f88011ac914d629a859319c2338c63f8ce5100316948ec4593a56e386a29acebb256e33321b4c61f0bf6085c03d851509d20da42c985351c063ec475e45939ac631a45658d608a6b32447ea87310e521ddc3d882ab00c610a470c4369931a26544c585571aca338c95b8ed880134f7419382e30c9e193432982c714b20ec40e381c5042609a4125825103ce097c8679241068a1a243368f5d021e0b3c07c81c703820714080819f06620f140709289042e02b42bf8607279615ec2a1811b0046121c00487030147164c4ce89491276269c4df80cb063e1f72004c60f13560024051802f1f66153435285ad1006200442085350d3612f44cf40a386d2476c48d8963126a153c05140099f2a00040048a5d23b626544b189351316155c051c0a31a09476e79d803f087a340252ec3f514b93e561fa8f9506d30da479d844129790da64b1836923b54f2e28183bd0a2a183c38152899e6e006c01e805700ba046c29085430a06145421c833108d24f2c1b487979c06384c8ed928886d3345c25487c90f961e5c39183690d964b0463753cb87ea3e56041802f14bb44ac046421387620c9c171864d0d120b1ca6282128453098c1328d58842707040e2832705c61a241d8864d068a193c9208229219e194c7ae81c7021e07649ee80e1058e046c23e848514ba150c79c83bd04fe082410a903d042607dc01491210a2a10e47ca93cb1c060994688542faa1a1e9a9e5c26704c6343a7caca331c2e3e5499281371a354c964f389ef0aae27927caccf11f2a3742890c50d0866140a114c229051a448479c848502354c5619382e301fe1a249e544d188721342857c0f9215d4bfe07c91c2a3fb53848fe527b81f2014c22c927a834300ac0d052818f92) (ReplayFast.packedGroup 6 0x71e321902280130024193892b01fd040e23c862721c9002607c800906de075a039ce7513ae39ca004c3270012075c03981f103d60ba41eb83e502060e041c18371070a0b1c00d8051009a41d44008799092a1a643a281c70426303c14d829285d301cc1938f4900120e041c18031013e11e41b89032853f00bc7bb8410838f0da42b98511279a071c5784293922a0a7c48941d7864e3d2403941c796b204945af4103838e040c37c87010a1e00241b88385068e0a4c0eb883d0f1e3dec174855d153619c454242e9952229ec355924327760ba4080857b13a228fa149ca970aba2a320ebc0090a1e0e14380869b0ce619bc54741c780120d1c1c18701070a0dc437c89fb143a288450f8333107a19bc34d41038e0200241c18371020627ec08184c70e02143c0048383070a0d1c50e8a01143e071c4ee410380120d1c08181d70ca619e437f86a71a46215c42888410f1e3dec17486f90e0200241a393d9148e0a4c54c46ff83ae194c08186f90e0200241b88347150e19e4351923f10ae21049ec8a828ca71c040048371070a2a1437c870100120e14329878f1ef62a6c338c009070a0d1c35582e924864eec080857b13a22922329c1d702061c040048385107a283c54b41d782061be4004850f06e20e141a3865314fe2a5454981d7107a4f5a0ebc6ab0f1e3dec17492432776075c521465382061be4287800906e20d1c3298a7d150219bc9e886a32785194e08187010a1e2a340048347063e19bc48c8d228207131c380850f02062942263d3b900e5040e0048371070a0d1c0814293a4864eec0ebc1010af62742081c6f90e0216ec52681d70202040c4e88a2d145e19cc14941d7898e295452b86730d4e075c91f44c7a4861aac3c987951082216491f8a530ce61a6a0e3c673038d0da67a686ff1a3101d634b861e80e70024193836900120e04039868b0a2201d21b4c3e701fd046601b809680e700241c18381064e24ac07f833706d2046468c800907060e041c2867100e60c9c49580ff00120e0c1c083370ca604641c289290f2e131c68947978c521c04545855d14291bfe68581291a110cde018809685271a6c9e08d22838f1a9c18f93c482330c9c08c81c701fe00241c2838307020cdc3388119038e01cc14986fe8e9304cc1328de68dff1bfc0998de48dff249c31489208ce3257c489855d12a9135621e80ce866f04640e3836900120e0c1b88385068e135449089b9133625dc4dd866f0d4e142c3a489a5066e1e4c3ce92ea89ab00241a3838506e20e043cb84d50c52271226ac009068e0e141b8838100e61e5c3388f190dfe135431489948dff18a44d044d5880e135208cc00907020e0c1b88385068e046448e87968c933c64289d01f0b6104660048383070a0464289458b846e07fa289c00906d201cc2c58265064e19241f285128c93167c32983e31d2d1356422883f0ffa3d7c2f4864909a9162e039800907060dc41c28347259e131c31489b9133625dc33786a70dfe215c42888410f1e4da4964451384ca3af203ac32705260b92039c9cf0a1a144c1b4800907060e1408c8073100201d40e083d50b36162c62c834480eb0c9c4d1407380120e141c18513023224c41b4838106e20d1c4958073012e01d4492879792b2257c4ae87970cee075e42b88410d3501d6039800907020c9c0eb807501fd24c64958009070a0da41c18327126224d603080fe80e70c9c03980fe9263144c237811919a524ae1f3800892530e0c1c28118923b4c94494891d14e924a62ae855b14d524961328d48923b1564536479792be253c4ae866f1a450db61b68622898f26844dd840713290e9e0188a5e86d317141b4436d9dd618621b4c00907060e142b992a307060e141b883690aea11e48194369890a40ca061c0d70186131c28a4293847e07fe81580ec83db0c2414941e3a0f637ba08cc1ed06d9043e7468d73024a396a010c44128e500260048021021e08240f19372821f3d740048369023225f4004897b021e00240ff8942866b1a8c2c283af1df907fe193893500420c041f881c7001225d40048935064e008418083f1033e07042ae8931141e211c40285ad0b0a00244bf86f712f104661b48327126a008418083f1021e070408c855d0cf20d5c35386ff10ae2144420878f05d207fc49a832700420c041f881c112790ba61d3833483ff283c96482e91efe040c4954119864e24d4010830107e2071c4d98327126a008418083f1038224fc087836905820e9c4a58009126a0c9c010830107e207040e281c727ba15cc0cf81ff26e60b8c33686890232433c4d541198ab2046408e801b08fa02bc4dd89c527b61a34379831f107a1e0c0b78d8486d34f744d08327126a008418083f1038e4f744cc810f064e24d4010830107e2070400493dd0ab60da45208a7d074e040c1ab86a71efe1e5442c82e30cda1bfa1b4c10f0ab60c9c49a802106020fc40e0800927ba19bc3cb83689233215c420869c922316141d793c88f2f156c33793d9107e1fac4b986ff86ae348a1b4ca2914960e9c08183570d4e3d6c691410f864e24d4010830107e207149ee891d064e24d4010830107e207140e383690382002408786f712451bce34d901f0b59043e49286c11316043a1b4c93500420024193830107e207040e281c727ba249c3798929123a19cc49240219eba)))) (q (q (ReplayFast.packedGroup 6 0x4c5a4d1d2ff02f6503a4d0cef90f0a003478b499ba53a522c26c90909333260c4cac6990a29262e34c8697085d262698b8efb1e2d14e684a85390a76260e844932092fb123c29c853b2112104c272897c92ff171c29b8cca92fb11f424290550c06178400e843292f70bdc179819a8273156409c492184e207644908bae92ef0c8c19481f88e2b139c2f9871492eb10fc7cf4973828209e47ce49718926027a4b5c44d09ba4b424b1c0d3224125661da819a92ab02948f98f9e929f06648d2849d249d08be23285bd045d162e11b858b299e364403f494b84ca18b440c88231df21ccc78b8001262d250e029845b00f924fe22091b2901b203496b493d8bea118c2cf49318a821ba451c859c925707ec11e911683bf095c12c81df067e4412494c627067e40ca492c68505c5248688381fa832f46c40cb491d8942470248cc2710f6d231e2a69282915f18445d74735807e4a4439a8f16903f47fc40f48ad8bc63dc242cc46720c120ee11c8bae8f473da45d7479d810a1e1237cc1af0ab61e8c91c4679863606bc91892c881b30efc06c4669877e534206ec0dd2555197606680088ba30dfc8e84427848a109a2b0c4cf28a513b62b08051009e13b22b0c07900f608cc77b420f841e2de4199c333096f024c234930e86670ccc5c444af807e475a199cb6b06663cac5b5810907262c045b5867f06672dac084839308be0ccc5738a9f007e110491690bb16010cce22f8b6b05960b241a7826d04aa09fc56084410665117e5b582cb0592117c136867888bf2daca28845f095e12dc1c9810917e112de2578b1f17522daa257c4af28a22daa257c20f0caa2dac049846d048a457a22fcb79041f2dac10783ab8756020441d43ab806a11848228093096e09148ac420f955e083c04985d108be0eac5ae445f85e20bfc07f43ab96d61be410783ab05fe0bec32e819b0ac20bfc5b5820f07560bec37c865d0336117c244809305920b342d184af08fa048433492090b4e1ca45a88bad1df2463a334c669041d15862b086699722117c049866905fe170c82f84df2602145a2b0d2090e5e3c742b084cf2619158609982c9059a44042b085210a5204845d6465d88be122432e47978932411a32ec4990126411a1d5c48901261e5a107cb6b041e0b2c164865d16d61be47a2879d041e0eac560808d0e6220ac3cc939717d11e6602c849f247a113466e843287571be404482cb05922b5c015829104aa097c04683ab0e521e645d382912146515461b92e318a5215e29185a521fd083e5b586f91712083c5b148518296425241dc109171120062dd8fbe8f3b00ac560479982ea42fc16482cd29951e5e22e8f148ba3174422e84b68df3432c576467f85223fa2049c63f0c8219fc049825f17b21be4602804111151be6049825f05960b1c57c467f8df219fc320809304be098c5808bdb111618fc0208bf117c204243cac1471f391be613280928cff024c132809304be0b2c163867f0c2a07ec01b8aec8cff1904049825f05960b1c0f9867f006e2c44445863f008119e69b39184875706445e6438190763f52174c54d2a19024e3208092812b19e47b740938c7e2e241c0821b05fa0bc430886150c2e024c12482e91e0a262455782cb05923f7401d8095082e11e412e827f054a1dd43bb872b0f9e3f548318b1685d30bf417d829b07560ba437c803b0f2a105a37ccc0527162d0a1d5c2fd05f60a6c5618aa7050a1be48df42e9805a11049aa8b30857b11049aa409585d22c1a049c23f02121e5c4c482bd20de2dac0498094857b2c0415e8b6b07561cc439488210eee20ac317878f16791e5e17e82fb283e401c14d879588f2531a3c9c8190f86409441187791df20a144278f1701520a9c9d383a5170a16249da86a9216d1e3e8128ef9050a213c78b80a9054e4e9c35183a5170a16249da90b68dff00cc4c746f9850a0b2c1648ef90f863c5c42e8639007a2b3c2fd825d08fe10ca355d3370723175c40987e90bd10e065c48b6b05960b1c0848391256a2f1c1c0812302922dcc5aa8aed251a090439585e30f9212a43558aaf254e2d8a355c44116c619fc5bc438182122dac1c885cd256a04245e382c716e62d54355862f0c5a1b042f189e10ae6133c1c08aed04fa4a3433f92a90e5a2de455787ab24d90e061c08b628d5704245e38b5510461ccc9468aed24362d8a1c8c1091722024c04a8aed01063ec45b986ab0d8218bc7d988191046208400387330f9e1e14047854f0955025608482c9058e02545b983e704e60e4204acb910212198c32a83470d96530c36e881910421f3c04a812f16aa260c99e8b96812b22b445794e10f0a2d54290946281272e4408486630caa048c37c8aed0276051c5aa86dd16e6021c29486cb2986485c40f83f507ee231c78e8b7917020254049918b0ac91be6091810901063ec40478b730e621ca4395813d10561f245aa933d095212ac29490b1172e10e42d1950d02b643545c046ab85920b1c1f383948cf354343944671946a48e2329c04b0abb0a149bd45138ab61b32263c57d242d1256289869a87574c5c0178be0870b051c7984381806e263a199d2bb245a2cf2174cc0715860a4e21f92b681731cc414f8821099e02e43194213888200b401f84a9245a1c9c9aa87c704060c7477c8a77014a1d9c0f8c3ab018e1e0a0ebc4410e4d) (ReplayFast.packedGroup 6 0xc8c44e831b111e0e94a20839f11410e9648088bb11d2283c1cfc3a5107a3dec10186e685ab043c1da86f10c2227b416a88f711f6234c47782d10692237431a824b11990b5608789ed0c2204e41c7825f076a1bc40d8831f05aa1ad4919824b07a2074444e801f08f61004240859d12c62224450831b073e23ac31a88ca873f1f7445a863511650b560cf839f06360b5446a88df12020d24338439f91ae241c470831106921e7c91c42d58636067c3609441107a20fc4248f7b0efa20c41cf88d106ee286c46d82d511450e7e1f9839f079a0d2443188d9098e4eea18ac2631a7d06c609c810f02b2120c5124139863e043c09c81d3036219b436b868513c622ac18a88a683630c7c09c81b103a6101c087848108f6287c447886911420eb41018fcf17ad0eb620184011f760eb43354407812641f45e643b5863e21fa09cc139076a0fc60498898876b00940118019003e4ec41f8831f10fe21a41a3810f143e228444e83a50cf20ed444343f18dae043a09cc31f021e12040128019003e008c2c9810128c6449c43f8869276206bc1f8887906220d641fe866d0d0604e444343fd804a008c00c801f2762043c2408403080211ec50f866b11423f3c1018e1687e300940118019003e4ec408784810806100423d93dd0d0a221c50f866b0ab222847e7820318b10ed61fe840109cd0eb624080230d6a1b3c08f8d1c869b228443c820310f614d41a643778d060c8a1a6c67511390c8e1fe84010ada139a18fc10f0dfa2262101c3f106ed043e087886f0406226444f83ad10ee0c7c43f82a310e6092c44e866f06990c7e44e889f0cde043c437831f0d3a20f47bd8899149a009400c801f00461bdc38088a12762244443683f1277621ec1258873080e0d941a3836110d20ed41918878880f1a8c337831f0d3a20fc3f58f531dde144c43c8887276621a21d6c0250032007c01182a110fe1bdc38088a1276222741d6831f0cde1a7441e8f7b12224f241f8886c8753153423842cf887a0ea2101c89f021e21bc44e8203059d0fc62bd858106e622221d4c43b19a10dde2c2886c869b0d3443f410f821e226218ac31524890dce20083ff01b6140a194c48108f605e42ce42e1841250d20d8c0250032007c011887f276206c4432410f85c2043c37b88a0821f0b841bb83b10c222934087904b06510dc6076827c8653224c31a8876821f227c170837707620ca431f8093149a11d400c801f08f602c40578041041229bc125809b021e0fc488681750cae4902087c701090211ec37b859708ea0f9c1b88373067a22fc46088a50aea16042ad810e86ef0b8419486150c22024c38086f711420ddc481890511fe238c47c8f19107a3dec31a93bb276e233c2c088b914de23b21bbc61505c20ca438086f711421a8c3088093004a006400f802311262274448887b27620ea478c883d1ef618d4373891110ee16044368a6f11110b865268475003218fc31482e1013621cc24183fd004a2884020913e869b227443d831b0d3a0e7c1a689ee86b70824a5542e190fe227c3148a4d113a23f430a86170c22120c00c801f06360d6c34e88450ffa224c44888790bae0c942f484070d164a8c170807906ee09241048a628c5318a40f3887f113e21e41ad889c8c53185444f88910c5221ca101c40307fe080c10288771dc6224a526c641113123f620183fd0cda19dc33785f911f9292e01692f89367052c4d94a49894653d2523c5ed2245290e249938485db17d417648378b6620da4e9c05d2739118623089d28bbf11442ef4835805620d20c7c43b031d01c603890b88db72f1c36d4a4188f246a251fc969209928e634b94e88323067c0c84a3584d23d52517d44721d9220e1fb8470880f22444418407110d279e0b68dd287471104674431986320e8c4f38203112618444374a2d8d16139a514ce0f1bb604ac6894a25871e00941bf41f9804a006434081f8944711a43cb437187fa120c0128019144240cc1b8939094434e1c6a145938b2621a2175c68309cd089e20183ff1dc5088e11382eb0445287e34a86af1ff928760ad91469437120401181bd202d28660b49146942f012c7f541f98d0a07e21bfc37f04b507c60f88767044128560419064865f48041974a1381f2414a508c147270506b602981ac9013123c26f92e489bb14dc1fe84e509ba2772073c80901cd282e0bc900493f30bd4171934093c727e44f18131026a3462266c013002a13d4266847d0861281e7b0914a8acb4c1477384cf0bc63ebc2b24a0584ca157414280011e45280e01a8465279928060678c628a2719bc3518512876b0ed40df83f093ff09ec7ce49fd8f2618ba4fdc1d904de4eaa4fcd47b1a1527d635a86dc93c727d45c989e31ab927d6a3d8d3293e7013ca6c47838a8612849b543a3818e0e8c3c149f187063d5a4f7d3d51079174618d869e877715b41e8411182220eec2e849ed871641ca4f4c5370ae91f9626f857289e34ac404742ef8d260bbc3f284f0816b458c05a49e78d22081c0f849e58d2e085418649e3826a34424f0c2791de127768cb902693b7021493b928093af43244eac2852325274e01a904493a3174412e49cf8d321472258c47d08ee12c24e6d3bf2679066693f8198938b00bc98b49bb8a561c724dcc3e7222926d626f8a64936717349de49ab88e611f45d049a5a4be)) (q (ReplayFast.packedGroup 6 0xfdca3083f10f8d144e1f9840329fe399a275ce6f1cda10ec25487c91cba3e1411f87a288eb13ac2638475178a39e42408e8688eb131c24883f308ea144c1318491200e178c29a873710b914d67c28f128a2753fc72f44eb87e6100c2758513178a120473c451387e613ac2038b9f177a1202275cd9d1b32366c912946089cf10ec6f5440388063a1a263c3f31aed12fe13186cb0ac9120e42a87c68903530c131879288f7048442e43ff84c60ffa23acbd11b4239ec13190070bc60c6a21bc3bf1eda0a6a212c6bd04b5101e6cc8b9f1ced100e7408b9f1b410fce79583f287ff1b2c232856487e70fcc1ff8f7307fe3ca413983f30072100c203919f1e5209cc798812304be00e40848467084a1b2c2b2852317ae45da212cbbb22ed101e5e9810922ed100e0a98f3087e70ffc0088caf196a0fcc8c18cb887ff128c0208dea87fb178c84243f3803212441fb8abf02120fcc254933d087232ec77393050942465c87143f38f921f1c7c294e12986374c7f78cb087e33684a7082be876b1ec4391925500d2118c83443ad9a7a34ea0f8c7d909be29643698576802300441f981d7a13237920b8cacb040e10fc9a98727063a07c2062c3ff02e1004600883b51a6a2ef45e083f107e637b421f84a923c61f1c3e58ef90e4649741d68d9a80230ed41f883f3053a37b4022843f094601ac0678cf715f62bdc04284a9159650f42159353245a075c00887c90bfe17f42f38289063a12fc06288831f9a1c3a1dac3b51bd50046022843f07ee418c56593530e4e1f24102831d002208842ed87410ed10ed61f983fd04720ed46f643fd87e60ff46f643ff8eb21f8427743b5887e00b41da43fd9cc200b421f8acb26a6186ca1e43f39bce37b420083f307fa0ffca048d2e880310fc01581b487ff37b41f9918307fb0ff421f84a307e206d469a906300821f1c67b8ef910b90ff62a4843f07fa2f045de8e6120c64e8c56587c90f8e39dc2fe8f850f62098c316925525b619dc36285e9101620443f4871d100a20fc27584c10d3616b444185c511e90ff621f802d0856518426787c70f961ec43919255173a292a1f9cded07e60ff46988e73005610fc8f1874920d50ff683187c90e563dbc68543f39bce37b41f9849107ee418c3e487c71f0a0ff46f894e12986374c3ab8de887fb0fdc73394e129860afc72f43f387e6379a1ddc3bb26a50fce1f9802d1bd50fce1f9843f07ee128c9a9906304361f243e38f850f523be41fe8baf0bc6103ca7094c31ba63fbc73b43fd9cc2010442e8d9487e710fc740802d26a650f45c78e6687e300ac0168d34879b04dc82e43cb8a3e0e7c28e43bb84360ed6809943c875b128c1d2c06b1bd90e2e11c902a83eb04f419e947e83b707dc0fa81db0d1619aa162c639291e0a92161c2c3058a1c32192c68b064a0b920f7c38b03dd0e7e343902e86c700b420842cf859e3b042208cce800b012c3a9800522910d7e8f983d286a30d8c1af895e842f25e4491835112d9084600c8211042e009a1c6c3010ddd0dfe21c92e686ef020c463878486e7006424584990b6a121c80d8fcf14810d661ac81251f010d667c88dd2869b016491e849f04fe29a421b4349867a04f4a2d825c86533a44191c2631d350c860a68ba0863f04c4133808e86371e4c31643198e564ea218ac43f1e750b5698f92b2857f3fbc6e9422782662862101c43f192107e6366871b279d07ae92691eb084907a61ae86f8836300b40eb41af909e334a09cc25f2a5104864418736822308e42fc410f850a00bc89c40259c2e384ca338ece80474144311401f85ea0c9451f4019821e006437d889880330c7c43f8019021e00942b688870806100436a86cf003e21e41888023069221ec16481111e8619ac43688a10d3222243ee889c8047043c00c86cf0daa1b6401140258032043c240847510d215c434186d90d9e007c43c835900470fc41fe401f821e006436786d50db2100c20082c70cd60be44924019821e006423a8121013602641c7831f09020094200801f08f6008c1ff887f2762226444e86f10d1a04e443c81f9057e19d435a8111049620f41dd886d0b3a21dc79e888727be0c6444488650a1a0f2a09cc1211132043c23a80190132026c37888a1063e21fc1c7889d004a008c00f93b10d0a48d419186dd10ca221c350839f0641048609080250046006400f93b1063e0a74087813910f20b1c3428a1f213904e618f887f113a0c6c0878675109220c477281e910da21ec0888869035e0d641e74121913206c409c810f0de20ed4090861103d60c7c08784810802007c23d81f9022207442ce837712c62274450886d110e0e9444441f9804a006400f8023069a4ec20f5c31f021e0e3491a8a7103a207ac08880250032007c01193b1113a228443d820313ee2242090c1f9021e06c409c831f09060094090923503a2044412d4121827206c41da81f905aa009400c81f3021e1bc418f84830802007c23d837f02ae0dcc194864f024248cc0e88257044e258c1d68e8f062a35321d6c8c5119222f445888bf074b0c6c3ee437f804a120c1bf4373827206c416a810f0de2055c19489f5024304e40ab81b10902008c50d812106e6146216ac377021d07e608781b102720e3c0fc868113ea184c50d832321de06c20fcc10f02720e3c13e83b50de20b540fc86dd0d42) (q (ReplayFast.packedGroup 6 0x52dc98c8ddb0eae383a3a0c4a31c3a1c9e79380408e37338c61594dc81df03bc6864647973e10ec25487cf10564094016942902e103be07786470e351c76360900e8e37460c6fc464781de124c2a4801108761c6c042804b2a462e7c25487c90f9e1f1c7c2888310563be43d8902505a6058c93384c109de1f7c3c486470d4a18bc1098df5230a322a38dc4a30bee35e2314c273074d0c8624983208bef01ac02044d18a6e1284243430586160c140c98744867f09ac19e934e862717ac77140ef81de34320efc04d03bd081e061903d004e0c4c0ee917483bf0424314818b29320c4a077c011040e077c077833f09a216ac2339305099e17dc7f78df70aa61c3e78e87cd095517dea59941d1c610cfe07781df040e00442d5833f0bee1c0424891851af51c0698c86f99fde35f22fbc467260a133c2d584ab0f921fbca5d8d7481df00440ef82070df21c040778e910096306c719824517ca00c4084918504da11e42fb862681df012c60d85ab00c210ec92d952f2a461f243e387ef0f62499c6ea8df5048a0cdc6fb855301de1f8c237876b04462512380d41d00211be637c87008e1b02448cf8ebe8e03128c37e8ba51af11bf66d480911d211be698c84a30df2158432e8ba51fde3a6a37cc3f7296d1b167548ba51b6119767f78da68ac336245d28e3289a316aca9884d105a64664a5d433784f2050419b433f88ce4c1424890070062013480880790c1a19720efc20700220cfc0ef85608d473fbc70b467982ba477a0efc467260a00c40ef90cb1d2d077e02595211d6a0a745fe84910142042442e869d1df23a7c3e384ab0b46077c87245618ac219e2313c245009604243134679809600c40848bfd1d4e3a5c21d8245230a09b423c8627a45a09fc12c825705620ec400e81dd2829158614e80a10cf23a9a1edc3db20150cfe2b0820683bf189c7f7827303be0cfc36884371261107e018804d083d158601884a31b5e01345d28ea70922119c8039305083f404403c860d0c2a14244de8991083e269a103c011040e37fc35186f9009616ac6608c1b193a1b1465e89731bee1b2c25587c90fde3e142b046f98b5610fc4ba91ef0f921fbc7c28df9283a37546fa89731bee1b3636585618aa6158431546a3802237fc10386a30d991b4e63a8fef18f91b361fb94b7094631e464e806b197a1b1698c8fef197d1a4e3658fde88431a4434984208d7b3fbc66b46b180d635fa351c4a30d4601ac6bc46a392ea1f243f78df90b56118c3519305099e52ea351cdf51baa4c647f78df68d3b315c42e468d9fde336a2bcc723158d081e008843b0d1a16ac92d87c90f8e1ea477c87b1040e00442bc8f2b1af11a3600885790d1a10ec14e8cc717ee2fec0168171809612a43e3922d1df205c48e4468d9e5636ba2bcc43b0d1a16ac92d87c90f8e1ea477c87b10d3a081e042804b2a46255477f81630af2499c0b382070d22322c1fb802d240a49b4161915701dd1a7625180411af11a3625180410cf11a1e00a91dc8d031b7c49b46799d2e2e7c6d74671899e434232ec50f0a1226b232bc13502523282329c08723c118d62f1894a802300446f64629894201340848247046645d405740bb84ea02ea065c6cb10ad0316025808507ee12a42bb922d16e21f243e3828911063be43d885252392108c06580c4803300644f9461b8032277206cc01901b1185e00c865c81bb006406e40cd80320332038c01900e1079600c81e48bff00647d445f980321ac2273c019232d121e00c848683c300640f040278032009a12ac5f51fe5004600884e704aa32247b980351bca17d411f8df11f623edc6f442e99f660ba439445db88ce03b2273c25509ce39246f545d7939618b22c9c2671c05156e11b803306de131c00e8d912055139e12a84e71bd600bc0da8de684ab095468544eb84fe4d0a263c245238511d69a49128880f09e419b823706ce0de47f143f3848a176a15fc23f29ad095615f82550022124c8c28c8884ab0afc12a8f73002232d41f98c770096095415f9393156e32ba12acded057e124c2ad906d029a0fcc2038d9704aa39b215fc2bf21960afc79482731bce11d42ad42bf8ab60afc2638ded010a13ac2c98279066e05046e9852911061cdc77f824511c9164e018804b0212164c5e1824504da50148c281530bae17de21c85db9e1a01ec03f8c9b2605175e23c922d04fe3fe473045938876012c8c284791bca1606850827f245915de84384a889d7012c740843b245a399c13f8403a9e6461215fc55b08060afc6f3440387e6100c2ad84751c061b2c2754403880639ca2b8c5e31075156e0088c8884ab10ec02580311cba48b411f81d904e209fc5d78fe304aa1d1c9d085f3237a0b8a289d49d25421b3c7b08570880f0fcc20384c704c6144c5cf8bbd0ca61e4ca69454d90ba0a1432987930c5a1cf410d85e30a6b20ac31c85fb29ad144e599843b1cc10fc611f8bae857f144c1f8854d010a0afc2ad85351341156e5e481090f8e12a421c8ee7260a136c73189290bed0afe15f85130a9a1566294847a8a9b0fcca7f8d9487e3144c1f8854d1fde006473e83f5050a02146e9852929c227343e291d50f0e1f1c7448e630e7e17ec41584ab23763c5c31d85a302b600f436f823f0b36535c06b81e51fc5153623d85358a520afa23dc08508f50fc61f98d9d1b36) (ReplayFast.packedGroup 6 0x10743b4806b08723b9c982849120da051c0918b49083e35d429483fe8fb31da4044841d00d61e7c794825f169210e477385e307ee1f648fe8dd68fb310e477385e329e11e8e29484be8f3f1da421c8089083a01ac21f879f0fb232341c287a28fb31f5c639479f8ed2022420e806b087e0e14646879f0ed210e421f87a3990e323c294812f097d1e7e3b48439087e022420e806b1dce04ec7ce825f0bc653c464647698aa6022420e806b0fae1da46bc478981121074035855302763cc23b4c089083a01ac2018dfe8c2f0d0c5054553869e124c2a98f270c2d154e20e85530c2e41e41a746178c2e1e246eb46178ed20d3ca5c819f0c2d1da620e80110f3e0d3c0a487890926128c83b8d7b1e661da23cfc34f083a00440a4849320ee012c1a7841d00220524837878909260fdc6468647095238148eb87c91f3a38347c2825f1f4a3e3a3c4c34f297210742a9834f23060d3c0a4819f092615243c48fe501d303a46fc4789869e052483784930f0f3f94645434f8d7a0d3c81b8dfe869f0d3c35e8e1c8eb33cac63e4749828e27fa393d20126251a262d5801088370b9c271868908351af63c3834f0eb240dc6ed43ff87fe35f2241c483245116062bb8c86869f022420e806b0b021c9c35e87890e920d3c1fb84a90f8e52346c292151c551e2639386bd00963c9c23c82770f111af62c084a300821af2393cdff0b031d643cf8581190e191c39345818f0e1e7c793847909462e946ba804b0b011e7e25180411bae2e7c6ba4789a85648b23c3c7591ba91df60488d788eb30fdc2bb47499e56364a393cf2b1ae91c6e1f38e168e1b3f9465e40e9805a01148319353085650f43e387cb043e19f43d8872324aa03a49604701a0de185e20e8553811203ba293cc7b00823332205c43b087e338a204d3392451100e0cf80c4877753cc7f2436b8bea119c99d823f006601343be42d388de4f320f5c02d077501ae0778011021201ac20181eb19e60b4ca0e90991a1d0b4e679810903d600ec2fa82d3087210fc20c8c6f047e1c6c03f42d3809648b414290991aa907ae67982d30c2e16ac25587c71df247240ad8eff04fe058c3e7882b204a02143e488830a4e14843d887a907ee012c4ed8c1b0e0208fc386833f0066185c2d584ab0f8e3be40b187cf1056409404287c91106149c3d887a91f0a1fbc3e883f70096276c205843b03d6499c2fe87270aa61d04784840906d51c9e5858f0912ce4d7a386c04b1a4a2bcc21d81eb26be499c2fe87488c2f16ac25587c71df23bfc13f81630f9e20ac81280850f92220c29387b10fde0fdc02589db283a306c6a78b051a4246ac21d81eb1c06185c933470198ba1a4e3238d128c2f17f478485528817356490c874085a7012c0428b271aca10ec5cf864728c248b46aa8c6f0f921f1c13f87a911063be43d8826903b24d7c29082d324ce1d1c2f185f30bda34ac274840b0e0219aa201c011206e1a4c02586170b56306ca0e84ab0f8e3be477f827f0806381411c8ddb175e3f8c7f785f31eae190487844038b5612ac3e38ef91dfe09fc0b187cf1056409404287c91106149c3d887a907ee012c4ed941d0876191c0f592670bfa1c9c11f840316d21c323a4cf0912cd1c9e21d8c8d155a1c9a386cf090e191c9e78482390e1b259c5d7462784ee1c3230bc693006e042439387491856185c75e82771e4e11e420386270872162a30bcc2b047e012c01b885d0d3a0a1439b873d1df23b3491693611f0a20ac3e384390dbe18e425585fb0b46535c2f1862b0d8207647f189fb0e0e185c1eb92868e931c9c025843b245a09fc20186bc8e4f3874025808508762e7c3239461245a334c57087c90f8e09fc13b82390f52220c77c87b1175e3ce429082d324ce178c2f99019195213a4205870181822b12349c3f71b0a52dc349870104ee1c346ba470187ee52dc6bd87011ae91a4e2d584ab0f9e20ac81287cb0e461f1c3d887c90f521fbc1fb94b70d2635fc11c85ab09561f243d48037087631cc01692528d2716ac39393190d2636cc63d8b3f23891c9e6ba8d7d028209ec08c470d866e156a35ece0b173e3612035c0ef07ee004408484a30e1a1af43a485ab0eb21e1c03594b709561f243f78789265600ec2fa872700762a8c62f8c6702064c723c4c03b1aae31c42fa9319047e3edc70b47878eb20fdc21f8d1b16e2118c4404019806607644fd91ab003240f23bec71b1f791d26077870d1a321af60088749206e16ac1fb84a30f0e01aca5b84ab0bee1f243f7877d2656539c35e8ca28f0f0fdc25189750f921fbc03594b70bee1df49958ddb1fde383a3becebf1ca24c643514757805a50ea3a4d0370e911c36008875701de1c341fb94b7094606446878d092632410c19e8d108eb3128c2fb8d128eaf03bc3868d188e4f119c026823f267601f438dcfb727ba4072386c0110e4e11e424887570e363cac2d5857b094601049c087c90fde1d6498c8693199a1c342948e3c8eb3128c02084a107ee52dc3ac931d0212328c5d194dc8eb3335c8cf8e468e371d5c3938491094601ac25081090946010438d47578e4e00443ac87568ed301047024759a89610fc4ba87c70f624954274849107ee128c02094b71bb616ec8f3475789221d26251806b0946010470e47278e4e00423a0c6cb0c551c9e81b8f270e82128c39383f71c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c3d88ef902e203a41fb840918b6108c042922d239213a48f8827f02b6161c8508f9b18e1031620e801100ea03ac20e801101d2020407783150432031468286471ac9031607480c519e508660748c6f018a316a077d09902e103ae0b88239244501d620e801102e203a41fb80eb00ea16fc077821919f6353c042804b087651848f8922d0f921f1c290827f1f0a3be43d891c924ce056c2c384e91aae16dc16a8f9b0b3611cc79c93431f82097c414862f027e3a8210cc171047e16fc0748219087633fc5888b1310ba03e42a6873721ea097c1148f85003a0144027902b27560c342f183d5067218ac36092c4837724a467e40ef81d20c540dd80ef19f6191c6a743158946107418a40ef81d2107400884a903761f243e387cb008a1ea43d88723156e108c67f84e924da508c26780e10b8e146203ac0eb02e203a425183f7083a0d1421c843f087601d479d8cff1aca353c11f808510ba03e42a687eb0e6e1a1c1148d670ca65064692407581d60d1421c843f01d205c41fb803b0bea105c239847701de08fc37f80750806355467d8085009603e43f590f522b6355c815825f29ae431c9d785fb09d241d421482d70f66380c7c29040880705c407580e9068a10fc077823f0bea100c682885d050a14d439e440382e203ac1a2843f01de08fc2fa803b07ee0694042885d0e6e3be47c287c709560ea489b862e868b03a407582191aaa100c67d421989521f1c77c80e910ba33ca0ddc0e918b62ccc63240eb82e203a425180410b0603ac21c843f20c2207463440eb894601040b880e90e9606ec0758c688377128c02080e90e9612a43e387b11a9e2c4c588858302e20fdc56592550bf613a47d18d67291a34942e381d914b605d47ed81bb04520ef41a08015003602f49fe8a3325b607f42f192ef04961b0410c83450e0d1d2e2c185bfa81205c22c1c17101d2160c21c843f103a31722c1c0e9094601040b883f709521f247c285831aca353c2bb94c31a4a296c6ac458382e21da40b885f5007612a43e387b101d20fdc3b7925509d216fc6aa85771a4205d423184170e9611cc2c18d568b7f12a43e387b107ee03a40b8876f24aa13a42fa803b0b7e05c407483f708c6346425487c91f0a15dca61874b1a5a296c70b474b8b4a1d2c3f5476f89521f247c28c6f18ca15dca618c5f14b6319a3b4c467103916fe25081810b07118c2de85bf082d153e55b8d0e881703a46348b9f18c9102601e804b2156316a1dacd551ee6353a0bec6d90fc905c607481711a19037e079817d01bd0a4e042843f07ee418c3e38ef90f62472492a85830b0e4d920d2c0e919e505c62058e4902e20a4c20581a506263f2c18f812506ea35e46ea876f1bed0c4e21f92b08527102c0b88df90ed237fc645841d1f120c7c9d6825f0c8209146fb943922820c4c3b841719bf20a4c205829d041e10740088409076a10fc20580c5005610fc14e8bf717f605c2204c08119150a4e6fc840b053a083c20e801108120204402880b0526099c40d92150a9d206e133802b01060fdc6d88daf1b4e45ec9cd8d88900b332490a8c7888131074008829d041e20c413383f71016206c21f8083107e10244028e9e907f020c2048dae90630fdc40582931037020404187eb198d2046291946a876b10fc1da480b90161da41dac02b0769202e21f87688a9f201470b44a7894e10fc04183f7255e1cac045854f08e120161f1935121f51ff61f791128dcb190449d46bd848a175a1dac0450b8e4c8426f84630be217ac4ca9055212a048c7e58729076a1cb2205cdf508161af421d86e48fd749dca2c46bd8d7a37d23f0c5e32a51081e07d80f3209d077e07e80f5009a04240ef82068d7b37e435e840a8fbf16ac09994568d7b100435e87699ee6322a35ec41d0d7a004413287688d7b1f7c7b386bc8fbf35e40f4c2650106012c42e828529e21cdc39e936115ca1cac7c288830eee12ac047862f0d520a9c9d3867703d115360748b0f0a9a33fa3eec0e91a250d5614c817f06a91f6649891048f1300ac6454769a82237fa380c5a5192d1af62008c8a8aa71b644dc440b81d234321ffc27d12b507ae882851e81df3174074c1eb092603a479383ff03d6022420e814901dd0ffe074907f03d503a60f5841d011203a483780ef0417124c48c420383b209c4018823f03ee3f8c2f982e313f20bcc14d8747207e3fda074c0e9087610fc648843927d207aa074c1eb0aa6050c2498fe503d61c040f584930aa6050c7f2841d011203bc0cf820303d6152464580e91be9080e0f5855302863cc20f5c20303d6082c044841d00d6540c21c8fdd08150d3e09d90f68407022420e806b069e04ec867820a83d7022420e806b03d6540c10541eb8112107403581eb07fe080a0f5c3ff04161af43eb876918e607ac6bf4769809604ec916827f07750ffe1058fdd08721e22105c3ff0fb21da421d841d08720224035843f19c630a46158a13009e03e497f820b00621e7a3ecc41d0ed210e4044806b07fe00e43ec8b91172a13b407c830306021d6a3ecc76907fe10fc64b43ff811210743b4806b07fe432c04082028f3f13b43add0ef0eb6431c0c18bdc87ff0ffc3b4843b1bf1080e21d8202883f148c2d2881b26790ffe3ec8089083a1da4035879f08720fdc1ff8f2904be2d2477385e31ece47f46c543ff8112) (ReplayFast.packedGroup 6 0x160e68a812d1bb90e8e76f83a31da915e60c090c28abf004474243dd87ba0fb407c92868433354410c8ec2898b1a5435c866b0992131428d40dd81ba140a2a7c05308b23d1a2a6c1e516ae367a29ac5351b8e3a0c0ae8e508a6b07946cd81611b19149e029842308b20d92277c02d005e3172039c0730b52538a1b2d14f238e0c321b0c4c321d10d461b0835112de0d944a64361922e244c1b0892689830054a6644a7a062384a21fc0d7004d108e34c946e83ff07fc70944218d063d2a0ffce5703fe35ba205c5a9197110269c492d688073fbc72542d585aa48a2200c5ab20590f7e13f80b0876b31fc65192fd19ad0d1601f8226832f065c0574315887248a2189cec32a6238fa16bc21b28710b563e487ef01d5088e7cb90f483ff04bc69441e582d2279a0b8d3ad257a39fa074c6c1222902fe828941480d745cc9038dd2803f05c405f940902e202fc84c806b003e1004705806b003e00ac21f80e9062607fc25340e980d6007c21f840103ca04dc096841d2416004405f81712132380c6bd8a5b1bad007e05f80e9003e05c43718c97017e05c484c822285871ca42d190a6844702fc074843902e200ec2fa841708f201ac00f8222846b24a4882422387ee088c39887290e5620843e48c8d06ee12aa111cc8d04ca3ec40478c8f025a18c20bec221011d03a60be80e90096007c55b8c8c8443323c09b8c9681d303a40bec171213202fa092c5c502f903a6958806b01d2049405f801f00d6216c8068c8f026e4fcc64b41e984ce099470141258572164c04740e980d603a40f4808d000204920f8c12d190d049600f806b02e20fdc63984a90f8e1ec421184e9024a296c643812d291a325c7d18c98824b007c5598aaf024602fc0358171083a0044092878b190e123c29e81f083d3007c0358265191903a600f806b0572323205fc0bf087e07a407481ff095107a618980be81d302fc21f8579044205c4035801f017e07a421f80451f92086c07492231afd0886035801f03d203a425186b083ff01ac7ea802b008a10fc04183f70f8e1f2c77c87b105861c8c210925c83d302fc32380bf00d6392452484011af5077e1f181d90522506c9119465056a08d423f910c817f02fc0ef806b2a0e097c7248a150246012c21d801f01060fdca3087c7156e3be477f91c904ce47c413f8e03020a173c64341df80d610ec00f80cf005e128c0ef41e580d600ac022843f01063f2c394872d0e561ec439187c924aa4c6c7e480692452081418e80c904421d9c79e84ef0a4a54320efc1b50a4d03a664884011c0902fe648801f817e03a40b8841d04d211bc11b803326be3fd432085f3003e0b8a0c7c4670bea07fa05fc17101d242640b880e900d639249af85f30bda09d411b80331fea27ec49481d928360a7422f8b7d20ea19ac0f280bf061a0a343b840e982e208fc0c785f510b203a40ef803300d6382c09b8fb71c0503a603581e9031e077c0b885f5200e11e411f885900d600cc07487691b0a04dc7db8d7c81d301ac0b880e91e9a4c744f141df83be063c0b885f508ce08fc03580f921ea40ac12f808f0e521ec411f80f921ea431c01e914483bf107400881df00d605c4019823f031e17d4111872b0f9221649c08e0a83bf01ac0f4818f03be01ac15c8265011e1ca439587c902e217d421c823f0956168c3d880f921ea00f48a2929683bf01ac0c7817104ca023c39587c90956107400885ab03bd0846108860883bf21641b58d84831f063c70282d503bd063e0b8823f00d605c401981d9031d077e0ef950302e1077e0ef82d700d605c4074841d002204247b581311afe2df400c8e0e85af01ac251843b005e01040da8d7a83bf01ac50a8e0503be0b560f4806a83bf0b5421d8e0505aa10e40b8823f00d6099404787310e5220843d881df01f243d401e862d0bc6431c86094d683bf01ac132808f0e561f2425585a305aa10ec0b8841d002216a421c80331afe2df470f804d03be43d216ac06b0572381450a806a857309942784223a26e023a10cc1371c05069611f803308de03e487a928700a20f7c07bc2d7065d01d609b8e0e80d708640d2804b00d601d40b880e901ee0c5411184a92a4648b43e3827f1df21ec48e4926702b613a43498c71214216cc7cd422381d203dc18a81a50096102c3238ab71a9d03de0d2804b00d601d40b880e9083a0184a9082b9046e11bc111843b1ace16cc16a87371f0a1904a1c8a3f01ee178c2f9862d04be27e216ac06b00ea0694025952101d2018415c8171046e11bc111843b1ace16cc589819f02123bfc8e4827f02b64d7c85085f316ea4062111c29d00ea06940259521010a0fdc25491f10f8e3be43d8816324ce130427787e30ed6088c3208a4e857301d40d2804b2a4205c4019806b0a92067c08480e906de08fc00d82b908762c4c1da8d670d3a35647db89290be617b4503866a85730694074804b0a9d0a4e3679164834b069410cc5bf00d506960d287dd00ea067c25185f681df17144d7406b80ea067c20e806a81d716942af40c5902e0ae203ac41d002205c407484a300ea03ac06280ef087210fc83080811e7503be25487cb0e461f1c3d88ef90f921ea40b880e92812171c04080ef008a49542748219245a4724323829304fe056c6b38f9b214108663d8925509d203a467f926d2846133c38c40ef8952)) (q (ReplayFast.packedGroup 6 0xe740a4906f09260ebc15686e70c96152a373c4570b8e30bc6198dc719ca144c2a986031c2e1884131821b2715192e7f28ee91991152e24981491fca36c2156c01f05590e76714801f03aa04641ce854b103635b46758ed70b7f0994010454b8c96007c6b68c43188e373476b8265257a0fc639887290eee20ac77c8046873b38a400f81d5023201046178d6718663b5c13283f119ca3dbc39888210c1a1c5c123c6071f5a450a0eac0e90a9204640cf85c709be26bc4ce85bf137d05ee13e8d4112b503a60bd824701d2046471481d5073a374476e8ee919e10e7600f82ad08ae32642a5803f0739152e6e385d307ea110401688e723e22a242a5842a8c1b115c07984fd218d0e761428f1726c21cdc36f8f851732530c38d42ad99d637347748ed683ab007c0188a1301f249ec2378051009e3114624879e82f7091c7148119008230cc617801f1dae127c02c8843236205ec38b85d30c0e0752123c0e9023238a412382ad09221b9c22682ed1dce178c6648eb51b0e432439b8f850e4a18b470b825f0f290b161c28e16855b12441ce883e848f00e41c28f31206e118c77385f105ce20fc0f3c49f00b2520460f923d10861c5c8d882971f4206fc306832e81d338a4123878d03ce206c0f3878d048e04640209481185e359c6728f6f0e62208422b871725ce181c27e92831f5a03a20f3c78d048e046416281e71a0e31c401f828513ae25949b085fb0dbe53f41568b9883cf0b14226826512b618746e88db11f624f9c4df82d103ce25b2162c44d25ce3c14a40860709fa0b14595884c858b1134782860725ce13f427a86030bf6520413287dd0076307c9f3821b047a3e84790827f05891f7675a8fb11c2e30047d6878f9f764452123c1190f1a091c1f8864b88b6014c32580f921ea352c30eca0504360a14132894b0bc618742fd8639104e20b4395873f1c59192e6d885f9806608fc2a743f188b6010491e8843290230bc14c82970c95091e93190d7006a36c42a7821b140a352a102c7cf0f1e1f1a0d3cd670082341a08cce0d0f1a04642fc82051c52069c6d1824723061f72123cbd50fc20c6c2f183f11cd1069e714878d023217e410282472306115c4c886a1274600dc70b91b5079206544c2893b1c5e171448681a7135d091e084918310ca0a1412393a3047e385c42c903b0bf65242123c7e1006204246018bff0b8a202c42b89fd048e1b043858a670e0521960298db1101608fc87a943922363f8a42bc5c508b6250c8a0915f1b9203f407a8607258e1c0c1db830c90171714190847d0a4d1f8612f8263074e385a3c6c83f1c5104663f08e29040a17e442b878d02321f76405929a8233225c44a845713221d9c2d586a128d64c6470b827b023205043ee478d9be638a410285f910ae1f843c6823f10b217ec432938118aa3744a1c91950bc6396c18d82630d4521963e7882b1b0e218e142863890b3116c310478d9d523ad41fa94b726321e323f0ce29040a17e442b849105da39a4248844d1dce0bb43f0825f04c63e7475a8db11c2e0504a2f8e3a8fc3178c3f085ab18aa0c6c6e848578022007c7708dcd10ab4c6470b945f1fde39522fcc205008217e48c18e1e8bf301041028e29021217e476e8c331d06007c76b8ea9006e4c6470b827b08ae1c5c973860709fa07649ca4849806246e22fcce29040a0424373839f8922127c22693051dce0164219860325ce0e7c28485f1098b17e428287030d6e131424346e7803e40dc7574205840a38321ced007292a483a102ce2902120e7410283af107e1b9c40dc4571322206c132884908824af45718c850e621ca43c7c9fd0eee20ac3c7484984ca30b46e38ce513fa21247b746e788b65414373884b8b8a09f4293883113552126398882b0eee1ca4616878f1b8d20fe00f8e2490631b641c3870a875f010470f42d78bc60b5a102c39d1c52007c102845713220ebca8287671016504c40dcd67088231c2405ce83088232ea3b3c7671db9149e22b898b035a4d6c27a86070c063eec38583d707c2149a350cea9088233221cece2902120e74247801f1ee61a8422688058b8a1d9699084df231a17ac2f88293132a133433546e792b609946a546a19ada33ac13293311edd167e80c924a873b38a4084801f08c626fc10283af0bea0bb42cf93e7136e186423984db09c608b411e8f190d2e180c3358365107a1a84375839d1ef61b9c4e14205840a00421d7ce691d6a504c6a542059dc2504c6b6404784ca0a144a58a051e2e213c42e91bb274e18e41029337008e0ebc3b24801a3761f9639f85868fc700b4220943c8fbb14a46f147c593b219aa3b8c01f1d711dbe09b841e8ed7268c421476988823e2a3b3c44119e11d5e8758fd48e97147c86c8eec8e330b3c75d46ff827a2eda379c4f5085d047609e811c8af300ac0178ce0854325244c282a112c90d4e4bc89c106a625b2279c4f30af11b8e2c18e228d6311043ab43738a6e0dca1acc08906b117de22b85f68af312842bc44218d2a108229dc49d1001063e11f818e852714ec149469381ea31421cfc699073d1096242842483db0bf40f642e18a7e45b2156c2ad05c119ce01d884a8c8f02144d045df892e177a26ec48f09b918c622b897e8b1700cc2c545f7a4fe253a2dfc6730de516de226897c8b2700dc4904587810a1f120f6c30703d9) (q (ReplayFast.packedGroup 6 0x359467f8c690b4a00fc4d795210ba634d2123c26512b6091c6718dc50056478c1c7c4390c39091e2d2933d134a1f24015872b273e09bc66b420d82e203a404a82471aca4cf43e388950419091e0748171012a091c1c787910892338a1c7c2650b4a50444d2802b1965091e1329481065a30a46718fd500561cc48f1882108723c143068246865b020c2d28523134a001ca354171812a03a40b88ea51a8e0c9602082ad257a1ca475885230c8e36b20b8c1d502e107e60fc8646861f17ec27483ae82e30254074832d02e20e3c1fa83251a7231b46818d6f27fe148c3f241718082358c76c808304ca0c3c0b8432d812a03a41968d17064b15e498b87290ad2020c1928cec8ad3020c106438f9ac63b646e18579262e148c1c3c6470e510cb604a80411ac63b642bc93170e622084196437d889a15a2149c4df091e17141498998868b1c2488883c3039908d6015834482fb174c4d741258bde08d204ac125230605f4092809501d20df400f8e23002251743e48f850fde16a4366944d003e384426794670246521a1bec0e9012a04940be9037003e0df41c38eac87130e1466c438789561f247c294c3003e0e1474e437d803e169475640038006001c3f5417d824a00e48c6817c862307940ca893a83f3213c2c491ba82fb05f4092809501d217747988f290246097c2258ee7260a178c267946703f21994a9441f99e523cc41a3838f07120e1c1be89c112da26144bc867b06221a9c0fc466fa8ce048c09c8f9c8ccb178c2d28daf17ee3a7c325c263063517761cf812482fb474c092c09502fa0494227c01f1a2905f604a801f02fa37ec092c12505cf014c22790f305ce52542ee417d812a007c132817d024a192c00894111ee6388a2eec5090bba509a325d0d70249152e00f8f731ad505f60748095024a05f42a58f671ee6007c6b58d010ba616942918505810a14122eec473086116c630e8dae8a9705f42a584ab0f9e1f1c3bb882b1df23d9c00f8d8116fe2e0c023454b82fa3dcc00f85a51c4505f601a90db07a1049604a80e902fa049400f88950a9600442d4945d135e1f1c2e2820d1ad5152e44a854b18c216a4a2e89af0f8e17141068c6e8a97112c084854b0ad3123c402454b889622541d684ab0f9e1f1c4158ef90a964ffc729820d1a09152e1068d3a875b16a41d64125812a05f409280e8889300ac4d2412584ca007c09280110b5250444d289af00561714674412584ca256c44a8897089209f42a585650b8a20c40924565995a5044663454b912e22542258449021200ac4d285a30b4a16a4733848f0ec9112622590610892102c25587c924ee325a205c5a5081511262258265005617d430c84218bf62eca116d2e70fce3c820bec09501d210840be84c5003e174c11684491ad5142e29188f10a0b23cca35442181d202540be8421098b154c0bd442182fa08b40bd844b0ba60f9c8d6911508421b442f58449164a04648828ac8889316944d7422d845a37fa221c5d3222a41c4210c6232a664442116c5a50f1226920bec03b045a17d4a048463127a105c26d93e708f2086c00f84431a2a007c132817d0e621cac3bb87c905564cf41e28c3f222a2e6432884208887174c1f3843f26850e761328fd5201a023a0bec2651faa05f2116c5d308960bb449e860d08e611e427184db27ce291c11e822d073a0bec33191110dde0f9c2b48702887f1c2c40b8708817f014c27e80bf0a1630ea1e8c0f90ba60f4494b43cd83b2296c21f433b826e3c7c1e6411d82ee0cec08e4235911608d21e5c49f25ce3c1428285090bba13141e542e7a41e11cc01a844f27f210620f3c44d1dce17c424882ed00720e1479882e703cd0e7e01c8c1f073d025604a90371bf90ebe3e087c321050c9677c820d2192373a04ac095089a10140748443281217d4192439d8ba6262c33583af06c90c961ce83251add0e76132841d0739110e1568095089a1074202839d937e26444ad81ef2912110a196c44925050c3e394820d912e4f8204ac20d061e025464a85f508c600ec20b8479127a136c2e993e70c32086c11685fb0d2e0cb458f854b218e03cc9008fad073a44545cc8569102e4d0a2a5c1d901b90cb60158f6f0e521cb43d88723065a3882224c6c10d9644541f38e12865b01142148b3900cd0256156820d012a4c842f882d18b8e15240cf855304fa0b9c4ab895d129a16c480f8674812b3884074830f1c4e325468b852301060252106c40501d2118c10685f505a20c964c88895136e26fc78c88450f76112422193f50e523dbc68b42d188c64184713420d88c608342a582ad12b609f41a38623137e0c94168896c841b0c3c231854b0c32188c10682490c120bdc19686648a970c3c2a58e270bc603a429182ad112a225c8e6454b88c6137c2e285150a3e034c9ac80fe861f0c3c07485650a46152a2b2d1831c4d152e23384912a3e1edc091825f0aca1b2c95f452789b6037486343d18ba62efc01a854f0466014c7b9869909fa02fc7d69115073a43941e884730a4d0ebe7d6839c861f119c18785f510650e763758708861f119c0308405061e11244c8430f855a1ef4423895b137e07be78c869f0d3619d433789b7061e25b40f789c0855b09946a34251a0261f8a08bc2510496045c24341d588b65412074c0e91c1904661f3878e81d338a40ea80e90232) (ReplayFast.packedGroup 6 0x2344d280210e621ca42d48c770eee20ac77c8ab9157a011a262c5a901dd05ee11581ef01d200240bd852d0b8a13144d785a91a5d14b60848265005e40e44ad85a9002209bc425417b845607bc00480e902f613162e289af0b520e3e0ea801083df00242a9838f045603a402083c7003e07bc62d85791a0107be44a83f504ca00bc010808d12b62a945548c7d0e621ca441089bf03de4a0c31687850a5a20f436485e513750f1e00483c702f5102600f8d00871f00242a98307045603a4004838f098a10242bc8c5c8813007c6358d2708821022262c13f1246113c22b899108822a74633835784c60a144b2895b13fa0d5c1258978871f00bc1c781b4892b007c6494307860e0f1c00443b384fe3f4a183c4c500110b9602082a0845708ac2b442a1a9820a82115c22b05ca00240748307297203a411582e500820fd41d9854d092a099463684af1a5112561fa866c876703a4004822b05ca0c1c020849504be098c70987d3067a46ac36c81451f8e02f41cb83b303351256074822b05ca12540b48c950eae345a24acbcb179e32dc69c802d088f09941f8808c860f010433184470543124c8da8143002a02749018f3512f60a8418382491486408424a466380820fd415686630a9a19b633686752a5a475c01f8c6c8ceb34a43ab8ca68cdb32dc3ab8d388cc70ab40208e6502d2198c7e382a101aa1f4a150c19b12b254cc15046639c2609f41e48951204224b2172c22b00120b94074461d88de08fc2f6862285cb0b942b443bf847e250a150c3bf0541125612582a0873328bc10142e585ca0754172846f047e2d841b742e580820b941cc8143088f06542a6893a8733124c83642e588de17141568495083a0b941cc883112b50e66030827d08ea25744a9894d0cea522422342e58b8a187436c85730e161c0c18784e107c20ef437782e50732198c425461d855a0ffa24ace651a8e285c755422b8ad2002424a814909263f9411545ff85fe0bf402f85fe845700242a98e1304c61254115861d08ae275c96e938a8c930bc417e86550492457a30ec02d0292124c2e694c917e22fd428990c913ae1cdc2fd87a9081e16c62f1913a845708ac64a449581d2002411585cd092a31b401f8565050a4d842be89ae892b154c7098263005e023439887290eee20ac77c90c915b22b5402342d18b9a067c2a4855304fa0b444ab895d0cda1252115c00904560f1e11f80330a9e173406ec03301f243d4237801d01b908ae004906f1a8e002483782ad0b9a41bc2a48553045508ee2e6855301f22efc94b8e1309b24bf42818e37027e0f1a115c27d14e6067c5df8a79099e192414f41778456173409f853d02e608ec7d681771ec50ebe86491f309550d7e1af84aa848f133c373402388b203e42e990c70c1a2efc4e784f5004505c686384c300470bac18790e90045002604a80e902e2091c00483af0b623a04a2e87c70f223a9c30e82631d9a3fbc727889729191876a2e87c704e21f3c3bb88c32a5252342f18e4f175e3fbc10d932f1d9916c675382710eba256c1318ecc886f4c64a2f840388063b2a1d7c0e90a46091c2d288970b61002612380e902e2010430e83af0d36007c0048437190615e46e54437806e09c434f895b013632e4131847902d2336c7fc893b1fde10da004c03707ea007c11f80091b42372ca2e89430f8e52346c982a3975e3f8c7f7911a801308fc01b827103b22ebc7f185f30d4e250c0668f9700123fbc0ca81e5146e28ac1518a3c8d4f007c2ee8e868d370ebc30e8041048e05c434d801f0d4e320c6e5802d0fc6110421585e30952133c3e586eb8e461b9e2e987fa8d4f325c34fc02d0fc611045c793548d37007c3ae827112b6098c93d8ece8cf7148c99e86470f8d1996291933d0f3a1f1a30ec041048e0ebc30e8cc71dd236ba30ec3af0082091c0748171044a36bc73385dd86be51721d7c247075e03a22d8c89528d515e6220929a848f02541238e1a81bb147c06e851c848f389c12385698082360a123c0e90a46091c64a856587ea1f948644247812a091c70d4225a4f60892123ce27048e01040b880e924f6360c2918def08930fd43f283d2848f389c1238e2088871cdc05443b788f244fa123c0e90082360c29183f5048d0c3e38583b70e05089601885d301f211bc5df92972936037626180dc82e308940b88095061e0cb600f8e18861f089407481710082113c132802f003e4af44d287310e5216943bb882b1df2310461e80471b9508961128d16848f1f9442e422584ca083402092bd0e621ca43bb882b1df208946278c4b008e373a112c20d01d2099495e83f501060892106c0951c3505c6187820d1a9208341878247008205c40748523267a1f1c3238cf8841b0754106430f848e0104106817101d2099401789a523c6169421c95050b61091e106817101d202541238d650a464cf43e3830f0c8e33fa187cd65267a1f1c29185a5093e116c0d6830f1e09091e0b880e9012a0cb470e420d82e203a4106824708860ebc6a4444384ca00bc95e802112b6478c398856504fa10e441083e70885091e10680951a8603a404a8171041a091c2d28ea6848f26940158cc0841b05c4074820d0082091c1d78c6f1dd234121d7c89507ea1faa0bec5a502f9091e132802f004226948f185a508721874641420d82e20254074820d048e)))) (q (q (ReplayFast.packedGroup 6 0x1fe701807f012a01cc0658d311aaa353c291932b0fda3c7477c87c10f9a02e4632801f1f3e4ffc6a8843926fa33ea065ce0302f639cc92f831e80ff382403f80ca8173007c6a890d71a7d01fe7048e0302f6382a011c467006a13b4180830301f20f443ad4021801203a402080231c12007c0108d3119f635442d4816923ea3194029845b01da34fa010c07f03d24af439587c900425174657407f83d2007c05c845b00a601fa05cce6f1b6a3fac237803d00ff0dc44ad40238046002407480b900fd05de2399436817301041fa820f003e02e467d8d51010a05dc6328441037e34840e5c52f23e106fe220802d003e354458485cd027e072c3d4840d099e34fc2b9920d0daa1b3c52387c482ef101417240b9803e01041fa8e03041e07a495e87290e5a3be43d580b903de048c09f81bf02ee52346c5417782ee327c220926d22de3d9422b899f132507be0f492bd0e5a1eac391872b005e007c2e6804103de3234220924724da082e2f18246839711040e541ef999e0b3c0e58db48173007c2028e0301720b940dfcdb502ee38fa05cc405027e14f40b982e50b9a03e45df929709b2140a03fc0e9008200246db8d5303d200bc60480230b9a1014701820f257a05dc394872b1c823be409f853d02e601fc66887571eca072c0ad827f0e32073c7d689d305a101fe70180411b6e354c0bb8e4103d24af43948c09080a083c05c845b00fe07ba05cc5cd01ba08ea058c0b92579008e020800901d2008c04a807307ea380c0588d3119f6355409a817d810a4ca2058c02f03d240e204ace031d8e354c738852303d2169c19d40238012083c0748e09012a02c4202802282f707a429185a50675025607480091c120254065c17d1aa9025670181e90042025466940b1803e380c10c8d511d8600bc06540958d961dba004c17b00120254074820b016206fc5cd82a1041a0c1c1a0945d0f9216a419085c50a4223c44798470868300440a6801f0d36124c2e2899b0c061c5a183c1bf041602540bd820d01d2002405882a1060e13146e9852f010e39dc131801100b2398401b827103b2009c46180d706fe47c2184c5c50a250c1e10681bf0162082c0bd8009012a0a840a1853d003e1a6c2498fe51d46127c80d8a2e85430a841a241bf801202c4105817b012a08340df814909263f9400f869b1c32210c91e829708ae447c3248fa0837f06fc1068095041605ec00480b1003e05242498fe506123a8a0dfc0090162124c0a4820d012a082c0bd8fe5065a1734a1b86d50d82484429e8173178e136430e84570a5902c60bd8009012a03a410680b1037e131469a41bf81d202540bd820b041a02c413281bf0cea37e20f0c4390bf63c120dfc229037e078400f8d351ab23584a2e83c9076648f20f0c89703c20ae404784390e561f24a2e801119663c14015842083c3256c00f81e1247a09fc12589790cda1cc439587770f920a9ca2e834b1ced078600881311d9506fe0df8d3518d215a467f41bf8cda198c39887290b521ddc4158ef917822ef40238d9a816300242a98341012a05ec183820d01d200242e6835703c2007c6b08059093e02c414b829916222c4c9009111037e4c4a0f0ca29003e358402c8d250a5e021c11488a913d647348f8827d0bc610e497380d703c2188a1abc341012a05ec183820d01d2007c114835702460ae404784390e621ca441588971ca6523472543579452248a1a0c307041a05ec00480950a7a04fc0b9947f178e173400f869b02ea0d0c1a086ef1c32127c82783ed0e110c1e0048553041605ec04a800901d20c1c6898897073a1ca477c83b5219252346c64307827e248c7078d7f16ee0d5a105c009060e082c2b643078ada0834074817b012a0f1c183854d06be1a9c68984ab0f921cac1328f6b011d1a9e00f869b0212006234dd481184519d6137895a86bf198c67f835f1a690f1e10680e902f602541e3854d09561f243958d130cdb37ac18f8e0e8cc712ac3e38ef9134a00046f5914d1afd15b60bd80951bf115362d48dea873346ec2c48646868b065429a893a862309946a1416d8a5e05b44004177a5fa1ca4946407f81f205dc03f420d82f6083215ec02d05790b9602980f921ea07ba115c5dd002107be22d85cd01f22efc30689cf09c2457c11990511f5a0c3c2b6834482f700240bd849325aa07ba0b0cc7702c231d20f7c2e503de08ac020800901d20c4400f8dab0b8a115c4d789910b52110463b4311801205ec04a8041045607bc172801f1b560524249854c85cb07bc004817b092603a417281491fca00240bd80e903de0e64172c04105ca0c421ccc095001208ac0bd81ef00820e6232fd48d19390e660a48493073215362a6830988ae192430e95330c1a154c2e6904b22220fb4124836d0612197c87085128c3b115c3108dc912d2180ca4e454d88ae192430685cd092650dc4ec86c10daa3724296d533043617348259111078a0fb4124836d061207742f1901904ae097c94743998b9a007c04283f507321484a3891f08733007c92484cf192624fc93641ef83de08ac0bd800901d2010429684c5274641bc59d861d073114b60f7822b02f600240748041098a41bc6ca41ef81d20024020817b20de4d2c188417b81d2010411581ef02f614b42a680088ad300fca90454d8b8a26bc2d480110af23182296c265005e) (ReplayFast.packedGroup 6 0xc4c019823f0a9e0b3c017801f064b2e0c5bf844686270b3c183831307ce116c07c85d3177e4a5c8db874b099e130c175868b0e0e0ef41ca812328ce3802189c02f1a8240e42d291b71f62385a183c01f1bf50c0e00f8eac8603098c1328d5a85af1bec9ba42cf859e08ce0118093009f284c02792ff046611bc07c927b0062174c4e7879e81cf039c6d642cf9c362efc2e980f9252e130c16783011a8d0b3e07c82d700a646dc87a82ce85af2e945df85d301f24a5c26182d7060343a4172c5d301f24a5c11f90f5177e130c51692e085af0ab4755810f1b590b3e1928eb284c3007c6a241c384de052c29e8751067a1bfc98e86db0c4a070c52040e78e523be4398882b0eee2fbc5f9804680470b3c00485c101ce09847988123070a2d24837913101f211944e7802308be2cdc5a787a316810b3e00480e704c21704794825f01f2119485790dd139e086c01e80230aba117a130c2cf01cd049601e8f1681cf0494073800902e3007c8db8e06824b039c0b8800904c246dc00f9131162e2c6c23280f9006a0494239847708f24ebc16b825f04c6356c6a281d913f644fc94342d7a36e007c898854b1a022c543c989fd29861b044dc8d5a824b007c6808b151636105c20a85e30636097c1318d5b024a3512130c0e702e2098400442d59882011a130c01f226246dc6c08f73236e007c7118fb1236e099400f8e11048e160c6ee808f0a520e1a0b8c0090b7a46dc16a80e72262007c0b88b1b1ad62c5458b8d010aa61a4c6ad826313fa3514360803304c105c6073801f001246dc70c800905ae154c0b842d784ca00bc073800905aa15ec0cf89a50b5a200c4208bbf099e0a7c2f18f19287229e411f827c85ab00242a481718b7a03e423789cf0e9619542de80f908de2efc349817081cf002407385c101f211944e78b890045039e07382cf801203e42e0906f006211bc5df8693139e1d2c32a868304c311bc88a830f20a20f72123c5c102f203e43a142258dbe4d8209cc7291df21cc44158777186a30e402340e79c1200248db80e701f211bc1128d4681cf04e4004913101ce091c2a98dce848f252c16b8a0481cf002489891b71c2616f407c857b033e039c2378dad044b43d411f8b6081cf09840738123011e1cc4394877710563be4812885d186a011a073c06101ce082c42e8e2084170a1413087370e7a3e143bb928306ba0a9a09cce09001246dc898813922f606fe6ef8e210ab2360a073ca0d01ce271a09cce13001246dc89881391c2604dc13080ef011d04e66818d6929da530a077c7311042530a075c37903f5039e07385ae81d314a42918e54804352043b5400981d200840778009037e007c1cf8e0681d3008407780eb001203a409c8e09003e00e48c68f7327d236d4008929327dd04e60048e0b01de0084074800901d606fc105844b1dce178c03981391e51082e00f8db5002204847018fef062638fc21c8c1b260a002c33841198a5e51aa077c0091c0a03a400480eb023238246f385a90082082c07785a91b720b3c669420b808203a4004802101d604647048de71c1635ec2e285a902d24d2c0ca8a44823303ac00480e90232382410580411cda16949c087cf0f8e20ac3e084570e2e3374116420b81d2002401080eb1c12082c7018225048e36cca90800d0cc9091e1fa823b296e3fbc6c5423b87ea1992112c5a50a4639b46cb821987ea0b42105c6cb0416365c09a841e84171694291820b26561fbc940420b810a39b41fa946a8243148c995950f0fd9046610c80eb001203a47388ebb1d8201046db8169010a148c09091c881d7008400480e9041638240758119007246347054119803e460c76140eb841e382411d844b260a3b9c26d84cf0ba603ac70183e7235a0462075c5a50d961c3c075420b844a0024010820b048e3812150d23d052e0b92123c23b1c12091c150802d09521f8c21587cb0bc6133c37542a199a6124c0a4870c841703a40048021044a08ec70485230b4a0a8410585d307ce46b40a3820f17324454357838d05aa0b96421911f1f410b562e985051b65082e70485a50a4608ec02082d524521f243e587a90e463234016926d04163e3216ac3f5088231ec168c08528d50a867028e03048e1b2c91482d50f96133c3918c8d005a3e342f186e6848f1104646423b83de3822112c225004104662f5811880430024687823b01d206fc01080090542091a167c16923e9091e0f782470db21714167848f09be112c8c691650026133423e8433086213f4942870b07c203fa167c2d11cda15e465742478106083c03982cf0896091c1728059247a520424f884325ce3c148d8827f02b613a427e84f50bf627941f086031f761c1436f87f30b1d0b960018cd30ad236e2123ce730a46091a167c2cf08ae000c7c18990859f39b45da8bb1195e01043b482131b2d0a8611d81bf01d200241504003826616a40019456854307bc22c80530542171416782d18b5226ba167c0ed1cb90a860398e0b0a46020c123c89728d508ee01085530012008407481bf0ba60f9c0cf83471c1616944c083cf0f4221042e889b0843300240f7420d803e35420f7c01f1c0d06fe0048e0880ff11cc23e89b280430024074802100fd032e2d4813128ad01fe03f8e09003e3814065817b9aa2509469f40cb83d250241ff40b98d2e10d204ac20f06f9)) (q (ReplayFast.packedGroup 6 0x193c05387150b261cdc77c85e31f0a1f1c31584ab0752155c44241a3803e36f46e086cb083e371c6d48f2706ce11dc0d14205a69a09e40a38013002e0274239847907c6007c6bf803f2836095c13f828d014e48b439e8ef9087220ac3e38639095617ec2d1843303a6308c90040978276007c136809d012e11cc23b8479002a004c00b811b04ae056c13f8e191afe00fc052922d0e7a10e44158a69086502f603a8f2b0179065e24f805909fa13e40cb40bd817a37aa0d1c8290a75044e29484ab28d61f243e383fb07f21fbc85985631e821b1c0d140bd841e01d405e8112839b056c0d241a38d8645a2089c113125e376a089c01f0a9237046c6905b02b6069429a40bd9e563fbc05e80cd04fe068c13681cd1cc200445e1803703b208e47fc8113290a1d1c0f9847f0be627c4335845721e2182c37941cd84fe007c9c087c91f0a38645be8e0f0e82178c6fc811384da00dc0ec8ff71936044c013805b19aa2eba0d1c0cd04fe00fc1dd81b31cc24e04a9087c71d523be42a18f7902b6046c00d91a4819b00fc0d140bd803e36a45a28d9b1b8236f401b8277270204d436587c9083e3e146e3874103b2178c64d909f19aa061c05e80cd0a01068e91680a708721cf477c882b0f8e18e49c0933d0bf600449b78e82831b148ca8740f9a34a016c02e84570c8203e42dd8f2d031a068c38541bf85b619aa0d9c01f1d45069632080f882730cfc2428348821b04f413585ce81e3115c8d284f901e103e62dd874507b6115c27c908f22ce145429f83eb05d61c2a078c05d0b7a431c1ed920080eb01d46fc407f82b6457203acd13105e01fc6489057192201d400f8fcb0e523be407880111b823d941f786410472443a078c0751f961cac3e48731105600ac25484ab07424cf421c85a3021a39dc70b91611c8d01fe417807f01df128c0c8407f803e01fc8518cde80ff00ac11c9223074239da030d4c3050a208c3bc903a809f00847b980238042013c1c2802300fe0184227407f81de01fc03081ee81df382403fc021009e00d412a8023003e0084027838500fe44c40308265048e1b8c156808e81cf0b546e5402380fe0084233804f006a008c04980f90b7a273c6fe823f21ea17d40d2801d07aa060c0d98f6281bb007c06e407f80c20084233803501f201fc87a916b003a149a03fc061060e01fa06ecd6d1ad619ec680407f804201845df84db01f2174c94b8503009e036c3a18f671c1206fc758404f809e3d9c0104071803e35aa027c04f00c3008401a802300e2153a027c0211ee6018470181ef0046024c7638fb1009e354a03bc49d09cd01c630886151f7211cca134061804200d4011846500c2153c30886151f7211cc85440618046008403880611a2e152c00f8d5b162a0c046808793298501c62328ee70c2a42ba030c0210046024c038801f1c22119407c85d3139e4a5c00f8f7304ca00d4202819f00c201dc11f90f50bea03741ee805129ae15ec30486510e0e16540e68123011e13c439584450f921ee425588031f6216b203bcfb1060501c6010826501123dcc23280f91c2637f411f90f50bea00f4253808f0e521ec407785d3252e451476f402181f201c4010807700660efc0f74077804237d2038ce09004300841aa80e7009a01dc03f8023012604e400f869b103a502c11f860f01e201c481e8f3680430084837807f0272007c073823f006608142a78d60840b0084073807f0272007c11f8033040a153c6e0420584ca007c11f8033040a09bc7db829f0bc6307418d4205847e00cc2a78265003e30746108ecb050a0fc4047820b1c5904e670d807f808204e4073803300420c4c11f854f040a008c837801f1636024c03f4205847e00cc2a7906f0812008c142906f003e2c5458d823f0066024c2e68301040a27f425486c108720f7407c870721ea1b7c01e936080ff01fc2e680dd05ca0692189c139004241bc68b4139808204e40738021004600cc18985cd047e00bc0498265011a1cc4395882110561f242a7801f169a12a4317862d08721b042f183dd0e0e42b4a6b431384ca00bc04687291df203e409290f485cb14dc9d74139827217e407341399b06099495e810f02710a7e2e6845b029601fc95c83e70db206b49ad84c3258a0e6c30192a481cf039c5d28df881cf37e401080e720de34320bbc13f0686495c89340e781ce008401180930b9a0c1c029845b02ee052c03f92b907ce1b64211843126b6130c30886070e0e46dc2708f630a9e0ef41e180170536400a0bbc0230042039c83780931a820c1c017808d0e523be4398877708b6173404183f501f22efc8db89cf09c213642679019053e178ca348f6120aa1b3c17286c517661e142fd852f26b605dc2b042e5977e173407c9297050a46ec15382a502b60f1410d8f6329ae15ac2168486855b2fac5f383f11b55039e752802101ce41bc6a340e7804241bc15680e7257908ce365881f298500861198020859f007c76a402185ca008c049802106260cb4167431380820b9616782e5003e386402980f921ea37e2172c2e5059e0c4c07c801f1ad6014c87a8d4886270b3c00f82e50626372c2fc8dae862700bc00f8dff006608fc2a782d5a62e1ca477c873110561ddc61e82d485cb0c4c68680f908de2efc863836105c90c4e18983410bf235e21a0c313059e0cee00f8d808627) (q (ReplayFast.packedGroup 6 0x145428f84f701fe0bd41218a3e869b4fcc26f85c7091e118c20a82910026005ca3b8f0f08fa11fc84689d10add0c6685180d485d74b9c21c91e506990b66107849f290216dc925844d25ce202427a85f120310a7e1ba8e6683c31cc4395882b0f9218e40f084a881ab000c107835d01aa0b0c16c801f053d0b96990846305d50b6617282d885d717c420a8015002e452c80186b513050b9629b85b308c63f9c3ed812310461ccc7e542d9803e2c6c01f848f2642118c26f85e30be2460420a8015002e452c17289828587007c71140d586ba000c06a41a1834212a206ac0d526e20b6206ad37101a90ad600d87d282b30f8c9b140d5a1320352081d09f1e9e428206ac361041e1274123837f0872262c27c92790026007402d8103239611dc06a82eb28360ad41b4819304fe0c647e540d5807e00ac06a89e302b23f5481c886705850dfe25481a11ccd0d869b88d1885c31274226898b089a123c24e84dd09ce1054968801505c242221aec003041e0a3c189835d003e0d84a048daa86c30d84a048371803e3aba1b0c03f06c254840084361841e50241afc5c709be007c2319321132a178c2f585f11de6415442882671d390d76189840906b300fc00f8b1b1ada548400893f31a4e475c007880d024614e2189c01f212d0a3e0018312812f3f1c3e9828f012d0c4e107837d23410b9636086b50c56400c86f881885b342646d742ad8c8200ac7d98ef30d82178c38582af040103561338e9e81731a6405c409781aa066a001c003012e3232102c4632112104a0f3c129040905ae09d8616812f000c0f780970006381204bc00302d6025a037c06f095905aea40820f089a3c140b584911dce4c142f8860b079505ae251820f03ce15249fb8073089a4b9c27a8f050c0e180c2fd849f00b2520491e88432362065c13f944902d6048c4f18009067a0f847dd8611072e0e5412682d9064e19ac2a386bf0dea26344858065128d079e22692e709ea4fdc78286070c0617ec0f3923d04fe0ab49e9816a855b09fca40820f02ea0ab470185d30e863eec56d920082d728c499e816b1aad0ab6518933d055a355a0b5cadf1f9504d61f38fbb072d026609a812f1ba5025e001816b05ca3ca424880390132025c139854902a5025e0b584911e52083c04b825f0a92128c03990e72a510b96001816b041e113477393050bc6133c1238e0d03af1694337416b82d6075c1b88d0f005601ac39587c906260b949c08d9685cb00ac035872b0f921cc4415854906b200fc8a3815b0956112c2d190d483af05ac0eb802b05ca1f7c6cb42e580560b941898de7026601fc9e343138fbe39d2172c02b0b4a4cf481c94570f8e097c0f481231df20d820ebc16b19f634c401f85ab095654843e382e51aad05ae1af820f06e20d740eb8371041e091c01f802b0106067c6058c0d1c8a0e84294877f025a380c394872d228e0c4c77c87850e46056c0b585a3014e0f9c43e81d1062e3fea0ebc1d706e31694687802b28ae04b46eb435f841e091c1af81d71f62380c74c8ff105d90d7e2d2852306be00ac25594570f921f1c09181370e563be47018fd504be0d8692c85cf05da09fc7b28da486bf33ec042946b0ba622321aec2471b75075e10782471aad000e0eb8003092901d60c88c60800701d40eb90a300050d5e2a4879a862b00f493c411d8eb232c4a2f8ca08007432c00140978896025c982410d880212ac3e487ef191e32649958c888007083c0868315023a000a1aac729068300f4853411d991609d42fa8239205649e2001c11d1932000c644416183ca058208ec315023a51d464c80830b4a4cf41a087c7000e1e121a0c4ab0f921cac8b98c86821b316c1078315021a31c41a08c5f28be0d2e1238c6086830c5462d810d18e20d0463093810f8e3be493c915d068b00f48a942eb84d60cf41754341821a45ec638410d810a1fac99e800d0f8e548477c8c612232029c62f827f02190c5662e8fb1191d0c4e041946b000e515a0ebc07503ae428c12a42ad80560e82102d05b02be044a0ebd0cb03ad01be037862a83af075c102802b074242646fb4205a13234320ebc255040a083c0eb82ad19ee4e043e485ab0c82225444b89af24ee16ec68342eb8206096a156c2eb007e4e043e38ef9055a029a180c69726dd0bae57e826b05d612ac2d18d3d24f219041f2805b07b65002175c26b007e1f1c77c80a704fe44720ebc02b0fbe075a172cef922a64572156c27f04d6447212cc13d2949081612a820f055a091c1028d070b4a174c320850a840b083c1238205165a19043fe826b051e0ce412c4205810a174c3208204823b190408e42ad841e091c01583e30ba653dc32086c1235a2e647d98817077a097c1564259a8364d1412c411d87c6174ca7b87fd235a0472123c44d093a49e427c85bd13160174123818328050b5605680b30036473a156d34704b10a7e84c8daa84ab4264183420b8b4a1ca439587c10f920c54116411d8da2047478d84770415091e24e85bd24f213e484780131f36528a105c01521c908162d288f30fd5068e27c85bb0a2902f6081849d2395025e2a1849d1316467203acc9100ea083c05e8f2b040a025c0d18ddb025e383a0d1c0970346082c00f8df717ca3a8c365841f1d5203c632080f0841700fc0428549006e09dc793847903b2428487e827f0cc2) (ReplayFast.packedGroup 6 0x33a464184a90397127427c81cb0f8d084e00f83f5095215dc3e38ca518ea127427c81cba14e00f48d241b1812a01b40aa8d1d267d025604a806d20f205f6036804300060e4c62e417b880a128c21c83011e7502560218c8f012a01b40218003036205ec1a78c8a82f7325c36583f51e5605ec0e5817f18ea05f465541cb82f63cac6398c87090632620d8c06d012a06c409d81791fb2005486641b18086000c64b80f10d9605ec643817f87ea14a4a7088190fda52fc315417b825e321a078c3f50b0102560368043000605ec0788095036205fc1c98c5b047631c20bfc003008601b420284a32a2205fc79d8825140106c61c980c7803e031a078c39318cd0256001804300da083c0bd80f107ea05fc62f8c71010e0254994417f80060e4c036417b872631ba078c01f07262a8c0788c6a81c7528467440c7a94231aa04ac941025a04bc633406d991a010e07185c5012a000c063844109521f2c39187e3005a10ac33e84cf08ae147c4c980e1258201b402192f2818f128c020801f018e36d2071c0950006128c0714177a4021462071c0411c1605ec6bd4095812a3cac001809501c603bc0bb8011052219043fe81b102fe11fc05941b185220fbc32087fd173251dc1de87d482ef11045d540e3812a03bc04a820f242a004402c8250812b000c04a80e302ee06c40e58d791b0e15c435841cb84da11041fa92cb1b46084c01b93a11ba6021c0e54213a59636520bbc1b1012a038c83c85f70675038e0018441019e038c04a8003041e06c40bb8d0719ee1ac42f1801f1a02277c67c41779a0e2ba422083f5003e12a46808cf90f8e52340bb8cf48363031c00140e38006159c22084a90f961c8c0638cf9003e34043f185e3005a110413491252349031e22084a90f9e20ac81287c71df200fc15e81b1285248b47bc80c7063a0a241438f02812b025479580e3012a000c1098257005a11046bc8d870472404c7c6428f827647da12bcd7904ee08e400f87e30bc640ac9304251a34a0042109c00301c605ee042802d08820fd425491f1085650a43e487cf0aa23e14415862f204a084a071c0e3012a000c0bd8dd1088209446d086b10bc620ec6d7425187ea12a46d787c7069e52346c9417b80060254016844104ae115c0bd823923662d4a0bdc44117f62fdc109826d12a5038e001809501c608e412840e39b5e007c0bd857b088200fc733825717f62fdc91681b108ae13e414482870426039407182ef04da29820bdc17b04af007c6e5869f1d5905ee24e820f02f5080627c85a082f7115c4c580f0818b133c0708712812b000c10780c502f602542b384a3003e2c6c0c88159002102562b38071005a11041fa801f162a2c646808095095105ee00180c5088200b4a1e85e313bd0316001856704c2000c062856708820fd425181911a9234bc2bb95111a3d03160018567005a11041fa84a91a9233e457f8b03012b10ac3e4808504263e1423885510c5d000e062817b003e333c6668003012a334a0efc149054106fe31885f6834b0764494826f037e4bda0bdc0c51c0a03140f781a5284a06940bd80c5003e0b64749417b82f6460c0d241b3889a262c2db859e82f70694062801f02f636d4a128da482f70694a0481b3034a031401f801f041e05ec04a8ec52a420d7c008417b803e05ea0d9c0c5034a502400f820f05c23a4a0d2c0c50006382a062c1a5018a32420d2c0c5051e12520acc1df244d052e03a8c5a818b031479580c50006052c19691830585052e0628003041e432c70e8d7f20f200fc0a5818702b237aa0c3c1430a7a2764249849d09f216cca03924f1f9e46bc520414ba0f200fc2fb8535032a052c0acd5211c3d052e6e98e8323ae190445b41158e7a3be441587c70c6e18e425586df04fe168c792825681ab137c24790e526ae260a062c003041e035408a80c5030e052c25181911bd5052e851801f0056171c34d81a507c6052c0ac41a586263b2a0c3c01f21463b52062c4a3018a064469a4159839e419c0bf823121f5031690a8d430c820fbca7b8b990472031208ac0d50006083c0ac8d7f022a344c0c381a5040210e401f9521036620bc75441b3852620bc0d94293a34a0ad40cc4201807e007c6158ed52a421d9c13591a50026007402e805b1d4e4e3ca0d830c834b20bc73041a18b664db20c3c02b23c612a40d087c70f962f045de9442822b344c00f802b022a37046cd8dbd08ae099c0988ef31f66515c2f186c10b461904100895b055e1c2a08ac4a3007e04541498439034a39dc74d8a09182e08e4a908e1703b209a42d98837234a066427c81870026017464d8ff5061a0c9c28e41a584ce00ac81c85a30c820ab44ad4115807e007c7408ed51d9a099c0988115278e54840ad81a50ecd0566107800301aa3874689801f005605645a28dc11b520c4c6de82db88ae24a4a42831882b338740ac8d1282ef14f409f817302ed05662e3801f02b210e416d8df91c3224a4a428b7d0633052c2e3946d1ec2299216dc5c702b210e40158319069a383a0bbc1d904d2326c09f85c7290a2764520825702ee0a3433582db06190d3611c826713963bca18cd17f29f50c4e13394fa86030c04318415982b20a4e01591e30952099c3e387cb182a3044a2142438c822e6207fd1910c6d0356001820f01aa0c64189834d08c6137c32082930b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a945548265262e26947d987310e52168c41587850162528435285e70bca32142958bb30afa1fdc31d881305021802086c17d09460a7403a80c700820fd40868a9f15422a7462f8c5b024e05ec0b68c70824f0a14043801f07ea2adc8f894ad000201242988533287a4cd42f394d4821b15240cf802f021a04561329317134a3ecc398872910563be4427833523750436017801f09460a7402083f5154e320463a81b5262e10e4394948d06023212063c01f09460a74020840507ea11040168ee90856133c063813f0b7e34042e394a108ae15cc0d38881132226348f886f10afa265a063c44109521f1c774801f09460a74020840507ea16fc5748d0115ce33d4a468631034d01d6251817d053a0104086811500ea31bc62d80c7023719ec6384075822a05f4251829d021a007c02083f5005e046c142807482373204a508c83190a16944d2411582fa043400f811519d231ac9f28ca4822b05f4251829d0082043408a8285010a0fd4277811b18de317c2bb8529139a10e48ea94af18e1046e14283f500eb4c5c4d287310e5220843bb882b1df20ddc03a8add008d045662d8c8327ca31d2086c4a3020f0a740208441005a3ba425487c90e564c5c67940ff9e5601b2077ccb11c2e177463e40758d1e1a4431e406b80de01b4035807501b71b641f286410b8a0c3c888407580d6025403680430006036c6378c710802148c03a821918b501d6251807481b7000c021809500d60fd401780db01de06c4678840b0f16515a077ccb919761004291812681b7128c001804300da0254035819101060fd465c8cbb08022042035c06f00da01ac068c5b3273101ae24e809500de01b40218003041e034421c88071316004c00e805d00d6331c13a941b271e0d92035c4a3087249fc9b785fb100e00f400e84f9093a01ac277915d02b6036c0a580a504d6045206dc35724a2451c395928118ed01ae251806b18c2052c60d8c5e80d70fd4017806b0e521f7ca708dd281a3325c065c4ef18ba47a464440998316210a04ac06f00da010c001820f012a05f46268279269a051c04e80cb1fde1d740a3827901a23cac04c40d187ea12943e3865f1991032e23c801707c616f40e981cf1fa2060c89a920081330f8c2d181d3039e034488e409580de01b40218003041e05f47f7934d002609e40a3809d08e6025421c84310866108c3ae83e3100e3cac30380990f020adc30882b08133067490081c8812b1d749348fef01e2331a037c043092a083c036809500de02640658f2b0926050c29e826d230e005400980170236449c64d85f712f6066c90f830b01b6115c21a86031ec2146a065c01f00da010c0658cd9003e31ac32082672646330a065c09500da010c00180ff020e032c70b85a918ce00bc42d94568197000c021806d012a03fc08380ef019604ac63885a902d251743e387d11df21d840548c6304fe09a411c82b1078a04340db412b8006010c07f806d012a041c067813124a21cac3e4843904ce0904a2e85e309a63322065cc5b190a00bc065410798c232c40678267087232b495e82390e6220842eb40ff813201bc04a806d0086000c08380ff00861274037806d0006128c105843903224dbc403883709f231f465f85fb003a00f40ad826902fd03fe08384d70256068441b86df02b6469422b803d26de02942fd80fe8257316c09880cf04ce090421c8c790bc6201c134838a821b04c462e4107893a0fd46308cb1005e135c63b80cf04ce10e404685b309f20d5440340998006010c036809500de026400f810d020e324a086cf2b032a04346e98cab18ea07942d485c50c822912086cc8907ea021c11d8c98820f025403785f70133043400f809500da010c0018099002232946358c8119b204ac974802f02ba1ca48a38ef90e9a002c054810704fe0cc448d8cc281330254086806d0086000c1fa809904a2066410981611941094662f8c61296231c211dc52f0b5251aa109c19507ea0664a3c92510e561f24109945d1955084e3f88c8502ba1b9204cc003008601b404a806f0426128c62f8c610296057404c84a90f8e318c77c826903b208e4054827f0e8e246c92082b084270264067420b819e319a086c09500da010c001810d01420fd4251814b01de06660418cb11ba632ec297912b251905863f88e16821b025403691a701de004204cc439033101be0218c97012a010c086820f0006010c036809501320584644806f191d03e677c915d068a201a037c06f092a10e41368405093a262c32085bb01f213e440383db0a3a00dc0ec823903e60c9c8a7406f8b561b2c037857119150586036804302c231bc66d864104ce4c8c6634161812a010c00181611962319c0d8c02f0fbd05867d88c5c823b201c27c83408133010c04a806d000604741fa8099195233c4043852f081651aa04cc0991e5651d420083f5024e0b440aad4b718e9049e1688c76813302640aa8127032a243c0b08cbb1956057464241278522026409380ef1971049e0778c61002232ec1059250823b010c04a806d000606c4093843b087209b47958099080a128c2dd811d197232a464183a30397057424e84f9100e4dbc00e803d0bf605fe08a80a4823b10ec1fa811d0d9605fc6e98c75194a072c9c041279e56084a04cc09919b632e40938ca88133026432b8cb08427007c1fa85bb0426) (ReplayFast.packedGroup 6 0x48f413f80a5095210e478285fb0c72027c41340eb9a8636a45f18bdf07e23dba071c08f03e237fa058c27f045902963e4809f8e563f546a1409b8926026a04ad3a101ad01b624f811680d736a47538ea90b4a0eba021c5f10365006e2d585a91ba10056251806b008601b414e80410036025405282850162124c04f8143236a3f9404e801504be3cd4901815b12f6092c8ef921f122a32b40d58908813f01ac0588493014a4b5404f40b1814a0214036829d0946010404a801b008601ac1fa80c7095651ac3e787c710563be442791bb0b1233c465d806128ea3fbc07740a5894601b414e8041008631ca04fc0a500da006c021840507ea1a840b68c9c812b025403581490926010c3c34095812a01b4251829d0082010c035809f027602c4663868d15ba0a741318793063618bc2f186c10ba60eec5d78adb209502c6036801b008601ac33d8ae309021a8a052c06d050a021400d804307ea12a48f894ad0f9e1f1c348882b1df2041c42791bb0b122b8a04fc06d012a006c02183f501e2027c678816d1951027e21c806d012a007c14280850036010c035840507ea19eca3a8ceb0b0e34dc8ea873f0d42385c2fd80a7006e09ec0a3803d1272027a04ac4a300da0a74020801b0086321403583f5012a320c2498149014902563f5933d010e1f2491086d28037010c035801b0212007c0588493012a050c7f28187198502560368095050a02c400d801f008601ac2fb8011194a057466191bb27461cf45868cd8812b01ac251806d053a006c0588041003e010c04a40b180da006c00f804300d6038c05880eb087203dc5668ce909023fbc66c40eb8162006c071806d050a007c02184a9295a1f1c3488ef9020e46ec03f8acc8163006c071806d003e010c1fa80f1087203dc00880b119d1038e036829d09460104021806b01fe31dc641810126321b4a00dc06d01c601ac00d9189099e03ac21c801f0292124c02180f71fca330a071c06d00d6006c0a4849309460a740208043014b3f9463c401b80da010c03580a5050a007c08281790276043421c80e300362b3466184810ea23362086c10500da029400f8285008652b4348810729422b32082c06d014a007c042804300d60fd407884390b7a03dc6748ca50a52194c66188011a6e209c0ad8cd9109e051c340937e81ef201c9b7803d0bf6275478b40f180da0a14042804307ea12a455b91f1295a1f243e3800b0d221d3c77c810723760b0456e8ab5020a440a052c4a300da0a740208043014a31d4a50801f19010296251806d053a01040218c8315562a9c03583f5010e14a469b8c7918fa051c9bf847308ee007c64080a50c1a4ebc1f3805d03fa03dc8a740eb956e000421540a5a34a320204ac5f7190101be290832080db0294037806d01b60252052c06f00d6025429b8320812b01bc0358fef0129006e9b788070bf6464c00d803d22a63f6204ac0eb00de01ac0368279012a010c1fa80ff010a03c421c80a5197232a408680c7023233c2086c01f039633a2052c043012a03c421c80eb01fe021400f83f50fd60434a5b85ab27023294655946b0f9e1f1c403849d26de13e4290882b1df200f42fd80a522e218da086c04301e2025407580ff010a0fd43f58439041e01b420280111ba632ec4038653007a1cdc0e680a481e3025407580ff00de01ac0368279008612a43e38ef901e232e46638ca902ba47b4054800104fe50f41dd891b0bc60de497a40f1808603c207fc04307ea31dc0aa8c8281d703fc03540c78816100467840b1a96e329203ac19705d5010e03584a3088200b402184a9053a1f24020842b1f0a133c05880750926031c0a194a91abe0272065c25f0c5d031e03584a300860a74058804100ea124c96a806b0946010c14e80b1008201d422084a90f8e007c77483f51b5636242fb948d1b6101d622084a90f923e147748075018e361203ac7e30bc63ba403a8daf006e433c138836703b203ac0a9407588823ba403a40b1888200b421584cf09460a740208ee90162052424992d90a4214f41fa91f1010e3f946c440b181623ba46c2844109521f247c28ee9018f530c37c40b1803e3ba422083f50162372c2bb8d8e81631104254802d0856133c3e587230f8e3ba41fa80751b26523422b8dd116b6201c070803d258101d61fa85771ae901ae05880750946007c035829d0082031c6358c5b18c2032c08691bb0e7a3be441587c7109e517436f81a118e104360ad8169106e31c2083c285010a007c1fa84a9156e47c4a5687cf00020124415943d0856213c2f385e5266a12f486240cb8162031c251806b053a010462d807518c2007c6358c6f270219ec3e787c718e220ac77c849d10c63c5c2fd803d21f2032a063c4a300d60a74020801f016201d41fa8083005e09940da9317134a10e439887290eee20ac77c8785204a1484063828507e246ec15381a91571031e6408c770b52321429d90ad26dd01ae00f80b100da01bc035882f198502c62518107008501d60be8075018e04345e380b11546318c0e1817d09460a7403a80c7021a02c40208c5b003e31ac5518a9d18c6115c2e389d90a7a04fc0b98bc718ce098c3c9862f0d8250dc2b9911f08e611e42708a470cd60b8c1a8824f224e0d0c12e801b0f7e1acc21940b18a92067c0178115005e020c09f801f09460a7402083f51902)) (q (ReplayFast.packedGroup 6 0x2f443c9406da60a133c77385e303ad006e00d8015000636c45ff8eb509020b1200dcee70bc600540018f2904be18b4a9488191df2432400d8da2804b009403680150659025601b827103b20252036c06d0e2e029400a8003053a128c004860b115d01b638b860308ae005400f80250d360294078849301fe4b2c0a48a4303be01b41638093042e304a07fd2e709d217ec00a80ff0a9a12ac3e787c7216a1f0413f8f2102b61634297801f002a1a6c5178e3281ff005470f40f188ae4b9c27e84f50e2e181c2fd849f00b20054001801f004a1a6c052829d094603c442191b10012024c3088fa124023eb48778a2d065d03c600a80e91cc200542d4945d0f9e1f1c3e090b504fe08b475340e9802a3aa2012c0a52306118c81b80b7260a133c00f84a301e21f5c1c28f31024600947568015000603a425f40f1803e128c2af80f10d1216a477040f1803e005400184ab0f923e141b883032986519c0918f9d04e6384205bc4631dce0054001829d09461c5c3058008814b005c00a8003014a127405b8063089a262c9b791a726e2180c078916b01ee2b9c6828247220a33dc494931919f903c600b80b7014a469c031844d002a000c07b8cf8816f029400a8003016e03c422b936f234e17dc18085fb13ae2d0a04ac095004d03c60529371016d039e29491d4816f02dc05280150006039c22b80f71afd039e05b80a5002a000c14e80390922113420b85f101ce0e1403b86dd09f24dbc2de8247227a182c17d851d0536531c7cd81c12229039e01c80a5089a124420b85eb093a262c20a810900ee441205bd1a7014b005c00f8d15016e005400f80a501ce3704075cea3002a000c00f8c1d053a00dc9d192c306364e2c13881d92125039e8c180a5816e0054001801f053a039c6e08ed5183a00fc86483af050a120405287370b464d847658f850dbe051c1f387070d8218bc315825f0bc63a8c0ec8baf076e3f92073c0b7002a000c00f903701ce118c77385e3070a03ac7678c3d0c96372a075c385003e00540018dab17ce120474e40e7802a000c00f8f2904be118c77385e32a5218b43448c3d0f26372a06ac4e701a902de00b801f1a2a005400f80b701ce52e475140e7a30602de00a801f016e3b5475180150006007c14e80e70fae1d747258ecb2586021c2948d3704e221c2073c0150006007c6108c1d0946157c34493191d963fbc725808703cd02de250801f0072124423190371dce02dc0c085bd070a1d14a2a8f29225a139c125905921ca024c1a98c18816f007c08484e717da4392052c0151b82000c251855f18364c64201409f802a000c91284aa802f0054001808904ca00ac04680630e621cac41087c90956168c04f8463002a000c14e848f2642137c2f185eb0be2265431986c1002e15bc0849054813f022400a8003014a0994015808d0e561f243948ef90e62208404f801f01ce432400a800304ca007c5a58b470c5a4a0c25583770cee1b0c1fd83f915de226a052c01500060994015808d0e6220840448063265a0294044809f003e02dc756801500060994015808d0e561f2400f933d1c4902de0528089013e007c0318463007617d420b84791c46005400182650056023439587c9267a3ec470b84eb0201005e24784df082a005c83093f30b8e26d42b7827d08490296044809f002a000c7b7872b0f921cc4415882104ca018c00f92b71de64a0c25584390bc61b042d187db020209fc05286891c4502960c087450ef6004c00e8417083211e449b84db09c61b7c31b85fb0bc218647a180930fb1027e04f84a3002a000c14e80eb00c611347b7872b0f921cc4415882104ca007c77992830956178c36086770b46029401d82ed22d60404239847708f209fc140898b148e274c07786370dbe002404991050d7e1c1c1d8836503b225da052c0150006099477985e31ede1cac3e487291df243244048db1267a36ba04fc063089a00540018f6f0e561f24398882b04ca3bcc25585e30b46127493c84f926de004c2fd841722fa18da031c0150006007c04f8c21183a35847b780a500c60fc46e040a59ede1cc4415882104ca00ac00f8c1d18423b5c779810125060a0433b80ef176618dc1fd83f90dc25032031c0150006007c04f8d610af63dbc39587c90e6220ac3bb88210e5a09940158083003e307461092b71de6040494184ab05020a0c36086770b4603bc31b86df27921e0c42f88611c961fa438385e9078a0fec2ec82ab043e018c3b180b70e21027e04f8015000603fc0528cff007e03c46b395211a6a33fc01f80f1156e10e46b3808516262c3c588829d21920a141d789d70cf64d8439b85fb1aca16142be847110d621d41ad861f05b6178c114831a81e300fc55b843901ed029607f801500063dbc394872b1df21f24078810521920292082cf6f0e561f243948ef90e6220ac41082650056007c7799283219212ac08086771b36168c14080ef0fbe13e431b94311b8903c607f809f002a000c7b7872b0f921ca477c873110562084132801f1de64a0c86484ab0d8219dc5a18b450b461834080827f0502274c07780f0820309947798f6f0e622084941867710561ddc00f8639054a087407740ff802a03ac68940f18c6e3eb471c40ef87224cd2075c059093e00540018f6f07be0782052cd9b28ba371a04fc0150006007c75180eb0622) (q (ReplayFast.packedGroup 6 0x98c74e4007803e001c711801f000e000400a80910046128c027801100b2010c0f4941080b3005400080910946013c00386890922013401a8467200e01ec03c93050a1e18544d740438946000402780111aa24c646ad4023803e001c00a8023000202442518001009e0044a08826503dd008e00389611a29005600382c3002a0004251800700220204011401b9a4e45ec6b6401787c609ac12c4015800e005400b801f000253fc6d540178b5612ac3e48f850fde1b344298491003e0004a7f90070bc654a412f8f9d1c6a050474e4015803e005400380171b6a504c6804017802a16ac25587c7000e006c0c6801f0b5600040c7801704be50446b6401b803e0984a0882651d25005e23385f522d650cc2ed90a90a1200f4239850f111a429a00ac255000f0b9c0004003a36e000600a8001002e3242000c01f002e324c00380150006006c1328043013600048c68809005222b2000c001002e1c0464c40438896001c000801b002e00540018043101241842f1894b18f1010e00a800304ca005c06380f718ee50446414007803e005c64980010b46005ca4080070246010c7f38aaf0b6d010e003844b1e0a17ec97384f509fa4fdc00a80030036520402c80430002168c1328017053a128c00480930c0e180c1108fad00ba3eec3838c3b0dbe1bbc31b86b9104e07d439580e2800f127c02c801b07be001a021c0010b460054001801b003e099400b8043196a1a242d48ce919d6123c29b84df00c63f9c0148123082a10e415c4043821200042d18017093e01ac03a80c713b2010c404406b8942042400d8017290248f442182eb013209fc2c884ff000e048c15d848f21a6492a003c0150006099415c808f08721cc4782882b14d1000600080150006006c13284ab000e1f243e7872b1f0a1ddc415862d0c5e023c2f186770aaa01ac13f801f002e48f466186ad19d1000600a80030036099400b84ab0f921f1c3958ef9011a000478b8c7280d70054001801f04ca0a943558638800f0054001801b134a001c041946a803701ac00b801f18d6005c00f806d19d2006c7998010803701dc00b801f00da33a400a80030b5233ac29b93e90642421421c8cd90bc6006a03bc017003e01b46748039002a000c9d28cd904c60ff4a94406d803e005c5668015000601b42d2868919d601dc6408481071101de5698acf0f5901b600f801715a212ac04f87c90f8e33643a783851fde32d46528129010d01ae035807700da005c0588c6f153e0df205bc7cf0f8e20ac05240b180d601dc0368017002a000c08d8c5a80db00e48c6806c814b3be40fc406d802e005400180a508963b9c2f1806d12c202c456e864b19b502c600b80150006169457184811c2d01b600b8c8500da320a052c017002a000c14e84ab0f9e1f1c4158ef9014a25840588cf1073206ba058c0150006027c33d8e16814b005c6428c83089601b203bd37100d601dc00b8c6f014a005c0358077153e16ac1a540a580d601dc00b8c5b002a000c25587c71df20c5478b407780ee026e2268017002a000c12380f7154d01de248849d00ee04242268ee7260a262c8714087810e50b4089815f216101ae2258f052902127c00b801500060a7425193f7016e2a7c63880090c1601ac637848f0b6e25ac968848709ca4062035cf050bf64cf42d287cf0f8e20ac3e080b10c71018e26f848f0a6e16cc8c08fe70d82048c7d3405d80760f32012c21b1fc5006e131927c802f006c03180a5002e0054001801f004a017406e8d01162e0d6202ec01b002a000c14e8025002e0294031844d00d65094176916b08e611e44c58a4701360334042803f2192275c1d7828526c21cdc2fd85a3075a15f42388433085e21d402e8509296a0a6a066c4cf002a000c5738d05220a169429182330375026e00d8063089a01ac8b584db05da11e452384731316509401280a5002e00540018b291656341c6b9803f075e0a142408d3d0b464d8470b8fbb07ce38e2035c01b00c601ac00b8b0106f901ae00b80a5003600946a58d490036005c00a80030cf633ca012c025002e007c00d8d14804b005c00d8063004a5094035809b0b4a346204dc44d1e0a17ec25587cf1056420491e40258036018c2268f05093e029400a8003053a128c01280090126182c968896b09ca06ca012c01b002e009403585a51a9101ae00d80a5002e346a012c4ab0f9e20ac00d879900c5006e0528015003e009400d806b1dae0054001801f1b8219ec0758ed480d701ac01b827101360054001829d00d6009400d80f1130e521401f8457003e0334a9090c913ae0ebc142867b26c21cdc2fd85a318563a0436f8f8501de3b34131937b0c5a18bc10e80e8819b0054001829d00d60094052801b01e2261ca42803f08ae30cc6168edd13ae0ebc14280cd09024d842fd85a31c2e1b7c077c14707ce1c1c7f28fbb08e61bca074c67701dd01ae07f80a5004a006c035849301d20054001803f2a422f945f08e610b8a43244eb828502924d8439b85fb06121b7c7c2913b0bc618b431583230d823f12035c01500d6000a07fc025003603c600a8d7e803703c401280a5003e460c2319037003601b475640f1a306113477385e323a60094052801b01e201b400a80031b5e2fdc18d8263070a3a7a078d305099e3b9c2f1801500063ca4798825f0246519c31694931b42) (ReplayFast.packedGroup 6 0x128c0218023009e0424038809b002a00042518077174a0cea00ac07100460054021807300fa0004251804f021201ec2ee8087013700c41df845b00a602e411f8839175e3f8c151911b01ae44f40d6941508fe0ce481a4087803e2154770407b800208fc251804f0062004422d83bf00f602dc25585a301ea20e415180c280f70004251804f1be501d60f28dd30a5e2002039c071002a008c021807500f60fd403e84a30002013c03984ab0f8e08fc0188087031a027ca4683bf0546390a043c001003e08fc0188ec91d8a517c1df82a31c8901f6021802300e20284043407b8046026a03ac085014201c400a8023094600040278043000e39d473683f50fd601ec73940718046128c000804f008601c403a80a900fa031c066945d0f8e00042518ba507ea001ca468daf0ac24c6432e40cd802a128c0008071000e1b12063c01f019901f60008011109235da03ac0150086008c038807d0152124c25180010062001c03a83f5018e51743e487c71f0a52342b0853d02864e8412f871d0c5d031e00084a3002a010c011807100fa02a403a8ba51b0d01d600f80070002031c03a88491c3101d600f80010062001c6e093a500ea36f2066c007000236a44248ea2818f001c0008dc710923b5a054c02300e2026204dc0071c090266003800109461bf45d28da480fb128c000804f002221246ca40718046010c03e8071013602642ee809928ba1f1ca90800d031a52347f78e42813701c40008629008501c603e802300e202642d484ab0f8e17740c68e968133128c000804f013219ec7334099894600040278e5c80e3008c054807d0b5212ac3e380010136116c02980b9008602641fa80310bba523471893a104be54a42f180708153000401184a3009e379204fc7c7094600040278011003e02dc0c68ec28137128c0008023009e004403e85a90956007c05b8e928133001c1948099013616a425587c7000e02dc0c68ebc8137128c000804f000e39b45de8e81090239da04cc077013216a4a9084ab001a001c00087c70b52116c02980b9016e54a4a4685e300e238f204cc4a30002013c0038dea80fb005401180430132023404d8eb528be01f204dc043013218a40004099802a008c70b808d0132026c9c08eb4813300540118e1701320234255809b8f9e1ddc5fc8e988133010c00a80230132168c2498001006214f40a193a10aea097c3608e9917fe27f204cc08d1c2e3a6471d826307920a1433c408d894600040278e6880e351a451740238002010c0118407000209dc2ad40238046018e3be8000804700040218031084e008c87b812300e2018c00885a906de131c01e915080e30054021802300023c9c2498031084e018c008801f1dc201c472a9531183610e401e8f0080e3189c00040638086018c011c015008600040188427048a01c401180112a4200f479f4071800200c42138370808700042518099174a007c0218d0103aa33e2021c4a30002010c027801500e202340ea822b0419023600a804300e202342ee8d3e811b128c000804f1a5d01c600f80011ada07546a540438002128c04c8ba50136027c6868001008601c457480b1081101c602180010066007c0468d008087010c13a801f02d202142d4800107ea12aca3587eb2a421f1c297803d1df202a413f846f00e202e4058407180e21ebc69340438002548401e804321e902c601983bf053a117c0ec941b22f20a344e9409f802a346a04dc0231a1502660038d12811b010c1df407d9fde38ea03bc007065901d6a2e87d10ec21f3c3bb85a900021164029800707924cbc10d807d01c206e40b48d7e80bb09dc2c540158002128c00a807700ea0fd402091b700ba023404c809b094600040278011003e4c646df94b71fde363a04dc0010946013c8db8011003e517c98c91b7013646dc7084099800246dc161408d82e2000203ac4a30002013c0848007236e004403a808d003e358461194df0131026e7f78ddc8133007c00384371b81023600091b7000e1dc203bc00100ba01dc000805d0062109c183407784ee101c2ad4063800200c49a6806280eb001c167405d803e00048db8d148047020400040158046017403a801500ee128c0208087800201ee9d1803104e24e841014077800246dc00f801527460004084800700224b0c6118eb900ee537c6e04077800e007c60e800100f60c6c2fd85e3057d00560008031274a00042518077008246dc00f8537002200542d981ef1b020a1400f84931d3a2f9c1e4879323be18bc0ae86c11c6a050c2ba4077800246dc03b407b850a218c416882b0ef21cfc3e782a715ea46ea03bc01f092600040848007002200547658eb9184630741e4846f123a3704142879323be18bc0ae86c11c96050c7da40758006000403a803300ee01740118109000e128c00f8d511ac22c6c58a8b19008234040838285087203b411f85b305a600f49b086df0db20f5c383407780ba008c0008075236e01da03cc2631a2101de00380010946004400f8d511ab6358458a8b19008234041428107207610e43b980ed1df2049203ac001236e0982036c62b05be104202ec0d100060172035c4931e4d017602e800100c708dc9af8269008628d47c9943280bb0004a3e826080b31384a724043846e00cc9af82692a11008e000800709460204010400780023dcc00340159d26)))) (q (q (ReplayFast.packedGroup 6 0x4b5c29783f50fc9005e06b801700ce011c01580a1017e05a40b893c7012e049a033c04700564fcc074839302e1005e0688047046a005c09280bf008e08d409b93c70056022c3948ef921921cbc78e80b91eca1cb4391873302de148c04283ef00ce04dc29183930d96543407493f1013611343fc40678176036c01f80e100ce0c5c43e8586802f005c0238135805605c200bc047046a04d40ad829d041e02fc0238017070209fc09c4017818604f412f8016826b011c09a812b278d04d60238f790e6e1cac7ea825f278e048c14e820f0186005e00b833d0dae066409a90192215011e06681b5005e011c5568ab11932324c2238451092e32341c98c89031a4fb464b41b5808e32646488c93092e06d48cd8c88836b1174645803b2a364114a898c96808f06d402583f7010a2ab45588c99192207ac64481ed192e148c9fa84710ee61cdc4138047211632320f6d3f323ae321a0f5c04b010a453439b88830a46322ca8d8c96836b012c050802f03da07ac64c81b5191205a41139147192e025c42d41eb805e012c0f541ed805e012c84581eb931232320c6d207031a1ca20f3c265021d078e244845d0f2d0786244845d25d903562da84990a6e3f3c22e80d483bf136490e41dd88d6191203fc07f1ef1070e7b280a71dfe070c07b41db89b6487206ad4170126122c24c80d483af10f475b41d589163e948c041cd867a1aec1a441cba036266a096c12d016105967ee85f502c9072602783ab045d070e18a809883834f8c02741bb824a098c03940d99efa03620dcc3f5217906d664c8c892a5a321a0d9c1491ffd06c69f18d0a82cf38343ff8de6804f11fc0ec934304de009c1dc907482a7013c07b41318916054a047cdd72a5a3832024c2850792098c34e903b23be1dd43b9816902ce3e1477c87c30c5e18b478b8639109e179402493c9102a1802014cb7716f6252c1f8844704ca28142f180292a3a023c10d81311f6e383a0a2c7c3014903060a287d3012e03041b94097812e0a2a0d7c0c12a4d06b624c84e68357194c39b91ec8353013c07a41a7828e09e4a1f41a5a9861b2ca4b419d88ae0a4a0bed44702f901662e2805882b319fc0ac419b83ba44d20ccc5450dfd065e29f84f2831f0bd40f6418788c607aa0bfc98f03b505f624985de82f707a47ea4173925607da0b8c0b90176036c223416da53e121419f416180e64324038415f999e2b44566844682ab4c5c398872910563be442780a523761b7c64c815b2719054e2e4909a829716d44f441419fca01ea000c00103fd04fe00084a68277000472c412b8002078a094c0011351049e0008b34824b0004709411b80022c7a08cc0011639045e0008b20822b00045c44113800231b2086c0011a7104260008eba820f00046044105800235ba080c0011ae103fe0008e8a81ef000467740f580023382078c0011da503be0008ed881db000476d40eb800239fa074c0011c35038e0008c2481bb000461340db80022e2a06bc0011c5103460008e26819b000464a40c78002345a061c001171902fe0008dee817700045c340b98002382205bc0011c9902c60008dde8153000471b409f8002329a04dc0011c4102660008ce681230004755408d800235a2043c0011dbd01f60008ec080f70004752407780023aca039c0011d2901c60008cc480c70004732404d800237f2021c0011a8d00860008bf0803f00045fa40198002358a00ac0011aa500460008b22800f00046c14003805a432439b87a90aca14848d14001800e00042518015000600640088021138a1cac3e4945d003e07548db86c4803f0064251801f00022e940018d808043006400084a3174a000c01081d50675008600180990006018a008c0150032008400084a3174a000c00881d51b290086003800109460e4c010401980060054003800100e6010c026807100ee46dc70f85a9003101360038073003e000c021869b00020134251829d009e0424008849f236e1164219843109ea13f403d8033001208fc87a86070c06182c0d292a9017e1a14111407b800e128c0008073053a013c73040198002001c00f869b09460a74027810909561f24395831f24ea001c0008e0f0032376a039c003000e000402180911c09010e0038d7e800700540018265008601ec01789c5134a1cc439487771df201cc000829d0946013c1c7407b8002010c0ea8076808700540018043138a1ca477c87310eee00bc4d2826500e6000403d80150006010c4e287290e6220ac14e91b7014a023203dc01500060994021802f134a271439887770e523be42518001053a013c0088073850a46ec0d482a68087000c00a80070002547498b89a5008601cc2d491b7186230b41f84073802a001ca8e8003262e128c000829d009e2f045de83f08087000c00a9317003e001c60e8c2107e1000e000804303aa000a029c05308b602e401983bf046e09a49af8ff50162446a001cdf500f60004021801500e2014c06784390172117c0018073257a1cc441086bd000101ce06784390726099c0008245005e02843ef807d2a5a16a4a2b829f1bee01cc6ea407d8fbe385c06d8eb480f700543b6807080e70a2c3e98fc7051a1a1c4bd866880e3001c6fc404383de0c1c00a8077019e10e40008023846e00cc134935f1fea17cc2f682370c82450451f8ee300a202ec11140158002) (q (ReplayFast.packedGroup 6 0x184107804700ba09b404d80e9236e201c066801d00b6326c0268cd5175e178c040873700fd01760618073013500be023808b024a018410780c3005e1244773930503b6138c80c804d0bde04da017c0db01760fdc023857b010a0134074805d019a00b411c8baf0bc6019c04087a7005e14943c2406980d20332047c64107b5022e7f7804681031ea4016836300ce133c0d1809a80bb0cdc02e4073892200e405e406988de00c413683f280cf10f4207405382ba194c221402f887a00b401f87210e6e1ecc03481631dfe4ccc9f580e5050e4552014c113236e0232011d0df0f4d006e014801b017216f400d802f0162008c0148333003616f40298125028e0f8c13c809d039e074c06184790306066c90040538a5216f401180290666006c1fa8347025e014c06185870eaa09b4033815b03a203cc0268f27006e08e47fa84792236040a033c10b06620d9c02640538a52008c01483330036014c04080cc80a70f641f4806700e6026c22b805280e700b40428073285e103a039c5e310760132033c0c3087210f48b3809a80a712744c591668053014c01480730872019a039c05321921ce439187370f52008c016803f00521034062806880a7006c14e81c1019900a614e81c10036008c0668029087a026a014d0c90e6e1ea40168735081e086c2f18baf0099006e014800500a6422c2348d0f004616f42bd801b00cf4dbc2fd89d68037432439b8f8507ea0014033843d2986194c00d8d5a80cf432439c87b50e461cdc3d4802d007e00142068069099e038428b84e927d63452029d08b000a4f8c01183f50b7a0214632828508d2014ca50936f18be17ec0734053800a4ab4635847b000a0a1424c85210a52317c0bc82250b39008e01192df0046011c865903700a60244010824680a7072401c8491014210742ff801f00e611ec872852902d602a2023c005018d00f601f828526c100be1f7828e804703a401785bd000a4f8c2468c69007e422c6a7828500464d8429486df1a4a05e449b402f81d211a49bc80e8805311a4a924023800a275c23d85fb1ac211449b74017893a0802002c0290046001400b802f017203342d9802b007a03a41fa80cf0726135421c809b093a04740ce8729024e022a01ec005019a00ac00b85b3022a030c29b857b091e137c7f391810246022c3948ef9038609fc172402f8046001400b849900520354017803d1c0a075c2298e06807b00ac00280170046035429b85b509323f3c245803d16f206b480d84871ec2483409193c70116056c39488371c32011c5b2403d8932019a017c005002e008c06a8499005232340338c908053008c0028017050a09941c080cd01aa029c0aa4023804600140148c8d0052014c0178023000a005c1328989021e00f48d2815e8053014c0178023007e2624705805327ca00bc01f89890046001400b81711bae00a404794a10266379a014c02300a600bc01f89891bea2da45b68b6f16d602840148e07023e10f441a817a80a7001400b805325be00146488023007e00ac4c48e0480a7014c00280cc80a704d4011c005002e008c02980f903c2067c2dc84990142325c70e83f5019e135421c8e230c86288c27c8807023a11dc23c85990b2e016c39483c324a2064c6ff931d214903e60118053211637c2029c0d10047001401180cd000a005c24c85b900a603e4096950b19460fd4067926f08721ca477c811d194a3bfc321827f144611e48508c9c823b001408e8016825b422c02980f9000a374c9f28cb281f3001496f8016811f001400b85b908a2201ca95803d1439014e0028017211611a432181e306ae029c047808b00a603e439440a7805e3242047c04b000a022c8a3872902b63be4053827f074205b46474053800a324a011c0532116014c0158005002e0224011808b027e45ec0964023800a005c029829d041e0e4c0748247013600ac04287291df254347b28f790a5209fc0ad80b1039a008a029c57f005602fc09592092a164f1c39480b102b63be47b2827f02da008e1d08124800b023c011800500a60132011c08f000a01342378022811f0774002c005005e05c49f1813926ba17ec22a84e9236e125c235808f027a059c705408f800a00bc0b893e302724d742fd91b708aa13d423584971316023c09ec28515be2712047c02f02e20dec049848b1bce023c29e8e6b00b2406209cc005005e04f42e1848b0272117c5b78de71c0e45240258dd702de07a46fa87d3202a06bc98e416f8a7a2dbc24592bd1fd61cc4706882103be12640ea84e10c3504f60028029027300bc0f38324805300bc7058de71c0e04cc8a492511bae1ca477c8eff04fe0e8470191ab1be9001609c816f27c600a47b98461091204f422f8e0d1bce382c5b78499236e381c00295171bad04f6014813d02dd00a60b793e31c0a00a46f5416f81d204e406b8f73009e46dc05c812b0136217439b872b24e504e609c804f017e05bc09c80e907a63dcc39b80d10e5609949d6416f817204e62bd93e3002e04e40b78029027a005a0b7cdeb027b18d491b41399bce38142308f73099e1fd4705413784d2076498483430ce5047e09e875123560cf4137931d06b606642429019023e0b74260409788d21912033c0cf008f10e49f640178afe013406b8017008e019c01580b125320342033d40901ae005c02380b101d2) (ReplayFast.packedGroup 6 0xbdc17a8f7d16ce017c04a8f9a80d700c400591830a6e0c84249805900ce013401b8277274203a4058815d1eea178c2c940678016019c035804b013500fe2d98fd7006e037c01f823122bd01ae00585370b6600c424e8fcf041e06fa033c00b00622dac0278107037e01f2023c499008d013e24c800b0062011e249880e80630014018800b002a008c7858d568063011c025800b801600140278d550016001408280232a3235ca00bc031002d013e027806900164c2c705404f801637fa01fc1491ea21444924402fa30603aa012cfe502c23e1c3174023805e01cc002802f018e009405e8005005e343c06380250b86008c1e2803f0362317401e86df009d00fe002802f018e009401183c9089201bc688402f8afe013401780b900d60092017c02500460f14017803f009a432401e93a30e6e1b7c0928f8504c61714032cfa50e0d00fe017803f004a008c1e2828526c21b7c032402f853a0094011802f019a3dcc0e080e9017e11241e4852106420492017c025005e41bc0d98c8a805f00940338c89201248ec9a5802f00e9019e011802507a61cf4415884f0dbe0f14032c5c3009f18fc3844025801615fc0684023801600140278d1901a2008c7058025192e422c6f8816927fe1cec3af826d287e048c0db85a3038d009600580051a323c4406840238016013c06880051a32008c0128c9727c63bc404f8df0804b002c0028d1901a2123401290c90e7a37fc3bb94211fca098c1c18e14809f001402780c700c2344c1fa80731a1e02740d8806718b9018600280b7018d013e2bf80650afe013c90d804c809f15fc249808f0afe02fc05c8449011614bc026825f016200dc9d0402380c2008c02780798afe01968c180e880470184042802300160344030804f1c3a4fec9dc845d260a00e45ca82c70af6028420d8f4925462844179897b1be205a451389c9147601945018c96809f01840058079009e4c2c6ff802300c201e4027930b24d244b49a482b2809f01e402783f500c2033401f804d001603442498fab0286475c058407980c2002c2bf80b901a2013490d80372746022c12f8263274237a46ec852f0891013e0308023001601e40278ef104be020470593e300fe37c2040c0610af60284837934b0131013e011806100f2002c05c80d1009e029405f8049024901e6005807928fa034203cd30b13c211ac23a40618046002c0028d19018e018468983f500f231740d88081013b05a400280c700163464400808b0a5e098c68481311a2101e600280230016346406380611a260fd40398d0f00cf027403c808a80c3170ca8d84df08ba4b4428f83271e91008e005800500c2019c68c80c7014e343c0548c5d004602f668980b7aa363432011c03f000a2bb4063800b1a3202841fa8023033e475c0608d088153019c00280a70103020468740a7800a019c063800b1a320184686951b1a260fd404e8c5d03621124037c52f00dd027600280c70016346401f91d700df04c4684406780c2019c04e93a3014a013464590091bf201bc2b240a5829a41bc1d39307017e027e12f807e813b002c0688025264e325a012c00b050a43246ff873d0eee0094154406780c215ec00580a100ce034470581a7252a02660ca81e51265019e03080670172402470283f5029a4c1c646803f23ae3fbc6eb4067829a09e436c839a80c3002c03081251c2a170c03381c71c05019e0028d11024a002c70a848d01420a74045825f1bee3f940ec8fe3006e050c212806680c3001403080731a1e098c045d421028a1dca039c005018e002c0258d188047001401180c680c3022c03080730926026404e8df52116379204ed30b0366379a04cc0b9011f3c9c026407380c2022c039808f009637d2047c2712616402470283f5006e3bc49d08c8d095e375a039c169033e018404584930af6028405c804d011e3eaa030c08b04c60184026921b00fe02fa030c2630116026403085cb0292073c0ad807280c30a140398ef503ca01846f6409984c601fa047c143032a24ca045c00b1bfe02160058f2f01a102060058d191772031a03fc16900e70a148ef404b8b86071a014c005007e012c014406980160342033c4690b86076489f823d08fe412430a81fb02e624942b7406182fa125c228898a80bb12349bc84cb029246240a5851105ad016e31f862080a7150435b8486805f0fd41fb8e7c801715fc0054023a116342a00dc5d30c820fbc21f400b8016011a007c3ef0485002e026800f00161d741a781250d963c9c23c812904ee4c240ec833121fa193c2c985e30c56206485980b0802f11bc12293cd001b16ec047400b801a02fc00580b0801b003c006829d041e030c034400d9fde049405f812101ae02fc01f8fef001a003c13680c301d2016c01684570136013401b81d9047207dc0f985e30c2617cc7ab8067004643c2006cfef024a02fc09080d7001e02fc14e820f08c600bc02e400b801a14a40d5858700161d5438f400f802e003c09280b900c202fa00bc00f024a02e402794c310323be43e18647014a432442e91bb109e14840a9809902b61b7c00b400f8172003c0278fef00a602a404f801b0e9204ec2b280b680a70a140428529009a1d2400d805322661cfc0dc80e880a703dc2b280ec801f003c7f780b0801f02e414280bf00a60036006800f0ea5016e017808b024a))) (q (ReplayFast.packedGroup 6 0x17ac000800901260c240de81c50042001c016401ba3060036017800d091603a2006c00d01d1003e017801d00f200ec074803108c6137c24791f90022067c2e2801f0a2a4bec28f80d3099224d400d832b0db2049400780250cb5007e01f85b32302483436c801e806300f422588090012182c01b402f807600ca008c011000a122c01740118b8600cc074848f0062137c0088414803f007c0a7402f806a00ba020c03301d100462328010806b11b40084031806a0042014c19f0255000e00184e6804715fc013401d803a005c013401f803e000c0188253004500762bf8028801b00744074007801a001a01fc4d1000d003e00781ba8013003c004403da7ee001a01dd271000d00de78280068067001c00780408063410c003402fa4d6001a016c0ad000d00a60078108804f003c05c4025801e09f2011c0b3000d00860578006803f062c003401d8936001a00bc017000d003e04b8007001e00741c9801f00f603740ac401fa1320132007c01f001e02fa00fc007001e00740448190801f190c007401d803e190c00e85d5003d007600f8021001f001c24d84b9096611e4003849b001e0a4478780b3003a0154a4f825c8043190c00fc021018d006e26f848f22c9003e003801f001e00840c890a30749003e003800102ea003c00d83bd05a900867958006803f190c00390a3000e126c010801f000e53ac25b849b031e11a457582f90c9a19644b4811106d900860038055030a02ba00fc00709360a540c480b28033001c000904325161e9200ac2651de500462bf80cc8003001c00084b700210006008820f2262000404982f105fa0a7412482c90082038c17d82cb05fe005412e93f7147253f200ac015049a515200ac0110002170404982cb0592096c23c84b50041004600a81810b821d1425080110a124c4a008c01f294e004400c401f832e06042e087450942118c28f801f040a15040299108803f03ec2318197030217043a284a108ee24dc9d786e9240202d48448209042a187a00ac1810b821d142509313030217042cd86ed09421d141034011830217043a284a128aa4c4c00895370782007c2cd40118b8206043a280a309421c9a000c1810b821d142508001002212dc989801f275e005200fc50d096100560c080a3240100460088015041e038c14e8040802b007c0008509030217043a284a12625004600f84df0076007c00084f90a0e17d400882cd0cce024c1088618802306042e08011126e1ba42508477275e11e42fa9037003e000428494a709f613e489880cd0076130c2748745030e07f4a7793e702fe17ec30286f704be0c3476881250046011421487b30e563e147ea801529860412011c08d1f62021a00fc93d294e0062000c1810b821d1425085990b3611dc3768001003e47ec02b8176803f024c25a81148003529c8fd85c1030212842cc84770b361bb400f85410a423e6c90992650e8a015c00e80130002096c87e82c9271e4432000c26f000212d437b8157039d00062678041024a00040088109034a03ba00fc01325a5006602080e8802f1224897400b84ca020c015800a802317d401d8aba801b0a6405582972621002e1748f6e8007128424c8002800f15fc0014005819a000c026800506d6000a002cba501d1000e003857f00d2007c7858011003e006400680030016008c0028117023200a4089828526c23c5c016856513ae1b7c35487370e7206843d487230f6a023421e8a4b27d617f4206840f019212ec2f38f068023000c012800500160a740e0801f01420064006804306de0144a8080fd08de046c0198011047e4f34a6d94cf021a005c092828500524d8436f85b304de009c3e983391fc203647fb40259e16007e0118005000615fc080401980060182006c0050006008c6b38f0b0031000e018801f0006003429b85b3024a05349d18fe700f5007e001800d00160a7400f8025005e48ac0d4402f804a007c001800d2306002c07a80eb236e1a740784025803e000c006800b20124ddc02e8cb30bee1a7466f401f801a124ca8a800b050a432439e87772076000c017800d0006124c0a4922b0281000e0068047001a16cc249800b007a41bc0a48f8f0d82009412f826312e2049401b801f00e210f4001402580160a74012401f801a00f424981490a6e16cc9d18091003e008424e81ca807b003401e803f002e04949d185f7012100fe00685f70abd00f6005803d005a432421e87370e721ea439187b5081a292ca2293ea807b00f40928017017d00f6005800d0b66124c0a693a313d22174360873700e23e1406583a680633c2c006c57f0019005e024800a801b002c006829d0046054c07b80ff1ee603b400b80491c2d005e011800d0c5203da006c00b0046003470b8263050a432401e87370e7a1b7c7c2877720760a9c1e2801701fe171c03240178016008c0068e1704c64e2c10d89d70bf611a402d400da7460534249800b004643244eb87370bf6300c60080771f0a1ea480485c31d52266c01685b100d9002e011800d1c1a002c025800d0046035a006c04f0172002c01885b3092602840068695001e0c140a18fab003d0036018820f002e003402f80cc801b190400680310016460c249853700b200fa02fc06b00c61904005853700620c84249805900ce10742d980a1006e09dc7d5823927423f8c4f882e30e16) (q (ReplayFast.packedGroup 2 0xcc06380e902ca0132006c027000a00ac0068083006602ec06b80db1ede099429180150e521e140078fb28023001c00c400f87f60fe436386c32819003600380d08007124401c800321c9001e00693210bc6006c00b8011001e008c00380150219001e00684df091e118c20a8013002e171428f89952642) (ReplayFast.packedGroup 1 0x2bf80010012031c08a80c300060102000c0050012000405f8007001200040208089004e00a401e80d1013600442dd81510016247a004c00d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36657 : (runProg 6 (evenMask 217) (s36657,get4 s36657 0) p36657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h39 h54 h55 h56 h72 h74 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z938 27),(R Z5161 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6382 u18 18),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2618 u52 52),(R (R (R Z7210 u10 10) u18 18) u74 74),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4009 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u55 Z1155 55),Z5679,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1898 101),Z6739,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2977 121),Z7447,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨(R u91 Z1387 91),(R Z6046 u18 18),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2214,Z6892,Z2214,Z2214⟩,(R u128 Z3310 128)⟩,⟨⟨Z759,(R (R Z4852 u8 8) u72 72),Z759,Z759⟩,⟨Z1537,(R (R Z6198 u10 10) u74 74),Z1537,Z1537⟩,⟨Z2388,(R (R Z7044 u10 10) u74 74),Z2388,Z2388⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z5189 u56 56),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R Z1786 u39 39),Z6535,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R u116 Z2698 116) u124 124),(R (R Z7257 u10 10) u74 74),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z300,(R (R Z4048 u8 8) u72 72),Z300,Z300⟩,⟨Z1206,Z5955,Z1206,Z1206⟩,⟨(R u101 Z1999 101),Z6768,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z3105,(R Z7517 u18 18),Z3105,Z3105⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4762 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1404 27),Z6071,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z6920,Z2276,Z2276⟩,Z3352⟩,⟨⟨Z778,(R (R Z4874 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1558 27),Z6254,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,Z7076,Z2434,Z2434⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1032,(R Z5282 u124 124),Z1032,Z1032⟩,⟨Z1831,Z6579,Z1831,Z1831⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7335,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4344,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5974 u18 18),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2076 57),(R Z6796 u18 18),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z3158,Z7652,Z3158,Z3158⟩⟩,⟨⟨Z705,(R (R Z4783 u8 8) u72 72),Z705,Z705⟩,⟨(R u85 Z1487 85),Z6126,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2316 101),(R Z6948 u18 18),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3401⟩,⟨⟨Z809,(R (R (R Z4899 u8 8) u56 56) u72 72),Z809,Z809⟩,⟨(R u91 Z1597 91),Z6311,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2471 128),Z7128,(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3663⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1109,Z5465,Z1109,Z1109⟩,⟨Z1857,Z6716,Z1857,Z1857⟩,⟨(R u121 Z2940 121),(R Z7401 u18 18),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,(R Z4504 u124 124),Z565,Z565⟩,⟨Z1355,Z6008,Z1355,Z1355⟩,⟨(R u108 Z2155 108),Z6840,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u55 Z3225 55),Z7782,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z728,(R (R Z4815 u8 8) u72 72),Z728,Z728⟩,⟨Z1518,(R (R (R Z6177 u10 10) u18 18) u74 74),Z1518,Z1518⟩,⟨(R Z2351 u38 38),Z6992,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3475⟩,⟨⟨Z910,Z5089,Z910,Z910⟩,⟨(R u128 Z1645 128),(R Z6362 u18 18),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2537,(R (R Z7182 u10 10) u74 74),Z2537,Z2537⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z967 91),Z5171,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1732,Z6464,Z1732,Z1732⟩,⟨(R Z2646 u119 119),(R (R Z7230 u10 10) u74 74),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z247,(R (R Z4020 u8 8) u72 72),Z247,Z247⟩,⟨(R u55 Z1168 55),(R Z5770 u56 56),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1932 101),(R (R Z6749 u10 10) u74 74),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2981 121),Z7456,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z640,(R (R Z4737 u8 8) u72 72),Z640,Z640⟩,⟨(R u91 Z1391 91),Z6056,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2253 108),(R (R Z6901 u10 10) u74 74),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z764,(R (R Z4858 u8 8) u72 72),Z764,Z764⟩,⟨Z1543,(R (R Z6202 u10 10) u74 74),Z1543,Z1543⟩,⟨Z2398,(R Z7054 u18 18),Z2398,Z2398⟩,Z3577⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z1016,Z5199,Z1016,Z1016⟩,⟨(R Z1791 u39 39),Z6546,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u54 Z2771 54),(R (R Z7267 u10 10) u74 74),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4175 u56 56),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5959,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z6773,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z3117 57),(R Z7526 u18 18),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z675,(R (R Z4767 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1425 91),Z6081,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2285 37),Z6924,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3372⟩,⟨⟨Z787,(R (R Z4882 u8 8) u72 72),Z787,Z787⟩,⟨(R u27 Z1566 27),Z6270,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2444,(R Z7085 u18 18),Z2444,Z2444⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1036,(R Z5308 u56 56),Z1036,Z1036⟩,⟨(R (R Z1844 u44 44) u52 52),Z6584,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2926 57),Z7347,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4368,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5987,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2102 121),(R Z6801 u18 18),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u54 Z3176 54),Z7673,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z712,(R (R (R Z4795 u8 8) u56 56) u72 72),Z712,Z712⟩,⟨Z1501,Z6134,Z1501,Z1501⟩,⟨Z2329,(R Z6953 u18 18),Z2329,Z2329⟩,Z3437⟩,⟨⟨(R Z824 u72 72),Z4926,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1620,Z6316,Z1620,Z1620⟩,⟨(R u128 Z2475 128),Z7137,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3690⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z3980 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1122 85),(R Z5470 u124 124),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6721,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2944 121),(R Z7406 u18 18),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4600,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1363 27),Z6032,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,Z6850,Z2170,Z2170⟩,(R u128 Z3240 128)⟩,⟨⟨Z733,(R (R Z4824 u8 8) u72 72),Z733,Z733⟩,⟨Z1522,(R (R Z6185 u10 10) u74 74),Z1522,Z1522⟩,⟨Z2372,Z7001,Z2372,Z2372⟩,Z3509⟩,⟨⟨Z921,Z5096,Z921,Z921⟩,⟨Z1649,(R Z6366 u18 18),Z1649,Z1649⟩,⟨(R (R Z2565 u18 18) u52 52),(R (R Z7191 u10 10) u74 74),(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z977 91),Z5177,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z6493,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2680 116),(R (R Z7239 u10 10) u74 74),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4028 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1177 85),(R Z5813 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1938 101),(R (R Z6754 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7502 u18 18),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,(R (R Z4752 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1395 27),Z6062,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),(R (R Z6906 u10 10) u74 74),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3321⟩,⟨⟨Z770,(R (R (R Z4864 u8 8) u56 56) u72 72),Z770,Z770⟩,⟨Z1547,(R (R Z6210 u10 10) u74 74),Z1547,Z1547⟩,⟨Z2421,Z7060,Z2421,Z2421⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1022 116),Z5212,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1813,Z6551,Z1813,Z1813⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),(R Z7308 u18 18),(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4196,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1248 u72 72),(R (R Z5963 u10 10) u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2059 u72 72),Z6782,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z3136 121),(R Z7540 u18 18),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z685,(R (R Z4772 u8 8) u72 72),Z685,Z685⟩,⟨Z1447,(R (R Z6102 u10 10) u74 74),Z1447,Z1447⟩,⟨(R u37 Z2294 37),Z6934,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3378⟩,⟨⟨Z796,(R (R (R Z4886 u8 8) u72 72) u124 124),Z796,Z796⟩,⟨(R u91 Z1580 91),Z6301,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7090 u18 18),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1077 85),(R Z5386 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 Z1849 108),Z6608,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2932 121),Z7357,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4424,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1329 u18 18),Z5995,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2122,Z6821,Z2122,Z2122⟩,⟨(R u128 Z3188 128),Z7718,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4802 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1506,Z6150,Z1506,Z1506⟩,⟨Z2335,Z6973,Z2335,Z2335⟩,Z3445⟩,⟨⟨(R Z828 u72 72),Z5066,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1631 u64 64),Z6325,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u108 Z2479 108),Z7158,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3696⟩⟩,⟨⟨⟨Z176,(R (R Z3991 u8 8) u72 72),Z176,Z176⟩,⟨(R u85 Z1127 85),Z5487,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R (R u37 Z1888 37) u38 38) u39 39) u53 53),Z6726,(R (R (R (R u37 Z1888 37) u38 38) u39 39) u53 53),(R (R (R (R u37 Z1888 37) u38 38) u39 39) u53 53)⟩,⟨(R u57 Z2948 57),Z7426,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z596,(R Z4657 u56 56),Z596,Z596⟩,⟨(R u91 Z1378 91),(R (R Z6036 u10 10) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2195 u44 44),Z6869,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u128 Z3292 128)⟩,⟨⟨Z747,(R (R Z4838 u8 8) u72 72),Z747,Z747⟩,⟨Z1527,(R (R Z6189 u10 10) u74 74),Z1527,Z1527⟩,⟨Z2377,Z7011,Z2377,Z2377⟩,Z3538⟩,⟨⟨Z929,Z5101,Z929,Z929⟩,⟨Z1653,(R Z6370 u18 18),Z1653,Z1653⟩,⟨(R u116 Z2581 116),(R (R Z7196 u10 10) u74 74),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z5181,Z985,Z985⟩,⟨Z1762,Z6498,Z1762,Z1762⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z7248 u10 10) u74 74),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z4036 u8 8) u56 56) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),(R (R Z5870 u56 56) u124 124),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1986 101),(R (R Z6759 u10 10) u74 74),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7507 u18 18),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4756 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1400 27),Z6067,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R Z6911 u10 10) u74 74),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3337⟩,⟨⟨Z774,(R (R Z4869 u8 8) u72 72),Z774,Z774⟩,⟨Z1551,(R Z6237 u18 18),Z1551,Z1551⟩,⟨Z2430,Z7071,Z2430,Z2430⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1028 116),Z5221,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,Z6571,Z1818,Z1818⟩,⟨(R (R u55 (R (R Z2829 u39 39) u53 53) 55) u56 56),(R Z7314 u18 18),(R (R u55 (R (R Z2829 u39 39) u53 53) 55) u56 56),(R (R u55 (R (R Z2829 u39 39) u53 53) 55) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z4248,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1252 u72 72),Z5969,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2063 u72 72),Z6787,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z3143 121),Z7643,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4777 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1475 85),Z6110,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2307 101),Z6938,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3385⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4891 u8 8) u72 72) u124 124),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1590 91),Z6307,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2466 108),Z7112,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5431,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z1853 108),Z6656,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2936 121),Z7372,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4468,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1346,Z5999,Z1346,Z1346⟩,⟨(R u108 Z2144 108),Z6830,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u128 Z3200 128),Z7742,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4807 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1512,(R (R Z6172 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2342,Z6982,Z2342,Z2342⟩,Z3463⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5073,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1640,(R Z6354 u18 18),Z1640,Z1640⟩,⟨(R u57 Z2497 57),(R (R Z7177 u10 10) u74 74),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3712⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4000 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1135,(R (R Z5503 u56 56) u124 124),Z1135,Z1135⟩,⟨(R u101 Z1892 101),(R Z6734 u18 18),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2952 57),Z7435,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4668,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1382 91),Z6042,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2201 108),(R Z6887 u18 18),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u128 Z3300 128)⟩,⟨⟨Z754,(R (R (R Z4845 u8 8) u56 56) u72 72),Z754,Z754⟩,⟨Z1532,(R (R Z6194 u10 10) u74 74),Z1532,Z1532⟩,⟨Z2381,(R (R (R Z7039 u10 10) u18 18) u74 74),Z2381,Z2381⟩,Z3551⟩,⟨⟨Z933,Z5132,Z933,Z933⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6378 u18 18),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2592 u118 118),(R (R (R Z7205 u10 10) u18 18) u74 74),(R Z2592 u118 118),(R Z2592 u118 118)⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z941 27),(R Z5162 u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6384 u18 18),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2623 116),(R (R Z7227 u10 10) u74 74),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4012 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u55 Z1157 55),(R (R Z5702 u56 56) u124 124),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1899 101),Z6742,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2978 121),Z7448,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨(R u91 Z1388 91),(R Z6047 u18 18),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z6893,Z2222,Z2222⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z760,(R (R Z4854 u8 8) u72 72),Z760,Z760⟩,⟨Z1538,(R (R Z6199 u10 10) u74 74),Z1538,Z1538⟩,⟨Z2389,(R (R Z7045 u10 10) u74 74),Z2389,Z2389⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1012 u18 18) u52 52),(R Z5190 u124 124),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R Z1787 u39 39),Z6536,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z7259 u10 10) u74 74),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z317,Z4076,Z317,Z317⟩,⟨Z1212,Z5956,Z1212,Z1212⟩,⟨Z2011,Z6769,Z2011,Z2011⟩,⟨(R u57 Z3106 57),(R Z7522 u18 18),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,(R (R (R Z4764 u8 8) u56 56) u72 72),Z671,Z671⟩,⟨(R u91 Z1421 91),Z6072,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z6921,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3353⟩,⟨⟨Z780,(R (R Z4876 u8 8) u72 72),Z780,Z780⟩,⟨(R u27 Z1559 27),Z6256,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,Z7077,Z2435,Z2435⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1033 116),Z5283,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6581,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2904 116),Z7337,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4355 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5982,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2093 121),(R Z6797 u18 18),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u54 Z3166 54),Z7654,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z706,(R (R Z4787 u8 8) u72 72),Z706,Z706⟩,⟨(R u85 Z1493 85),Z6130,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2317 101),(R Z6949 u18 18),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3403⟩,⟨⟨Z813,(R (R (R Z4900 u8 8) u56 56) u72 72),Z813,Z813⟩,⟨(R u91 Z1598 91),Z6312,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2472 108),Z7129,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3668⟩⟩,⟨⟨⟨Z151,Z3922,Z151,Z151⟩,⟨(R u54 Z1110 54),Z5466,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6717 u18 18),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2941 121),(R Z7402 u18 18),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z570,Z4508,Z570,Z570⟩,⟨(R Z1356 u74 74),Z6009,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2157 108),Z6842,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u55 Z3226 55)⟩,⟨⟨Z729,(R (R Z4816 u8 8) u72 72),Z729,Z729⟩,⟨Z1519,(R (R (R Z6178 u10 10) u18 18) u74 74),Z1519,Z1519⟩,⟨(R Z2353 u38 38),Z6993,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3479⟩,⟨⟨Z911,Z5090,Z911,Z911⟩,⟨Z1646,(R Z6363 u18 18),Z1646,Z1646⟩,⟨Z2541,(R (R Z7183 u10 10) u74 74),Z2541,Z2541⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),Z5172,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1733 u38 38),Z6473,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2674 116),(R (R Z7232 u10 10) u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4021 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1169 u21 21),(R Z5803 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1933 101),(R (R (R Z6750 u10 10) u18 18) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2982 121),Z7463,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z642,(R (R Z4744 u8 8) u72 72),Z642,Z642⟩,⟨(R u91 Z1392 91),Z6057,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2256 108),(R (R Z6902 u10 10) u74 74),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z765,(R (R Z4859 u8 8) u72 72),Z765,Z765⟩,⟨Z1544,(R (R Z6203 u10 10) u74 74),Z1544,Z1544⟩,⟨Z2401,Z7056,Z2401,Z2401⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,(R Z5204 u56 56),Z1018,Z1018⟩,⟨Z1799,Z6548,Z1799,Z1799⟩,⟨(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),(R (R Z7278 u10 10) u74 74),(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨Z346,(R Z4180 u124 124),Z346,Z346⟩,⟨(R (R Z1227 u8 8) u56 56),Z5960,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z6774,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z3118 57),(R Z7531 u18 18),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z679,(R (R Z4768 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1426 91),Z6082,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2287 37),Z6926,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3373⟩,⟨⟨Z789,(R (R Z4883 u8 8) u72 72),Z789,Z789⟩,⟨(R u27 Z1570 27),Z6272,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2450,(R Z7086 u18 18),Z2450,Z2450⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1070 85),Z5354,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z1846 108),Z6605,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2929 57),Z7353,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4388,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5990,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2106 121),Z6818,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u54 Z3178 54),Z7688,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z713,(R (R Z4797 u8 8) u72 72),Z713,Z713⟩,⟨Z1503,Z6135,Z1503,Z1503⟩,⟨Z2330,(R Z6954 u18 18),Z2330,Z2330⟩,Z3439⟩,⟨⟨(R Z825 u72 72),Z4956,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1628 u64 64),Z6317,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2476,Z7139,Z2476,Z2476⟩,Z3691⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3983 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1123 85),Z5474,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u108 Z1862 108),Z6722,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2945 121),Z7423,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4604,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1364 27),(R (R Z6033 u10 10) u74 74),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2181,Z6851,Z2181,Z2181⟩,(R u128 Z3241 128)⟩,⟨⟨Z735,(R (R Z4827 u8 8) u72 72),Z735,Z735⟩,⟨Z1524,(R (R Z6186 u10 10) u74 74),Z1524,Z1524⟩,⟨Z2373,Z7003,Z2373,Z2373⟩,Z3512⟩,⟨⟨Z924,(R Z5098 u56 56),Z924,Z924⟩,⟨(R u128 Z1650 128),(R Z6367 u18 18),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2570 116),(R (R Z7192 u10 10) u74 74),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z5178,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1759,Z6494,Z1759,Z1759⟩,⟨(R u116 Z2685 116),(R (R Z7240 u10 10) u74 74),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z290,(R (R Z4032 u8 8) u72 72),Z290,Z290⟩,⟨Z1180,(R Z5814 u124 124),Z1180,Z1180⟩,⟨(R u101 Z1940 101),(R (R Z6755 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7503 u18 18),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z650,(R (R Z4753 u8 8) u72 72),Z650,Z650⟩,⟨(R u27 Z1397 27),Z6064,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2267 108),(R (R Z6907 u10 10) u74 74),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3322⟩,⟨⟨Z771,(R (R (R Z4865 u8 8) u72 72) u124 124),Z771,Z771⟩,⟨Z1548,(R (R Z6211 u10 10) u74 74),Z1548,Z1548⟩,⟨Z2425,Z7062,Z2425,Z2425⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1025 116),Z5214,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1814,Z6552,Z1814,Z1814⟩,⟨(R (R u54 (R Z2779 u38 38) 54) u56 56),(R Z7310 u18 18),(R (R u54 (R Z2779 u38 38) 54) u56 56),(R (R u54 (R Z2779 u38 38) 54) u56 56)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4200,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1249,(R (R Z5964 u10 10) u74 74),Z1249,Z1249⟩,⟨(R Z2060 u72 72),Z6783,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z3137 121),(R Z7541 u18 18),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z686,(R (R Z4773 u8 8) u72 72),Z686,Z686⟩,⟨(R Z1469 u21 21),(R (R Z6103 u10 10) u74 74),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2296 37),Z6935,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3380⟩,⟨⟨(R Z798 u8 8),(R (R Z4887 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1584 91),Z6302,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2462 108),Z7108,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1083 85),(R Z5415 u124 124),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u116 Z1850 116),Z6610,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2933 121),Z7362,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4444,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1330 u10 10),Z5996,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2134,Z6823,Z2134,Z2134⟩,⟨Z3194,Z7733,Z3194,Z3194⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4803 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1507,(R (R Z6169 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2336,Z6974,Z2336,Z2336⟩,Z3446⟩,⟨⟨(R Z829 u72 72),Z5067,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1632 u64 64),Z6328,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z7173 u10 10) u74 74),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3707⟩⟩,⟨⟨⟨Z182,(R (R Z3992 u8 8) u72 72),Z182,Z182⟩,⟨(R u85 Z1129 85),(R Z5490 u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1889 101),(R (R Z6731 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2949 57),Z7428,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4659 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1379 91),Z6037,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2197 108),(R (R Z6884 u10 10) u74 74),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 Z3294 128)⟩,⟨⟨Z751,(R (R Z4840 u8 8) u72 72),Z751,Z751⟩,⟨Z1529,(R (R Z6190 u10 10) u74 74),Z1529,Z1529⟩,⟨Z2378,Z7022,Z2378,Z2378⟩,Z3545⟩,⟨⟨Z930,Z5109,Z930,Z930⟩,⟨Z1659,(R Z6371 u18 18),Z1659,Z1659⟩,⟨(R u116 Z2582 116),(R (R Z7197 u10 10) u74 74),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5182,Z989,Z989⟩,⟨Z1763,Z6499,Z1763,Z1763⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7249 u10 10) u74 74),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z4039 u8 8) u72 72) u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1199 u119 119),(R Z5871 u56 56),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1988 101),Z6764,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z7512 u18 18),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4758 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1401 27),Z6068,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z6912 u10 10) u74 74),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3339⟩,⟨⟨Z775,(R (R Z4870 u8 8) u72 72),Z775,Z775⟩,⟨Z1552,(R Z6238 u18 18),Z1552,Z1552⟩,⟨Z2431,Z7072,Z2431,Z2431⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,Z5258,Z1029,Z1029⟩,⟨Z1819,Z6572,Z1819,Z1819⟩,⟨(R (R u55 (R (R Z2830 u39 39) u53 53) 55) u56 56),(R Z7315 u18 18),(R (R u55 (R (R Z2830 u39 39) u53 53) 55) u56 56),(R (R u55 (R (R Z2830 u39 39) u53 53) 55) u56 56)⟩⟩,⟨⟨(R Z429 u10 10),Z4292,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1253 u72 72),Z5970,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u57 Z2067 57),Z6788,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3144 121),Z7644,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z699,(R (R (R Z4780 u8 8) u56 56) u72 72),Z699,Z699⟩,⟨Z1476,Z6112,Z1476,Z1476⟩,⟨(R u101 Z2310 101),Z6940,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3386⟩,⟨⟨(R Z803 u8 8),(R (R Z4892 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),Z6308,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7113,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5433,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u116 Z1854 116),Z6713,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2937 121),Z7383,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4480,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1348,Z6000,Z1348,Z1348⟩,⟨(R u108 Z2145 108),Z6833,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3203,Z7743,Z3203,Z3203⟩⟩,⟨⟨Z724,(R (R (R Z4809 u8 8) u56 56) u72 72),Z724,Z724⟩,⟨Z1513,(R (R Z6173 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2345,Z6983,Z2345,Z2345⟩,Z3469⟩,⟨⟨(R u65 Z866 65),Z5082,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u128 Z1641 128),(R Z6358 u18 18),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u57 Z2503 57),(R (R Z7178 u10 10) u74 74),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3713⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4004 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1138,(R Z5676 u56 56),Z1138,Z1138⟩,⟨(R u101 Z1894 101),Z6736,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2953 57),Z7438,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4672,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1383 91),Z6043,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),Z6889,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u128 Z3304 128)⟩,⟨⟨Z755,(R (R (R Z4846 u8 8) u72 72) u124 124),Z755,Z755⟩,⟨Z1533,(R (R Z6195 u10 10) u74 74),Z1533,Z1533⟩,⟨Z2382,(R (R Z7041 u10 10) u74 74),Z2382,Z2382⟩,Z3563⟩,⟨⟨Z934,(R Z5134 u56 56),Z934,Z934⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6379 u18 18),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2594,(R (R (R Z7206 u10 10) u18 18) u74 74),Z2594,Z2594⟩,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z5163,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,Z6454,Z1712,Z1712⟩,⟨(R u116 Z2624 116),(R (R Z7228 u10 10) u74 74),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4015 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u55 Z1158 55),(R Z5703 u56 56),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1901 101),Z6743,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2979 121),Z7453,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z622,(R Z4724 u124 124),Z622,Z622⟩,⟨(R u91 Z1389 91),Z6053,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),Z6895,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z761,(R (R (R Z4855 u8 8) u56 56) u72 72),Z761,Z761⟩,⟨Z1539,(R (R Z6200 u10 10) u74 74),Z1539,Z1539⟩,⟨Z2392,(R (R Z7047 u10 10) u74 74),Z2392,Z2392⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1014 u52 52),Z5192,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1788 u39 39),Z6538,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7260 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4132,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5957,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z6770,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨(R u57 Z3111 57),(R Z7523 u18 18),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z673,(R (R (R Z4765 u8 8) u72 72) u124 124),Z673,Z673⟩,⟨(R u91 Z1422 91),Z6078,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2281 37),Z6922,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3355⟩,⟨⟨Z781,(R (R Z4877 u8 8) u72 72),Z781,Z781⟩,⟨(R u27 Z1560 27),Z6258,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2437,(R Z7083 u18 18),Z2437,Z2437⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1034 116),(R Z5294 u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6582,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u128 Z2905 128),Z7338,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4360 u124 124),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5984,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2096 121),(R Z6798 u18 18),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u54 Z3167 54),Z7655,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z707,(R (R Z4789 u8 8) u72 72),Z707,Z707⟩,⟨Z1496,Z6132,Z1496,Z1496⟩,⟨(R u101 Z2320 101),(R Z6950 u18 18),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3408⟩,⟨⟨Z815,(R (R (R Z4901 u8 8) u72 72) u124 124),Z815,Z815⟩,⟨Z1606,Z6313,Z1606,Z1606⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7131,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3670⟩⟩,⟨⟨⟨Z161,(R (R Z3976 u8 8) u72 72),Z161,Z161⟩,⟨(R u54 Z1111 54),Z5467,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u108 Z1859 108),Z6719,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2942 121),(R Z7403 u18 18),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z582,Z4561,Z582,Z582⟩,⟨(R Z1357 u74 74),Z6010,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2160,Z6843,Z2160,Z2160⟩,(R u55 Z3231 55)⟩,⟨⟨Z731,(R (R (R Z4822 u8 8) u56 56) u72 72),Z731,Z731⟩,⟨Z1520,(R (R (R Z6179 u10 10) u18 18) u74 74),Z1520,Z1520⟩,⟨(R Z2354 u38 38),Z6995,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3483⟩,⟨⟨Z918,Z5093,Z918,Z918⟩,⟨(R u128 Z1647 128),(R Z6364 u18 18),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u54 Z2547 54),(R (R (R Z7188 u10 10) u18 18) u74 74),(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R Z5174 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),Z6475,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2677 116),(R (R Z7233 u10 10) u74 74),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4023 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),(R (R Z5811 u56 56) u124 124),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1935 101),(R (R Z6752 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7474,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z643,(R (R (R Z4747 u8 8) u56 56) u72 72),Z643,Z643⟩,⟨(R u91 Z1393 91),Z6058,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),(R (R (R Z6903 u10 10) u18 18) u74 74),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3317⟩,⟨⟨Z766,(R (R Z4861 u8 8) u72 72),Z766,Z766⟩,⟨Z1545,(R (R Z6204 u10 10) u74 74),Z1545,Z1545⟩,⟨(R Z2404 u39 39),Z7058,(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1019 116),(R Z5205 u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1808,Z6549,Z1808,Z1808⟩,⟨(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),Z7296,(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4181,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1232,(R (R Z5961 u10 10) u74 74),Z1232,Z1232⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6779 u18 18),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R Z3129 u53 53),(R Z7533 u18 18),(R Z3129 u53 53),(R Z3129 u53 53)⟩⟩,⟨⟨Z680,(R (R Z4769 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1428 91),Z6084,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2290 37),Z6927,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3375⟩,⟨⟨Z790,(R (R Z4884 u8 8) u72 72),Z790,Z790⟩,⟨(R u27 Z1571 27),Z6274,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7087 u18 18),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1072 85),(R Z5359 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u116 Z1847 116),Z6606,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2930 121),Z7354,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4396,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5993,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,Z6819,Z2112,Z2112⟩,⟨(R Z3181 u64 64),Z7691,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z717,(R (R Z4800 u8 8) u72 72),Z717,Z717⟩,⟨Z1504,Z6136,Z1504,Z1504⟩,⟨Z2332,Z6971,Z2332,Z2332⟩,Z3441⟩,⟨⟨Z826,Z5058,Z826,Z826⟩,⟨(R Z1629 u64 64),Z6318,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u128 Z2477 128),Z7140,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3692⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z3984 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1124 85),Z5479,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 Z1863 116),Z6723,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2946,Z7424,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u44 44),Z4644,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1365 27),(R (R Z6034 u10 10) u74 74),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2188,Z6857,Z2188,Z2188⟩,(R u128 Z3247 128)⟩,⟨⟨Z739,(R (R (R Z4834 u8 8) u56 56) u72 72),Z739,Z739⟩,⟨Z1525,(R (R Z6187 u10 10) u74 74),Z1525,Z1525⟩,⟨Z2374,Z7004,Z2374,Z2374⟩,Z3514⟩,⟨⟨Z926,(R Z5099 u124 124),Z926,Z926⟩,⟨(R u128 Z1651 128),(R Z6368 u18 18),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2571 116),(R (R Z7193 u10 10) u74 74),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R Z5179 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1760,Z6495,Z1760,Z1760⟩,⟨(R u116 Z2686 116),(R (R Z7242 u10 10) u74 74),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z293,(R (R (R Z4033 u8 8) u56 56) u72 72),Z293,Z293⟩,⟨Z1182,Z5816,Z1182,Z1182⟩,⟨(R Z1957 u118 118),(R (R Z6756 u10 10) u74 74),(R Z1957 u118 118),(R Z1957 u118 118)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7504 u18 18),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z656,(R (R Z4754 u8 8) u72 72),Z656,Z656⟩,⟨(R u27 Z1398 27),Z6065,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z6908 u10 10) u74 74),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3327⟩,⟨⟨Z772,(R (R Z4866 u8 8) u72 72),Z772,Z772⟩,⟨Z1549,(R (R Z6212 u10 10) u74 74),Z1549,Z1549⟩,⟨Z2427,(R Z7068 u18 18),Z2427,Z2427⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1026,Z5215,Z1026,Z1026⟩,⟨Z1815,Z6569,Z1815,Z1815⟩,⟨(R u55 Z2824 55),(R Z7311 u18 18),(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R Z352 u69 69),Z4236,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1250 u72 72),Z5965,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2061 u72 72),Z6784,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z3138 121),(R Z7552 u18 18),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z687,(R (R Z4774 u8 8) u72 72),Z687,Z687⟩,⟨Z1470,(R (R Z6104 u10 10) u74 74),Z1470,Z1470⟩,⟨Z2299,Z6936,Z2299,Z2299⟩,Z3382⟩,⟨⟨(R Z799 u8 8),(R (R Z4888 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1585 91),Z6303,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2463,Z7109,Z2463,Z2463⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5416 u124 124),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1851,Z6653,Z1851,Z1851⟩,⟨(R u121 Z2934 121),Z7365,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4448,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5997,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2138 u44 44),Z6824,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u128 Z3196 128),Z7735,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z721,(R (R Z4804 u8 8) u72 72),Z721,Z721⟩,⟨Z1509,(R (R Z6170 u10 10) u74 74),Z1509,Z1509⟩,⟨Z2339,Z6976,Z2339,Z2339⟩,Z3449⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z5071,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1635,Z6329,Z1635,Z1635⟩,⟨(R u128 Z2481 128),(R (R (R Z7174 u10 10) u18 18) u74 74),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3708⟩⟩,⟨⟨⟨Z187,(R (R Z3995 u8 8) u72 72),Z187,Z187⟩,⟨Z1132,Z5492,Z1132,Z1132⟩,⟨(R u101 Z1890 101),Z6732,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2950 57),Z7429,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4661 u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1380 91),Z6038,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2198 108),Z6885,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3298 128)⟩,⟨⟨Z752,(R (R Z4842 u8 8) u72 72),Z752,Z752⟩,⟨Z1530,(R (R Z6191 u10 10) u74 74),Z1530,Z1530⟩,⟨Z2379,(R (R Z7037 u10 10) u74 74),Z2379,Z2379⟩,Z3546⟩,⟨⟨Z931,Z5129,Z931,Z931⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6372 u18 18),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2583 116),(R (R (R Z7203 u10 10) u18 18) u74 74),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,(R (R Z5187 u56 56) u124 124),Z995,Z995⟩,⟨Z1765,Z6533,Z1765,Z1765⟩,⟨(R u116 Z2696 116),(R (R Z7251 u10 10) u74 74),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4040 u8 8) u72 72) u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1201,Z5953,Z1201,Z1201⟩,⟨(R u101 Z1995 101),(R Z6765 u18 18),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7513 u18 18),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4759 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1402 27),Z6069,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6917,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3341⟩,⟨⟨Z776,(R (R (R Z4872 u8 8) u56 56) u72 72),Z776,Z776⟩,⟨Z1553,(R Z6240 u18 18),Z1553,Z1553⟩,⟨Z2432,Z7073,Z2432,Z2432⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u116 Z1030 116),(R Z5264 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1822,Z6577,Z1822,Z1822⟩,⟨(R (R u55 (R Z2831 u39 39) 55) u56 56),Z7333,(R (R u55 (R Z2831 u39 39) 55) u56 56),(R (R u55 (R Z2831 u39 39) 55) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4336,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,Z5971,Z1254,Z1254⟩,⟨(R u57 Z2070 57),(R Z6794 u18 18),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z3150 121),Z7646,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z700,(R (R (R Z4781 u8 8) u72 72) u124 124),Z700,Z700⟩,⟨(R u85 Z1481 85),(R Z6114 u18 18),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2311 101),Z6941,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3388⟩,⟨⟨Z804,(R (R (R Z4894 u8 8) u56 56) u72 72),Z804,Z804⟩,⟨(R u91 Z1592 91),Z6309,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2468 108),Z7118,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5441,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z1855 108),(R (R Z6714 u10 10) u74 74),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2938 121),(R Z7399 u18 18),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4488,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1351,Z6005,Z1351,Z1351⟩,⟨Z2148,Z6834,Z2148,Z2148⟩,⟨(R Z3209 u118 118),Z7754,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z726,(R (R (R Z4810 u8 8) u72 72) u124 124),Z726,Z726⟩,⟨Z1516,(R (R Z6174 u10 10) u74 74),Z1516,Z1516⟩,⟨Z2348,Z6986,Z2348,Z2348⟩,Z3470⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5084 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u128 Z1642 128),(R Z6360 u18 18),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u121 Z2516 121),(R (R Z7179 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3716⟩⟩,⟨⟨⟨Z191,(R (R Z4007 u8 8) u72 72),Z191,Z191⟩,⟨(R Z1147 u118 118),(R Z5677 u124 124),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1895 101),Z6737,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2954 57),Z7444,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4684 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1384 91),Z6044,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2205 108),Z6890,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3305 128)⟩,⟨⟨Z757,(R (R Z4847 u8 8) u72 72),Z757,Z757⟩,⟨Z1534,(R (R Z6196 u10 10) u74 74),Z1534,Z1534⟩,⟨Z2385,(R (R Z7042 u10 10) u74 74),Z2385,Z2385⟩,Z3564⟩,⟨⟨Z935,Z5136,Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6380 u18 18),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u55 Z2606 55),(R (R (R Z7207 u10 10) u18 18) u74 74),(R u55 Z2606 55),(R u55 Z2606 55)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z954 27),Z5165,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,Z6458,Z1726,Z1726⟩,⟨(R u116 Z2630 116),(R (R Z7229 u10 10) u74 74),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4016 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u55 Z1167 55),(R Z5704 u56 56),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6748 u10 10) u74 74),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2980 121),Z7455,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z639,(R Z4728 u124 124),Z639,Z639⟩,⟨(R u91 Z1390 91),Z6054,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),Z6896,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z763,(R (R Z4857 u8 8) u72 72),Z763,Z763⟩,⟨Z1540,(R (R Z6201 u10 10) u74 74),Z1540,Z1540⟩,⟨Z2395,(R (R Z7048 u10 10) u74 74),Z2395,Z2395⟩,Z3575⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3820,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5197,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1789,Z6540,Z1789,Z1789⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7266 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4140,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5958,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6771,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z3112 57),(R Z7525 u18 18),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z674,(R (R Z4766 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1423 91),Z6080,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2284 37),Z6923,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3359⟩,⟨⟨Z784,(R (R (R Z4879 u8 8) u56 56) u72 72),Z784,Z784⟩,⟨(R u27 Z1565 27),Z6262,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2439,(R Z7084 u18 18),Z2439,Z2439⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3863,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1035 116),(R (R Z5307 u56 56) u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6583,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2925 57),Z7343,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4363,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5985,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),(R Z6800 u18 18),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u54 Z3175 54),Z7661,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z711,(R (R Z4792 u8 8) u72 72),Z711,Z711⟩,⟨Z1500,Z6133,Z1500,Z1500⟩,⟨(R u101 Z2322 101),(R Z6951 u18 18),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3433⟩,⟨⟨Z822,(R Z4917 u56 56),Z822,Z822⟩,⟨Z1614,Z6314,Z1614,Z1614⟩,⟨(R u108 Z2474 108),Z7132,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3689⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3979 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u54 Z1115 54),(R Z5469 u56 56),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u116 Z1860 116),Z6720,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2943 121),(R Z7405 u18 18),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4573 u56 56),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R Z1358 u74 74),Z6030,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2168 u74 74),Z6848,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R Z3234 u64 64)⟩,⟨⟨Z732,(R (R (R Z4823 u8 8) u72 72) u124 124),Z732,Z732⟩,⟨Z1521,(R (R (R Z6180 u10 10) u18 18) u74 74),Z1521,Z1521⟩,⟨(R Z2355 u38 38),Z6996,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3508⟩,⟨⟨Z920,Z5095,Z920,Z920⟩,⟨(R u128 Z1648 128),(R Z6365 u18 18),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u54 Z2558 54),(R (R Z7190 u10 10) u74 74),(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z5176,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),Z6476,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2679 116),(R (R Z7238 u10 10) u74 74),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4024 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1176 85),(R Z5812 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1936 101),(R (R Z6753 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7501 u18 18),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z645,(R (R Z4751 u8 8) u72 72),Z645,Z645⟩,⟨Z1394,Z6061,Z1394,Z1394⟩,⟨(R u108 Z2262 108),(R (R Z6905 u10 10) u74 74),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3319⟩,⟨⟨Z768,(R (R Z4863 u8 8) u72 72),Z768,Z768⟩,⟨Z1546,(R (R Z6209 u10 10) u74 74),Z1546,Z1546⟩,⟨(R Z2407 u39 39),Z7059,(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1021,Z5206,Z1021,Z1021⟩,⟨Z1812,Z6550,Z1812,Z1812⟩,⟨(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),Z7301,(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4183,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1238,(R (R Z5962 u10 10) u74 74),Z1238,Z1238⟩,⟨Z2058,Z6781,Z2058,Z2058⟩,⟨(R u121 Z3132 121),(R Z7534 u18 18),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z681,(R (R Z4771 u8 8) u72 72),Z681,Z681⟩,⟨(R Z1446 u124 124),(R (R Z6101 u10 10) u74 74),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u37 Z2291 37),(R Z6932 u18 18),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3376⟩,⟨⟨Z793,(R (R (R Z4885 u8 8) u56 56) u72 72),Z793,Z793⟩,⟨(R u27 Z1572 27),(R Z6296 u18 18),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7089 u18 18),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3871,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1073 85),(R Z5378 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1848,Z6607,Z1848,Z1848⟩,⟨(R u121 Z2931 121),Z7356,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4416,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z5994,Z1307,Z1307⟩,⟨Z2117,Z6820,Z2117,Z2117⟩,⟨(R u128 Z3187 128),Z7699,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4801 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1505,Z6146,Z1505,Z1505⟩,⟨Z2333,Z6972,Z2333,Z2333⟩,Z3443⟩,⟨⟨(R Z827 u72 72),Z5065,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1630 u64 64),Z6319,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7146,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3694⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z3988 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1126 85),Z5481,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6725,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2947 57),Z7425,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4656,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1377 27),(R (R Z6035 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),Z6858,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3263 u119 119)⟩,⟨⟨Z742,(R (R Z4836 u8 8) u72 72),Z742,Z742⟩,⟨Z1526,(R (R Z6188 u10 10) u74 74),Z1526,Z1526⟩,⟨Z2376,Z7010,Z2376,Z2376⟩,Z3536⟩,⟨⟨Z927,Z5100,Z927,Z927⟩,⟨(R u128 Z1652 128),(R Z6369 u18 18),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2577,(R (R Z7194 u10 10) u74 74),Z2577,Z2577⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R Z5180 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1761,Z6496,Z1761,Z1761⟩,⟨(R u116 Z2692 116),(R (R Z7243 u10 10) u74 74),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4035 u8 8) u56 56) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1186 85),(R (R Z5869 u56 56) u124 124),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1985 101),(R (R Z6758 u10 10) u74 74),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7506 u18 18),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,(R (R Z4755 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1399 27),Z6066,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2271 108),(R (R Z6909 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3331⟩,⟨⟨Z773,(R (R Z4867 u8 8) u72 72),Z773,Z773⟩,⟨Z1550,(R (R Z6214 u10 10) u74 74),Z1550,Z1550⟩,⟨Z2429,Z7070,Z2429,Z2429⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,(R Z5218 u56 56),Z1027,Z1027⟩,⟨Z1817,Z6570,Z1817,Z1817⟩,⟨(R (R u55 (R (R Z2827 u39 39) u53 53) 55) u56 56),(R Z7312 u18 18),(R (R u55 (R (R Z2827 u39 39) u53 53) 55) u56 56),(R (R u55 (R (R Z2827 u39 39) u53 53) 55) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4239 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1251 u72 72),Z5966,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2062 u72 72),Z6785,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z3142 121),Z7634,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z691,(R (R Z4776 u8 8) u72 72),Z691,Z691⟩,⟨(R Z1472 u21 21),Z6106,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u101 Z2304 101),Z6937,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3384⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4890 u8 8) u56 56) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1586 91),Z6305,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2465,Z7110,Z2465,Z2465⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5417,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6654,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2935 121),Z7371,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4460 u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,Z5998,Z1344,Z1344⟩,⟨(R (R Z2140 u10 10) u44 44),Z6829,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u128 Z3197 128),Z7736,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4806 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1510,(R (R Z6171 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2341,Z6977,Z2341,Z2341⟩,Z3456⟩,⟨⟨(R u65 Z859 65),Z5072,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u128 Z1636 128),Z6332,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u57 Z2490 57),(R (R Z7176 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3710⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z3996 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1133,Z5493,Z1133,Z1133⟩,⟨(R u101 Z1891 101),Z6733,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2951 57),Z7434,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z608,(R Z4664 u124 124),Z608,Z608⟩,⟨(R u91 Z1381 91),Z6041,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2200 108),Z6886,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u128 Z3299 128)⟩,⟨⟨Z753,(R (R Z4843 u8 8) u72 72),Z753,Z753⟩,⟨Z1531,(R (R Z6193 u10 10) u74 74),Z1531,Z1531⟩,⟨Z2380,(R (R Z7038 u10 10) u74 74),Z2380,Z2380⟩,Z3550⟩,⟨⟨Z932,Z5131,Z932,Z932⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6377 u18 18),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2587,(R (R (R Z7204 u10 10) u18 18) u74 74),Z2587,Z2587⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R Z5188 u56 56),Z1006,Z1006⟩,⟨Z1773,Z6534,Z1773,Z1773⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7252 u10 10) u74 74),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4044 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1202,Z5954,Z1202,Z1202⟩,⟨(R u101 Z1997 101),Z6767,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z7516 u18 18),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4761 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1403 27),Z6070,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2275 108) u124 124),(R Z6918 u18 18),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3351⟩,⟨⟨Z777,(R (R (R Z4873 u8 8) u72 72) u124 124),Z777,Z777⟩,⟨(R u27 Z1554 27),Z6250,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,Z7074,Z2433,Z2433⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1031 116),(R Z5281 u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1825,Z6578,Z1825,Z1825⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7334,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4340,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5972,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2074 57),(R Z6795 u18 18),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3155,Z7647,Z3155,Z3155⟩⟩,⟨⟨Z701,(R (R Z4782 u8 8) u72 72),Z701,Z701⟩,⟨(R u85 Z1482 85),Z6121,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2313 101),(R Z6947 u18 18),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3390⟩,⟨⟨Z806,(R (R (R (R Z4898 u8 8) u56 56) u72 72) u124 124),Z806,Z806⟩,⟨(R u91 Z1596 91),Z6310,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2470,Z7119,Z2470,Z2470⟩,Z3661⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨Z1095,Z5452,Z1095,Z1095⟩,⟨(R u116 Z1856 116),Z6715,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2939 121),(R Z7400 u18 18),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,Z4492,Z560,Z560⟩,⟨(R Z1354 u74 74),Z6006,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2154 108),Z6839,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3211,Z7770,Z3211,Z3211⟩⟩,⟨⟨Z727,(R (R Z4811 u8 8) u72 72),Z727,Z727⟩,⟨Z1517,(R (R Z6176 u10 10) u74 74),Z1517,Z1517⟩,⟨(R Z2350 u38 38),Z6987,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3472⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5088,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1644,(R Z6361 u18 18),Z1644,Z1644⟩,⟨(R u121 Z2525 121),(R (R Z7180 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3718⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4008 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1148,Z5678,Z1148,Z1148⟩,⟨(R u101 Z1896 101),Z6738,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2956 57),Z7445,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4688,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1385 91),(R Z6045 u18 18),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,Z6891,Z2207,Z2207⟩,(R u128 Z3306 128)⟩,⟨⟨Z758,(R (R Z4848 u8 8) u72 72),Z758,Z758⟩,⟨Z1536,(R (R Z6197 u10 10) u74 74),Z1536,Z1536⟩,⟨Z2386,(R (R Z7043 u10 10) u74 74),Z2386,Z2386⟩,Z3569⟩,⟨⟨Z936,Z5159,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6381 u18 18),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u55 Z2613 55),(R (R (R Z7209 u10 10) u18 18) u74 74),(R u55 Z2613 55),(R u55 Z2613 55)⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36657 ok36657)
