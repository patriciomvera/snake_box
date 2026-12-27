import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 8781541981979301953572) (lf 57349)) (node (lf 1026919682362613892) (lf 15302418532) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459221260487139394) (lf 1144030862041055276) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1099008066820014244) (lf 6936669400828223897608) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1188972292462395396) (lf 3178861) (lf 1062971565098647632) (lf 1188972292462395396)) (node (lf 3288719375) (lf 837768496401563700) (lf 3288719375) (lf 3288719375)) (node (lf 5302181903) (lf 14228717652) (lf 5302181903) (lf 5302181903)) (node (lf 958547) (lf 84671925010446) (lf 958547) (lf 958547))) (node (node (lf 83417800140907063963435012) (lf 13087473688) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2023609) (lf 1008892084880769052) (lf 2023609) (lf 2023609)) (node (lf 15101255833) (lf 16577101844) (lf 15101255833) (lf 15101255833)) (node (lf 16846250171) (lf 6936714443421567451156) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069845) (lf 878304193998700596) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570745373) (lf 136350046027806) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298154428528259072156) (lf 90165322604580) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358969537) (lf 140748495257636) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1138823) (lf 3350935) (lf 8117459201921619902512) (lf 1138823)) (node (lf 26940786647049) (lf 702645114417414168) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736546106338197510) (lf 16912449580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8120999977) (lf 130851011411976) (lf 8120999977) (lf 8120999977))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8781505959783715618958) (lf 123158725263456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 138552693194836) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 6936714440123032567822) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309060) (lf 954870333855924252) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 7084387479601361141788) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227672) (lf 16577151002) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 139105067049149) (lf 9445615752638705991700) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990895282651873428) (lf 12483387450) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1135011022429913244) (lf 1026930677478359080) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 123710025097375) (lf 1112510067393658948) (lf 123710025097375) (lf 123710025097375)) (node (lf 3260675) (lf 130854501072956) (lf 3260675) (lf 3260675)))) (node (node (node (lf 172037) (lf 3195211) (lf 8781541995173441486908) (lf 172037)) (node (lf 828755251310133384) (lf 1144000076923781148) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 745551) (lf 8265006135112823734324) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 8781442887394336833544) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 3506559) (lf 87420906365063) (lf 87420906365063)) (node (lf 864788446912512144) (lf 15033565280) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 121510330785989) (lf 139654620758136) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114357) (lf 8191237152325639897102) (lf 16712114357) (lf 16712114357))) (node (node (lf 1261038683667218452) (lf 1035935127282958366) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1531963) (lf 8265096193911231774748) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 12617932860) (lf 16846119067) (lf 16846119067)) (node (lf 2089087) (lf 96767358402586) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552427150) (lf 1135012668542779456) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325103) (lf 837768490630152236) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 140754065293392) (lf 15101321437) (lf 15101321437)) (node (lf 3326221) (lf 14898937936) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 8781650085962545086532) (lf 4764803079)) (node (lf 4094009381) (lf 1134999474738790440) (lf 4094009381) (lf 4094009381)) (node (lf 1925315) (lf 123157785346106) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 990866690986868744) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 123158389719136) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 139648178307096) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248573974) (lf 9529876494) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 6936669407425293664276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10404369013426501156891) (lf 107214463729708) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026797) (lf 136349911810076) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890978005) (lf 14899634270) (lf 123709890978005) (lf 123709890978005)) (node (lf 9408965512754617893054) (lf 8707709964190497603610) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274378863047984037892) (lf 1144030862913814612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 12885426220) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 8190993954647226564616) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 792723699739787300) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3522869) (lf 1071946878650286116) (lf 155655)) (node (lf 11342766243) (lf 15436636262) (lf 11342766243) (lf 11342766243)) (node (lf 125907840344261) (lf 1144031961552699436) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 8191047997842755108872) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 92919001325703) (lf 3342701) (lf 1153051255569743952) (lf 92919001325703)) (node (lf 91277957943850287122137102) (lf 109963646206010) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972615) (lf 1035953272043389028) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 90169483231246) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 756690508633669660) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564839) (lf 1144000075715149852) (lf 1564839) (lf 1564839)) (node (lf 15101239497) (lf 81369229582356) (lf 15101239497) (lf 15101239497)) (node (lf 70926889607261) (lf 8781388850795878055956) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 4093878293) (lf 954862086377865268) (lf 4093878293) (lf 4093878293)) (node (lf 106115557187741) (lf 864783491727196200) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701911) (lf 846773490995847216) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224555201) (lf 11811815472) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1204363) (lf 3547567) (lf 999895880608383024) (lf 1204363)) (node (lf 3825541129) (lf 85771571003420) (lf 3825541129) (lf 3825541129)) (node (lf 127007083520135) (lf 1144052852273938476) (lf 127007083520135) (lf 127007083520135)) (node (lf 197920146898984) (lf 7231862342004387381256) (lf 197920146898984) (lf 197920146898984))) (node (node (lf 1171595) (lf 3187075) (lf 1171595) (lf 1171595)) (node (lf 35737416622125) (lf 136352864796792) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 139652339056726) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 8117306060842591354894) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838725143) (lf 10470121500) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 9150422815860589019164) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 84667764465690) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 8781541973183208931348) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960982613777367054) (lf 109964048818240) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592303) (lf 8265096200508301541416) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194702) (lf 1112519962998456388) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3514795) (lf 120959433146436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 8191246189211708604484) (lf 4630683653)) (node (lf 3959808045) (lf 1008893187614048286) (lf 3959808045) (lf 3959808045)) (node (lf 876635) (lf 9371810779537410097204) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 8191201120230085984264) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 113811198828687) (lf 107212853870620) (lf 113811198828687) (lf 113811198828687)) (node (lf 483379) (lf 15302000740) (lf 483379) (lf 483379)) (node (lf 14832803989) (lf 806225706286743560) (lf 14832803989) (lf 14832803989)) (node (lf 16443547861) (lf 8117459183229922230286) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893333) (lf 92368305225768) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 8265105201110486532124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 16577495108) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457101795695841518534718) (lf 10335420442) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11208532131) (lf 123158725222496) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 1116991671687872556) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 1071977664975962163) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293455) (lf 122060555403356) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3195229) (lf 999907975236288582) (lf 9597689991)) (node (lf 7315365933) (lf 13422952492) (lf 7315365933) (lf 7315365933)) (node (lf 8634058124478226382986) (lf 139650460008506) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503584176538449985582) (lf 8781641045777941495816) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161191059) (lf 136349106659448) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 756690502258327580) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038103) (lf 846754799298174990) (lf 14967038103) (lf 14967038103)) (node (lf 1153058410315284664) (lf 9445426601454356086804) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102815008792731) (lf 105562444922924) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 9372062967922403770396) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 15838666860) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841345) (lf 8781541976481743814682) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517145063587) (lf 14362435670) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933595545776) (lf 117661166649388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497681093) (lf 5682263782215928414216) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326245) (lf 7231970443788607258660) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 9445723847825856102436) (lf 548883)) (node (lf 11745419427) (lf 1144040762276560998) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 1135030259721961516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846534) (lf 96766150443016) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 110511187370117) (lf 3309935) (lf 9445795936206219739228) (lf 110511187370117)) (node (lf 131404458762415) (lf 12483428410) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 1117019164847833190) (lf 14966972559) (lf 14966972559)) (node (lf 2056439) (lf 108861181181966) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190661) (lf 783712106397941788) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023591) (lf 9297942725255005323292) (lf 2023591) (lf 2023591)) (node (lf 14295834777) (lf 1112510064172433428) (lf 14295834777) (lf 14295834777)) (node (lf 114852675792889672658419772) (lf 7231970434992514236436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478164998020038606868) (lf 1026927929504596020) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557138589) (lf 1026913080728453160) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364451359) (lf 1112496872717058108) (lf 69825364451359) (lf 69825364451359)) (node (lf 9482770506747171569856) (lf 130853695766576) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1597587) (lf 3260741) (lf 8707854091473201627184) (lf 1597587)) (node (lf 97318121824393) (lf 109961632940060) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 9298113871936450363438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893035) (lf 8707601867903835865096) (lf 893035) (lf 893035))) (node (node (lf 17985536028) (lf 3416479) (lf 17985536028) (lf 17985536028)) (node (lf 1369129474381414440) (lf 14228258900) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 51132995510293) (lf 136354475212896) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566565) (lf 8117360104038119899150) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429659287) (lf 1134992877333479452) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 9150449837458353291292) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 11006271524) (lf 14967087323) (lf 14967087323)) (node (lf 139104664527037) (lf 1153002877057892372) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218076303) (lf 963875882702389312) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 123156577386536) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918370892693662) (lf 120952453726259) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211529) (lf 140750642741316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 990899676335702084) (lf 13221568645)) (node (lf 1342130966160048162) (lf 92368640770088) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794253) (lf 126455917625396) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 8117450172732132589576) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7600842271574581174410) (lf 9664225324) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1532083) (lf 17046831230) (lf 1532083) (lf 1532083)) (node (lf 134705007206597) (lf 16577003528) (lf 134705007206597) (lf 134705007206597)) (node (lf 1040503) (lf 999877188910710798) (lf 1040503) (lf 1040503))) (node (node (lf 12416393365) (lf 864783496760524840) (lf 12416393365) (lf 12416393365)) (node (lf 138001528610971) (lf 8412724189696705167388) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332555767837) (lf 16577511494) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358887615) (lf 130852219371546) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 1638595) (lf 1351717) (lf 1351717)) (node (lf 35738356260913) (lf 954865381221548076) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369789603) (lf 78074452492296) (lf 15369789603) (lf 15369789603)) (node (lf 3375385) (lf 129757271130206) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3211615) (lf 8191345269503022563398) (lf 10134610055)) (node (lf 4094042157) (lf 125353990062124) (lf 4094042157) (lf 4094042157)) (node (lf 129757137707204) (lf 8265105220901695832128) (lf 129757137707204) (lf 129757137707204)) (node (lf 140203773452463) (lf 9445732839631948070920) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 83572212203544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 7822176177757792567324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 891790799531458574) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523833403) (lf 107762072190996) (lf 8523833403) (lf 8523833403))) (node (node (lf 6862900449933387776138) (lf 125357412614188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860061) (lf 1008893184392396830) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 16577839214) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889590881) (lf 103365099356196) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229469349) (lf 1026943869671735392) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620096901296) (lf 138551887888428) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134706081079461) (lf 6936642379230459625480) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244331) (lf 8781496945983028166692) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 8191237171017337569328) (lf 1138821)) (node (lf 15503515783) (lf 16913031292) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 1117018059967332396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 9127460872) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 110512261177481) (lf 3195253) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780697969049742) (lf 1008911879311720512) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 22549241934) (lf 8412724220483030745172) (lf 22549241934) (lf 22549241934)) (node (lf 2056419) (lf 129751902421006) (lf 2056419) (lf 2056419))) (node (node (lf 7822122132367603810436) (lf 864776899690758172) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639465) (lf 900818891990007836) (lf 3825639465) (lf 3825639465)) (node (lf 16711950489) (lf 1071938083161489428) (lf 16711950489) (lf 16711950489)) (node (lf 141304224768221) (lf 882786896194338836) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719730837) (lf 878307492936286266) (lf 121508719730837) (lf 121508719730837)) (node (lf 864795044787683484) (lf 102265856147496) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 105785658228184424664121374) (lf 1071960072789655603) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162371) (lf 12617121852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 73733) (lf 3211591) (lf 8707746011679214305340) (lf 73733)) (node (lf 101716705222793) (lf 1026906486611935260) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 7084387492795500675124) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 792708306576998408) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014782356905990) (lf 3359103) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751733905) (lf 1008923973939626070) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262509764628) (lf 136354743648356) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 112434676557187076642734132) (lf 8117414147233648443406) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429708439) (lf 864777999202385950) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 1035937875927810076) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 12013928496) (lf 14967070931) (lf 14967070931)) (node (lf 9445872513900345131196) (lf 8707863083279293595668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 855771350710796430) (lf 1026927930309902400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575611) (lf 136350717116456) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 129754385449040) (lf 70925010329693) (lf 70925010329693)) (node (lf 3195149) (lf 129755660517446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1153029265336959044) (lf 1105927)) (node (lf 3288703013) (lf 963862688898400296) (lf 3288703013) (lf 3288703013)) (node (lf 1794255) (lf 9298023806540972556346) (lf 1794255) (lf 1794255)) (node (lf 130307833233612) (lf 9445615746041636225032) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 96766755192968) (lf 102264246198330) (lf 96766755192968) (lf 96766755192968)) (node (lf 33538661720085) (lf 8412417942723020161048) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 882803942382665736) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 8707863079980758712334) (lf 2089207) (lf 2089207))) (node (node (lf 32437673631771) (lf 13087604776) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 9371954881531346681884) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839366271999406669852) (lf 14764703795) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445881521099734106334) (lf 7231862351899992031258) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894308389) (lf 1008922874092453972) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421873) (lf 1116994970222805036) (lf 106115691421873) (lf 106115691421873)) (node (lf 8634112179769926238370) (lf 7231763262812585050120) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195163) (lf 140753327095916) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 999920069864292432) (lf 13356032135)) (node (lf 7315234853) (lf 139647641436204) (lf 7315234853) (lf 7315234853)) (node (lf 7449747535) (lf 138551351017536) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696787118) (lf 7305577264003856629774) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 29139004497941) (lf 1008889888743620632) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515699) (lf 810733698323677212) (lf 1515699) (lf 1515699)) (node (lf 16711868629) (lf 693635709898276884) (lf 16711868629) (lf 16711868629)) (node (lf 16980598971) (lf 122055723565076) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618172539877081226) (lf 136348770959404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221912093) (lf 7084360459103108497438) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811344076) (lf 792723702357032996) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 14167680482238421270592) (lf 120957285662756) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1026919682362613922) (lf 1135030260728823904) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630403) (lf 1026937269984591916) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 8707529810309797806088) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178801) (lf 8707745998485074772004) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 990882084149657636) (lf 155653)) (node (lf 1368103) (lf 1117018065000661092) (lf 1368103) (lf 1368103)) (node (lf 1459212463387459588) (lf 1008923970718318636) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892455) (lf 7231817306008113594376) (lf 1892455) (lf 1892455))) (node (node (lf 1188972293469052934) (lf 3195245) (lf 1071978764487606352) (lf 1188972293469052934)) (node (lf 7449485359) (lf 109963243552820) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1135023667752697940) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 6051225688587089690638) (lf 1007699) (lf 1007699))) (node (node (lf 83418980840616371454885892) (lf 1134990678310223896) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564851) (lf 10469343260) (lf 1564851) (lf 1564851)) (node (lf 16711868617) (lf 738671710735466516) (lf 16711868617) (lf 16711868617)) (node (lf 16846119099) (lf 7231862348601457147924) (lf 16846119099) (lf 16846119099))) (node (node (lf 4093878299) (lf 864790093830291508) (lf 4093878299) (lf 4093878299)) (node (lf 95507501207548606221221916) (lf 138549069316126) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976408625308) (lf 90167940087844) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358772929) (lf 103365904662576) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1204359) (lf 3375425) (lf 8707755012281399296048) (lf 1204359)) (node (lf 3288670245) (lf 10201727000) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504384708614) (lf 17046683692) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361843396968488) (lf 140746616209416) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176664227982) (lf 125357748519012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698586323) (lf 139652204838996) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 7231862345302922264590) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1008892087766876188) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 900822190524940316) (lf 8120705081) (lf 8120705081)) (node (lf 1117010369560772760) (lf 738675004706947098) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224719085) (lf 891794095449096212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120958896808084) (lf 13087752250) (lf 120958896808084) (lf 120958896808084)) (node (lf 1135012671898681500) (lf 1035937876733116456) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 140202833862815) (lf 1112511166905303108) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293443) (lf 140750105870396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3244363) (lf 1062952873400860732) (lf 303109)) (node (lf 828759099802173576) (lf 86871082631198) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876623) (lf 8412580087702768582708) (lf 876623) (lf 876623)) (node (lf 68726792478765) (lf 7231970428395444469768) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938927759) (lf 3309953) (lf 96217938927759) (lf 96217938927759)) (node (lf 105564995911824) (lf 1117015862554853472) (lf 105564995911824) (lf 105564995911824)) (node (lf 117112149942421) (lf 139654889193596) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 8707745986390446866446) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 10604339230) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228358203) (lf 8412670146501176623132) (lf 4228358203) (lf 4228358203)) (node (lf 9224371956933029675162) (lf 16577429564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023726687) (lf 103364428267546) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140077751713934) (lf 1144019867797536832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 864790088797028396) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490653) (lf 999920069864292403) (lf 141302345490653) (lf 141302345490653)) (node (lf 3162383) (lf 15838576720) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 9445732872617296904260) (lf 1543626759)) (node (lf 368677) (lf 1144006673993547816) (lf 368677) (lf 368677)) (node (lf 1925339) (lf 126456320278586) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 1062924286098538504) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 1179787) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 7895918118056491204636) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038163) (lf 12013649934) (lf 14967038163) (lf 14967038163)) (node (lf 17249018101) (lf 7231817312605183361044) (lf 17249018101) (lf 17249018101))) (node (node (lf 10404369013426366930962) (lf 102263909990444) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026781) (lf 138548935098396) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 16577708126) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105473) (lf 7305793443383040573466) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414891845003001860) (lf 1008923973604081750) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728433) (lf 1116998268757737516) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693605) (lf 8707502788712033533960) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 8117360116132747804708) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286727) (lf 3359031) (lf 1153011673150914596) (lf 286727)) (node (lf 11745435815) (lf 1117019164512288870) (lf 11745435815) (lf 11745435815)) (node (lf 112713432342661) (lf 1026943867054456876) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 8707556831907562078216) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 110511187370119) (lf 3162479) (lf 1153052355081388112) (lf 110511187370119)) (node (lf 97318524477583) (lf 954865385248292922) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 15302459492) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 96766553096206) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626131) (lf 878294296783290396) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564823) (lf 8486285986010308657180) (lf 1564823) (lf 1564823)) (node (lf 16711950549) (lf 98416223453204) (lf 16711950549) (lf 16711950549)) (node (lf 70926889492573) (lf 7231916391796985692180) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6241361941) (lf 963869285632622644) (lf 6241361941) (lf 6241361941)) (node (lf 139101174472891) (lf 109962437427240) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 1112497971423395888) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956119745) (lf 120958090969136) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335435) (lf 3178821) (lf 1062946276331094064) (lf 1335435)) (node (lf 89462576903014139050622984) (lf 783712106733486108) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127008023044231) (lf 102266258800686) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 738665111048454152) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 138551888052348) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 9150612004428334268512) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 8191093037137563779086) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893331) (lf 13087506460) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 9297996768450533867548) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 999883785980239898) (lf 6376104027) (lf 6376104027)) (node (lf 141304224653501) (lf 990873288056635412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 87421577519247) (lf 109964250579008) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 116559507521576) (lf 4362592287) (lf 4362592287)) (node (lf 8265145767599913156766) (lf 108857020432435) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3547567) (lf 122058944790596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 8707755023276515573828) (lf 4630814725)) (node (lf 7181017123) (lf 1116979578671136798) (lf 7181017123) (lf 7181017123)) (node (lf 1486246157188972610) (lf 1008916279774150708) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441399517228) (lf 8707709954294892953608) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 6420178585566483398790) (lf 86871083409438) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 417827) (lf 15436218470) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 666607519627640840) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 8707754993589701623822) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 107213658357800) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559963) (lf 117658213859356) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398294557) (lf 13288128563) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304358985967) (lf 120956614574106) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15235063971) (lf 125357748478052) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 1135006070465789996) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 1153057309192093790) (lf 1859683) (lf 1859683)) (node (lf 3326223) (lf 129757136912476) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 1062958370958999622) (lf 10134560903)) (node (lf 892973) (lf 116557896908844) (lf 892973) (lf 892973)) (node (lf 14832738501) (lf 1008916280579457088) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538181550126) (lf 9445723832432693313544) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403111059) (lf 138548129915004) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 6420223628153316507676) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430036119) (lf 882783596854009870) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 90169885884436) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 107215269134380) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860085) (lf 92369580261406) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928845) (lf 16577822828) (lf 123709890928845) (lf 123709890928845)) (node (lf 70927023808609) (lf 1062934181703188506) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125905424130211) (lf 14362894422) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231151800) (lf 123158724870188) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497681061) (lf 81372987424776) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457321) (lf 7305757420083579682852) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 8781713118765142343716) (lf 548899)) (node (lf 15503515811) (lf 16644137080) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 1144037459110920236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 103363220307976) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 110512261111941) (lf 3342703) (lf 8781713150650979549278) (lf 110512261111941)) (node (lf 131403519221903) (lf 1116994971833925690) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 16644636792) (lf 16040714383) (lf 16040714383)) (node (lf 2023651) (lf 9530114062) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 810733704162213916) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023575) (lf 9371729701549977747484) (lf 2023575) (lf 2023575)) (node (lf 16711852185) (lf 999880487445356564) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658288700) (lf 7305757411287486660628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 12080734260) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472885) (lf 11274649640) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 891816085010481203) (lf 69825364418591) (lf 69825364418591)) (node (lf 1157564759124213952) (lf 140749300564016) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1597603) (lf 3293509) (lf 8781641067768174051376) (lf 1597603)) (node (lf 101716705222821) (lf 954848892573876252) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 123156980039726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909419) (lf 9445471630853560107016) (lf 909419) (lf 909419))) (node (node (lf 147337511141380) (lf 3441021) (lf 147337511141380) (lf 147337511141380)) (node (lf 106114751783081) (lf 1117009265485086804) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879364) (lf 138553498501216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566549) (lf 8191147080333092323342) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546515) (lf 1135014318951071772) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 954873082634993692) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 12013830180) (lf 14832853203) (lf 14832853203)) (node (lf 139104664395965) (lf 8191345242015231868948) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122608365592731) (lf 963877535526600768) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 9298167911833444024360) (lf 8523341883) (lf 8523341883)) (node (lf 9371950412022486253726) (lf 120958292295760) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227913) (lf 13288210502) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 999906875724660804) (lf 11074183301)) (node (lf 1342130966965370924) (lf 837761899331797032) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925325) (lf 139650057355316) (lf 1925325) (lf 1925325)) (node (lf 139104127590605) (lf 8191237149027105013768) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7600842271574514024582) (lf 13087408172) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466531) (lf 1135043455203901560) (lf 1466531) (lf 1466531)) (node (lf 121510330671253) (lf 1112479277041090568) (lf 121510330671253) (lf 121510330671253)) (node (lf 974951) (lf 1152999578523009038) (lf 974951) (lf 974951))) (node (node (lf 12416393353) (lf 1008898684836642856) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844221082) (lf 123155772080156) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057693) (lf 655411) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204578824415) (lf 140747824168986) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 29140078370853) (lf 138551888011388) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862567473) (lf 1008908577555300396) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 6051171642093026263048) (lf 15772475619) (lf 15772475619)) (node (lf 3408153) (lf 130856782774366) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3277151) (lf 8781641079862801956934) (lf 11208351879)) (node (lf 59927477755949) (lf 1179692) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 8781713103371979554824) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 864774700667502616) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8264898035527627112476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 78070694699022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114833147) (lf 108861583835156) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043492070650799079562) (lf 1138732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221977645) (lf 1026907583170314270) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218653) (lf 17180917811) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889590849) (lf 107763145932836) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125905424130181) (lf 1035951068926492768) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 139651399532588) (lf 565315) (lf 565315)) (node (lf 130307497435301) (lf 7231790284410349322248) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309867) (lf 7305793448880598712356) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 8707746005082144538672) (lf 1204357)) (node (lf 8486285992611741450374) (lf 17046790270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1135032458745249836) (lf 1630279) (lf 1630279)) (node (lf 8121016421) (lf 120955406614536) (lf 8121016421) (lf 8121016421))) (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731410598) (lf 12886081600) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 123159530176596) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056403) (lf 130851414065166) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957885309074) (lf 109961632899100) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 8264952078723155656732) (lf 3825639449) (lf 3825639449)) (node (lf 16711753881) (lf 10335182874) (lf 16711753881) (lf 16711753881)) (node (lf 141304224768189) (lf 8117450179329202356244) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 103364630364308) (lf 109963646165050) (lf 103364630364308) (lf 103364630364308)) (node (lf 1135012671898730676) (lf 8265006128515753967656) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 105785658228184424395685918) (lf 1112497972765573188) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195139) (lf 120958896275516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 8781532987974186729532) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 10470162460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 8264979113515059462196) (lf 13490512009) (lf 13490512009)) (node (lf 16040943843) (lf 8117360100739585015816) (lf 16040943843) (lf 16040943843))) (node (node (lf 1216014783430647814) (lf 3383707) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 105564995961000) (lf 1117010364996714582) (lf 105564995961000) (lf 105564995961000)) (node (lf 14832804051) (lf 136354877866086) (lf 14832804051) (lf 14832804051)) (node (lf 16980582645) (lf 7305793436785970806798) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 109961767116830) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 13423050780) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 11812134960) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345000124) (lf 8781650059574266019860) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999886538786652302) (lf 1035935129564659776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 138549740404776) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 130849266335795) (lf 70925010329681) (lf 70925010329681)) (node (lf 3244301) (lf 130855172161606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 8191345268403510935620) (lf 1006706695)) (node (lf 4094042157) (lf 1008898685172187176) (lf 4094042157) (lf 4094042157)) (node (lf 1925327) (lf 1008916280176803898) (lf 1925327) (lf 1925327)) (node (lf 138554371817676) (lf 8117459179931387346952) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 11812348046) (lf 105562781081664) (lf 11812348046) (lf 11812348046)) (node (lf 93091568025198314593337380) (lf 9150287705672744402968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672326) (lf 1112497968739041288) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023655) (lf 8781650056275731136526) (lf 2023655) (lf 2023655))) (node (node (lf 50031738724379) (lf 1116999921246863400) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 125354795368476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861148) (lf 14765416540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445881521099734106302) (lf 738675006653104154) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894341157) (lf 14228217940) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744829) (lf 1135009369000722476) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 7305550239107557474312) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 140753461313646) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7305658333200028598407) (lf 3539303) (lf 1062970465587003472) (lf 7305658333200028598407)) (node (lf 7315365933) (lf 837765197866680366) (lf 7315365933) (lf 7315365933)) (node (lf 5436465167) (lf 139650862661696) (lf 5436465167) (lf 5436465167)) (node (lf 1144045712428351662) (lf 666610815545278478) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46731190542357) (lf 1026904287253135384) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564857) (lf 837755296490553372) (lf 1564857) (lf 1564857)) (node (lf 14430150809) (lf 9932529684) (lf 14430150809) (lf 14430150809)) (node (lf 17114816747) (lf 129752305074196) (lf 17114816747) (lf 17114816747))) (node (node (lf 1286173) (lf 138547794247724) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 8265006123018195828766) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265136760400524181660) (lf 1112485875990003748) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304359002361) (lf 122056797306916) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1026913085091496068) (lf 1144037459983581280) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728707) (lf 14227767340) (lf 1728707) (lf 1728707)) (node (lf 1062975421309026468) (lf 8781316786604770230280) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211569) (lf 9445615761434799013924) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 999889283538616356) (lf 286725)) (node (lf 3154452519) (lf 1135032459752079460) (lf 3154452519) (lf 3154452519)) (node (lf 1459221259480481796) (lf 1026938369496236076) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449927751) (lf 7305604282303086018568) (lf 7449927751) (lf 7449927751))) (node (node (lf 1188972293469052932) (lf 3244397) (lf 1153043558988234832) (lf 1188972293469052932)) (node (lf 61026184060943) (lf 1008905282241953844) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 15034024032) (lf 6375989263) (lf 6375989263)) (node (lf 111830139851395718072385586) (lf 7305604285601620901902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840616371656237060) (lf 1143997877564981272) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466535) (lf 1116978477548273692) (lf 1466535) (lf 1466535)) (node (lf 14430052505) (lf 1112496870032703508) (lf 14430052505) (lf 14430052505)) (node (lf 9372081034554964132026) (lf 738671708118220820) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241361947) (lf 878307492533633076) (lf 6241361947) (lf 6241361947)) (node (lf 95509714816837451367415836) (lf 139648580960286) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 1071946878650048548) (lf 1826911) (lf 1826911)) (node (lf 141304224751841) (lf 107763951239216) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1335431) (lf 3408193) (lf 8781541988576371720240) (lf 1335431)) (node (lf 2751766537) (lf 711654512695427100) (lf 2751766537) (lf 2751766537)) (node (lf 127007486189767) (lf 1135043453861691436) (lf 127007486189767) (lf 127007486189767)) (node (lf 197918938923048) (lf 6493992579054663139336) (lf 197918938923048) (lf 197918938923048))) (node (node (lf 7379454317793767399558) (lf 3473785) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1450033) (lf 126457260146790) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 126458199326806) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 7305649321597894688782) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080579607) (lf 1008913529384468508) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 8264979100320919928860) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253129368) (lf 846761396367941658) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224719069) (lf 8117459186528457113620) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302559) (lf 1135009370007896122) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 13423149096) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 1062957276212330564) (lf 140202699612319) (lf 140202699612319)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 3260747) (lf 891820483728162884) (lf 565253)) (node (lf 828759099802157192) (lf 109961767157790) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 745539) (lf 9150449850652492824628) (lf 745539) (lf 745539)) (node (lf 68726792429613) (lf 7305757404690416893960) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 113810124972175) (lf 9328681004) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 1135030261064368224) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 135805658841139) (lf 14832804037) (lf 14832804037)) (node (lf 16980549845) (lf 8781532962685419290638) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261038683667218440) (lf 1134993976845107230) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4094124059) (lf 116558702215196) (lf 4094124059) (lf 4094124059)) (node (lf 1810525) (lf 13153894451) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 107762474844186) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1335331) (lf 116561655455828) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 1008905279020367916) (lf 17114325179) (lf 17114325179)) (node (lf 17248821471) (lf 999920071542030428) (lf 17248821471) (lf 17248821471)) (node (lf 3211535) (lf 15972810832) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 8781713136357328388164) (lf 2617368583)) (node (lf 7315234853) (lf 95667175669804) (lf 7315234853) (lf 7315234853)) (node (lf 1794187) (lf 136351925076026) (lf 1794187) (lf 1794187)) (node (lf 13503584176538450182222) (lf 1152996279988125704) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10134659219) (lf 1179715) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 8264852999531353325596) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 16577052686) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 8117261028144852451348) (lf 16712114361) (lf 16712114361))) (node (node (lf 10404369013426501148690) (lf 102259078152236) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311931) (lf 139648446742556) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 15838576691) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023841401) (lf 882790194729222170) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414894044026257412) (lf 1035945571368353878) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197695665) (lf 1135012667535654956) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 8781289765007005958152) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 8191147092427720228900) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 8707854084876131860516) (lf 548871)) (node (lf 11342766215) (lf 1135033559263707238) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 1035951066443415596) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 9445426594857286320136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 84122371432581) (lf 3211631) (lf 8781650099156684619868) (lf 84122371432581)) (node (lf 131403519221927) (lf 1008908580776837178) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 1117018065336205412) (lf 13893165199) (lf 13893165199)) (node (lf 2007251) (lf 103363622961166) (lf 2007251) (lf 2007251))) (node (node (lf 86321931657349) (lf 85771235459100) (lf 86321931657349) (lf 86321931657349)) (node (lf 2023615) (lf 95667980976156) (lf 2023615) (lf 2023615)) (node (lf 15101239449) (lf 81371847065620) (lf 15101239449) (lf 15101239449)) (node (lf 70926889492541) (lf 7305703368091958116372) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569877) (lf 1008905281906409524) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021045) (lf 954855485616783400) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701855) (lf 1112510066051481648) (lf 69825498701855) (lf 69825498701855)) (node (lf 1157564759124410592) (lf 122057602613296) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1597579) (lf 3195205) (lf 1071953475720052784) (lf 1597579)) (node (lf 97318121824421) (lf 810733704497758236) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489772093634) (lf 13423198254) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 8117306057544056471560) (lf 7449976939) (lf 7449976939))) (node (node (lf 17985404932) (lf 3375485) (lf 17985404932) (lf 17985404932)) (node (lf 1369121227842879528) (lf 139651399680126) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8043744303020015894674) (lf 9298185957018279116896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 9445471634152094990350) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671562903) (lf 1116978478823964700) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 8265006121918684200988) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 1112511164086730778) (lf 6241869851) (lf 6241869851)) (node (lf 141304224522429) (lf 999880487445594132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218076311) (lf 954868683447631936) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523358271) (lf 9298113868637915480104) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194654) (lf 1071965570347876403) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3383707) (lf 129755526299716) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 8781541999571487998020) (lf 10000343173)) (node (lf 7181131821) (lf 1134993977180651550) (lf 7181131821) (lf 7181131821)) (node (lf 1695949) (lf 13423247412) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590572) (lf 7305793433487435923464) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7600770206283894702214) (lf 92368641548328) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 417811) (lf 16644178040) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 9127223304) (lf 14295802005) (lf 14295802005)) (node (lf 16443416757) (lf 8781541969884674048014) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715094446217) (lf 810740301231980584) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001528627387) (lf 9150548916650155622428) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725718605853) (lf 13289021510) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304358985951) (lf 122056126218266) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15235080355) (lf 126457260105830) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588751483038) (lf 1144013269854748716) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023779) (lf 5460875831733246869512) (lf 15504023779) (lf 15504023779)) (node (lf 3227925) (lf 130856648556636) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3342685) (lf 1071965570347958342) (lf 11208302727)) (node (lf 33538393350181) (lf 117657408553004) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480325) (lf 13423345728) (lf 15906480325) (lf 15906480325)) (node (lf 140203773485287) (lf 8707863076682223829000) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161207443) (lf 138551552508028) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 6862945485923151052828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 882783600276701198) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523849851) (lf 96766955749396) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008776339) (lf 123154631229484) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064438813) (lf 954849988058644510) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 15972810803) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023808577) (lf 8191345245313766752282) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125906229436579) (lf 1135024763170685014) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620231151792) (lf 126457259802668) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 125909316706469) (lf 6051198663690790535176) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162411) (lf 8117414159328276348964) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 8707709976285125509168) (lf 9518817198302440767492)) (node (lf 11745419399) (lf 16644595832) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 1035953265466703916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 107761266884616) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403384938639) (lf 1135009370343440442) (lf 131403384938639) (lf 131403384938639)) (node (lf 184724396580942) (lf 16913072252) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023635) (lf 120955809267726) (lf 2023635) (lf 2023635))) (node (node (lf 117110136348821) (lf 837755301926486044) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361316282518) (lf 6862999529118679597084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950537) (lf 1112511163684077588) (lf 16711950537) (lf 16711950537)) (node (lf 114852565098911132447113276) (lf 8117414150532183326740) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572230805) (lf 13087703092) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 7084360464600666636328) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424664186958) (lf 990895278289027123) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1157564758855778496) (lf 107764756545596) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 8781650074967428808752) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 963856091828633628) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 9298167915131978907694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 7231916385199915925512) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 97318524493969) (lf 1135023663994601556) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544200348022960848916) (lf 139653010145376) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7852564533) (lf 8781442890692871716878) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642899) (lf 1144000076588236828) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 1008916278163537948) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 16577232932) (lf 16846135515) (lf 16846135515)) (node (lf 139104127525053) (lf 8781641052375011262484) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122606218043535) (lf 1008911878976176192) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 125355600674856) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 122052099571763) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 120959567364166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 1062957271447371844) (lf 13221666949)) (node (lf 1342130966965354530) (lf 109962438246440) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1679499) (lf 8265006138411358617658) (lf 1679499) (lf 1679499)) (node (lf 1135037413930598604) (lf 8707745983091911983112) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97316511015049) (lf 95667176431662) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466515) (lf 1144050654458658936) (lf 1466515) (lf 1466515)) (node (lf 134704470204565) (lf 846775145363636232) (lf 134704470204565) (lf 134704470204565)) (node (lf 974935) (lf 8707854072781503954958) (lf 974935) (lf 974935))) (node (node (lf 828746454143238280) (lf 1026927928699289640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004373065261234) (lf 9150593952646429409308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725718556701) (lf 1466448) (lf 68725718556701) (lf 68725718556701)) (node (lf 140204578824383) (lf 6493992588950267789338) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 55528357437477) (lf 139651399639166) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241712) (lf 1026922976333217836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504007331) (lf 6493893499862860808200) (lf 15504007331) (lf 15504007331)) (node (lf 3490073) (lf 140752387571806) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 8781650087062056714310) (lf 13355835527)) (node (lf 7315267629) (lf 136349106503724) (lf 7315267629) (lf 7315267629)) (node (lf 5436465223) (lf 9371954901322555981888) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983726) (lf 9445804897225986129928) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944596496403) (lf 878307490654584856) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857884217955877012) (lf 92369446043676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255893) (lf 135799216144398) (lf 15101255893) (lf 15101255893)) (node (lf 16980599019) (lf 9932767252) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618172539944263818) (lf 548908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977629) (lf 10603560990) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 17181335680) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889394241) (lf 108862657576996) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125906229436549) (lf 15033524320) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 963886874261880876) (lf 581699) (lf 581699)) (node (lf 134705543946405) (lf 666607517010395144) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326251) (lf 882795692287361060) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 8781532981377116962864) (lf 1335429)) (node (lf 1384489) (lf 17047249022) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854511682) (lf 15435874348) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6913040425) (lf 122054918258696) (lf 6913040425) (lf 6913040425))) (node (node (lf 6198790635083801870468) (lf 3375481) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071953480082833550) (lf 116561655496788) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 22549364817) (lf 9298185950421209350228) (lf 22549364817) (lf 22549364817)) (node (lf 2056371) (lf 140747018862606) (lf 2056371) (lf 2056371))) (node (node (lf 7822230218758660702340) (lf 109964250284060) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639541) (lf 98966515908636) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227720) (lf 12013748250) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139105067180253) (lf 8191237155624174780436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120956816408724) (lf 963872584167505978) (lf 120956816408724) (lf 120956816408724)) (node (lf 9298023808194401697948) (lf 9150449844055423057960) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025195735) (lf 107764152664132) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227907) (lf 122058407919676) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 8117459208518689669180) (lf 2483101701)) (node (lf 828759099802173604) (lf 1116978479159509020) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490495625) (lf 9150422829054728552500) (lf 13490495625) (lf 13490495625)) (node (lf 16846282987) (lf 8191147077034557440008) (lf 16846282987) (lf 16846282987))) (node (node (lf 1216014783430770703) (lf 3408255) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318457376912) (lf 1144031962760986710) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916741) (lf 139653412798566) (lf 14295916741) (lf 14295916741)) (node (lf 16712114405) (lf 882783597659455502) (lf 16712114405) (lf 16712114405))) (node (node (lf 7895918115861830975622) (lf 963857191004717086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 1117002669220626460) (lf 16711622809) (lf 16711622809)) (node (lf 14967070875) (lf 16577331248) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513899808129212) (lf 9445732846229017837588) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581552459926) (lf 12886040640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 139649252048936) (lf 12953575583) (lf 12953575583)) (node (lf 70925010313297) (lf 135805658841168) (lf 70925010313297) (lf 70925010313297)) (node (lf 3260685) (lf 140750776959046) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 8781641078763290329156) (lf 1543577607)) (node (lf 401453) (lf 1026913083681701928) (lf 401453) (lf 401453)) (node (lf 1695883) (lf 13423296570) (lf 1695883) (lf 1695883)) (node (lf 1135037413930598604) (lf 8191246156226359771144) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96766755192968) (lf 13422952587) (lf 96766755192968) (lf 96766755192968)) (node (lf 93091568025198314593337364) (lf 900818891721572376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 74772159815688) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 84672327663636) (lf 2023639) (lf 2023639))) (node (node (lf 10404224882845128286226) (lf 1134999474403246120) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1548349) (lf 9298185919634883772444) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 16577691740) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099733975230) (lf 7231916395095520575514) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 14228676692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744817) (lf 1144016568389681196) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778806341) (lf 639585919246123016) (lf 6778806341) (lf 6778806341)) (node (lf 3293467) (lf 7231916400593078714404) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1071977664975962192) (lf 1122313)) (node (lf 1433647) (lf 109962840899630) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 9372062987713613070400) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 8191020979543525720078) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801155093) (lf 1035935126880305176) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515687) (lf 864776894657429532) (lf 1515687) (lf 1515687)) (node (lf 15101255881) (lf 12013699092) (lf 15101255881) (lf 15101255881)) (node (lf 17114816731) (lf 130851816718356) (lf 17114816731) (lf 17114816731))) (node (node (lf 1946378261) (lf 11678081070) (lf 1946378261) (lf 1946378261)) (node (lf 33538661785629) (lf 9150449838557864919070) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344028) (lf 882803944261713956) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304359002305) (lf 129753378816036) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412526037914533249156) (lf 1035953271707844708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1859779) (lf 1117009263874179116) (lf 1859779) (lf 1859779)) (node (lf 1099004218327990436) (lf 84671522357256) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244337) (lf 891802891542118436) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 1062939679261327396) (lf 548869)) (node (lf 6912548903) (lf 1144039659006836836) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910645915652) (lf 1035945568885194796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563297027211302) (lf 693629114774667272) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 84122371432583) (lf 3309933) (lf 1071986461069115472) (lf 84122371432583)) (node (lf 7449468943) (lf 12080775220) (lf 7449468943) (lf 7449468943)) (node (lf 7449731087) (lf 1135030264822464608) (lf 7449731087) (lf 7449731087)) (node (lf 2023669) (lf 8191048001141289992206) (lf 2023669) (lf 2023669))) (node (node (lf 86321931657363) (lf 711654512359882780) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466519) (lf 1134992876326191132) (lf 1466519) (lf 1466519)) (node (lf 16711868569) (lf 891794094777851924) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 8117306064141126238228) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569883) (lf 109963243511860) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187765) (lf 810740295393443880) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690034775) (lf 1071955128611618852) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224751809) (lf 108863462883376) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597575) (lf 3440961) (lf 990888681219424304) (lf 1597575)) (node (lf 3288670217) (lf 756690508969213980) (lf 3288670217) (lf 3288670217)) (node (lf 127008023060679) (lf 1144050653250650156) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843396968488) (lf 6936714436824497684488) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 7379454317793767399556) (lf 3506553) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189365801) (lf 1638544) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698602707) (lf 136353804124246) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 738668409583337486) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1026906486276390940) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 102265050841116) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867118911640) (lf 891797393312735258) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224719037) (lf 8191246162823429537812) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 52228882915343) (lf 1144016569262653498) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 1117002670025932840) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 1071964475467087940) (lf 140202699579551) (lf 140202699579551)) (node (lf 3416479) (lf 13153992772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 8117459212916736180292) (lf 2483200005)) (node (lf 3154485283) (lf 963857191340261406) (lf 3154485283) (lf 3154485283)) (node (lf 876611) (lf 9298023803242437673012) (lf 876611) (lf 876611)) (node (lf 1639378441399517284) (lf 8117414143935113560072) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 113811198713999) (lf 85771571781660) (lf 113811198713999) (lf 113811198713999)) (node (lf 434227) (lf 1144037460319125600) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 1112467182413004808) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 9445615749340171108366) (lf 16980549813) (lf 16980549813))) (node (node (lf 84122774184073) (lf 1144001176099864606) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341787) (lf 9298113862040845713436) (lf 4228341787) (lf 4228341787)) (node (lf 68725987057755) (lf 13154803780) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138711704186634616894) (lf 108861986488346) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 303139) (lf 117661167083606) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 12080021548) (lf 12819226783) (lf 12819226783)) (node (lf 17248821469) (lf 1112518865097424988) (lf 17248821469) (lf 17248821469)) (node (lf 3244303) (lf 17180917840) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3178845) (lf 990900775847329862) (lf 4764852231)) (node (lf 499757) (lf 102264245534764) (lf 499757) (lf 499757)) (node (lf 1925259) (lf 138550948364346) (lf 1925259) (lf 1925259)) (node (lf 13503516619794991923246) (lf 8191345235418162102280) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 1597584) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 9371657643955939688476) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038151) (lf 1112479277443743758) (lf 14967038151) (lf 14967038151)) (node (lf 17249018041) (lf 8707556838504631844884) (lf 17249018041) (lf 17249018041))) (node (node (lf 87421711769747) (lf 107214866432044) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064504365) (lf 9298275991627431346204) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733455517) (lf 15839158380) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023841377) (lf 9445615755937240875034) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274414894044227608580) (lf 1035945575126450262) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194305118384) (lf 1144019866924613676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162274341) (lf 9445372551661757775880) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309861) (lf 8707655926492527198244) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 8781641061171104284708) (lf 286739)) (node (lf 15503532199) (lf 1135033563021803622) (lf 15503532199) (lf 15503532199)) (node (lf 125908377247941) (lf 15033172012) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 90169080578056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 92919001325701) (lf 3285391) (lf 8781713149551467921500) (lf 92919001325701)) (node (lf 105015240155279) (lf 1035930178541109306) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 15436677222) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 107761669537806) (lf 2007219) (lf 2007219))) (node (node (lf 99516339658901) (lf 85766403620892) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368215) (lf 9150368772665060474908) (lf 1368215) (lf 1368215)) (node (lf 16711852233) (lf 990890334245060628) (lf 16711852233) (lf 16711852233)) (node (lf 68726792364093) (lf 8781442893991406600212) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6241624093) (lf 1026919680415924276) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021021) (lf 963862685005742120) (lf 139100906021021) (lf 139100906021021)) (node (lf 52232909938719) (lf 882808893070671932) (lf 52232909938719) (lf 52232909938719)) (node (lf 1157564759124410560) (lf 129754184122416) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1335443) (lf 3227973) (lf 8191345257408394657840) (lf 1335443)) (node (lf 92919941079177) (lf 837755302262030364) (lf 92919941079177) (lf 92919941079177)) (node (lf 7896134315035445444742) (lf 8265096203806836424750) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 8191093033839028895752) (lf 8255283307) (lf 8255283307))) (node (node (lf 17985536004) (lf 3391869) (lf 17985536004) (lf 17985536004)) (node (lf 1369129474381430828) (lf 1008922874427998292) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 126458870415456) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 7231916388498450808846) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893319) (lf 1116999920441557020) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 105563585773596) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 1071941381091909658) (lf 6376087579) (lf 6376087579)) (node (lf 139104664527069) (lf 1071938082557263892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 117659019165736) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161129118) (lf 1112519963132674118) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178761) (lf 130855037943876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 9445624786226239815748) (lf 11074084997)) (node (lf 1342104577880981538) (lf 1144001176435408926) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679555) (lf 123157382692916) (lf 1679555) (lf 1679555)) (node (lf 1639378441399468076) (lf 882780299124572168) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7600842263877932630150) (lf 9664815148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482931) (lf 16912613500) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 12013600776) (lf 16443416725) (lf 16443416725)) (node (lf 991351) (lf 990869989521752078) (lf 991351) (lf 991351))) (node (node (lf 10268876937) (lf 878300894658461736) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393243) (lf 9371909845535072895004) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 13288529990) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358887647) (lf 129752707727386) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1017911383462019235) (lf 1638539) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 864793387331960876) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 5682236760618164142088) (lf 15772459235) (lf 15772459235)) (node (lf 3277077) (lf 140752253354076) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3162463) (lf 1153030364848586822) (lf 13355786375)) (node (lf 3288703013) (lf 123154966773804) (lf 3288703013) (lf 3288703013)) (node (lf 15906611405) (lf 8265096213702441074752) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452495) (lf 8781650052977196253192) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 756688309610414104) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 900812294920142876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 891790796242968590) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 103364025614356) (lf 8389615675) (lf 8389615675))) (node (node (lf 120407194820755) (lf 125353654517804) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860077) (lf 963857187447603230) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928797) (lf 15973376110) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023611969) (lf 96768029491236) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517145063557) (lf 1144031962425442390) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231119024) (lf 1638444) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 134706081079493) (lf 6493920521460625080328) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195179) (lf 8707709969688055742500) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 8117450194722365145136) (lf 1106053)) (node (lf 15503581351) (lf 16912572540) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 15301640236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 108860778528776) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 110511187435657) (lf 3359091) (lf 110511187435657) (lf 110511187435657)) (node (lf 131404458745999) (lf 109964048859200) (lf 131404458745999) (lf 131404458745999)) (node (lf 184724396580942) (lf 17047289982) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023603) (lf 122055320911886) (lf 2023603) (lf 2023603))) (node (node (lf 6641530511650192507012) (lf 878304192388087836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 7084360458003596869660) (lf 1515577) (lf 1515577)) (node (lf 15101141145) (lf 1071938082557026324) (lf 15101141145) (lf 15101141145)) (node (lf 141304224768237) (lf 7305793440084505690132) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121508719730843) (lf 864793392365174842) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 98967321215016) (lf 139100905971869) (lf 139100905971869)) (node (lf 105784551419033653416149022) (lf 1112510066856788028) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1157563659344150720) (lf 108864268189756) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1089541) (lf 3162439) (lf 7305793462074738245692) (lf 1089541)) (node (lf 101716168319113) (lf 1008892088102420508) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 139649654702126) (lf 13490512069) (lf 13490512069)) (node (lf 15906726115) (lf 7305703361494888349704) (lf 15906726115) (lf 15906726115))) (node (node (lf 25840603750407) (lf 3539325) (lf 25840603750407) (lf 25840603750407)) (node (lf 106114751783057) (lf 1144030863249358932) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308438262509879316) (lf 126459138850916) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852433461) (lf 7305757407988951777294) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 810734803673841694) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 1026930676673052700) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 11811577904) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513900345131228) (lf 9445723839029763080212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122608365592719) (lf 1026926277485690944) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 126455112319016) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051153) (lf 135804584968272) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178765) (lf 122059079008326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 1071964470836330564) (lf 13221798021)) (node (lf 1342130966965370914) (lf 954855489643642920) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695939) (lf 9150449853951027707962) (lf 1695939) (lf 1695939)) (node (lf 138554371817700) (lf 8781532959386884407304) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731948680) (lf 98965711314996) (lf 9731948680) (lf 9731948680)) (node (lf 1482805) (lf 900805697581842456) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1112492471180820488) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 8781641049076476379150) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 11275427880) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9298167905236374257692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 2023504) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140203773386943) (lf 6936714446720102334490) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29139809902597) (lf 963886877818667092) (lf 29139809902597) (lf 29139809902597)) (node (lf 11806492703664705601592) (lf 12482723884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772442787) (lf 6936615357632695353352) (lf 15772442787) (lf 15772442787)) (node (lf 3162395) (lf 130857722298476) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 8781713137456840015942) (lf 13355901063)) (node (lf 4094009381) (lf 138548129792044) (lf 4094009381) (lf 4094009381)) (node (lf 6376005711) (lf 136352327729216) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 81373390077966) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46731190509587) (lf 109961364463640) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123072213014) (lf 9297915703657241051164) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150857) (lf 990869989521514510) (lf 14430150857) (lf 14430150857)) (node (lf 16980599003) (lf 120956211920916) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 1597484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 1144001175226777630) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053652125) (lf 17181892736) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926620958785) (lf 11006509092) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 810740302977712260) (lf 15033983072) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1614019) (lf 1008922871206674476) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260036) (lf 8191020976244990836744) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440943) (lf 8191237164420267802660) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 891809488611885104) (lf 1597573)) (node (lf 2751782921) (lf 1144052853146370172) (lf 2751782921) (lf 2751782921)) (node (lf 12027664488512300269574) (lf 16643981356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121016361) (lf 129751499767816) (lf 8121016361) (lf 8121016361))) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176731410574) (lf 117661167124566) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167571) (lf 136353669906516) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 6493992582353198022670) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957683957892) (lf 954848892238331932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 9297969746852769595420) (lf 4362543145) (lf 4362543145)) (node (lf 1008923978503880856) (lf 10335739930) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 139105067180221) (lf 8781532965983954173972) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120958896808090) (lf 1008908580441292858) (lf 120958896808090) (lf 120958896808090)) (node (lf 1135012671898730652) (lf 9371810772940340330536) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 140202833862871) (lf 135802840023108) (lf 140202833862871) (lf 140202833862871)) (node (lf 3252619) (lf 129754989428796) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 8707755018878469062716) (lf 4630585349)) (node (lf 792726454291169416) (lf 1134992877669023772) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 110514207752328) (lf 9297996781644673400884) (lf 110514207752328) (lf 110514207752328)) (node (lf 1126030764565946594) (lf 8707655911099364409352) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9961593105864873598982) (lf 3441023) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105564995960976) (lf 1026943870007279712) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916693) (lf 138555109113976) (lf 14295916693) (lf 14295916693)) (node (lf 16712114389) (lf 8117450176030667472910) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253401) (lf 1008893187278503966) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 1135017067730141212) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14698569883) (lf 12616958003) (lf 14698569883) (lf 14698569883)) (node (lf 9445872510601273245884) (lf 90170288537626) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 999903581552459918) (lf 13087801408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114341567) (lf 11677319212) (lf 17114341567) (lf 17114341567)) (node (lf 1585337444088922192) (lf 140746078945331) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3293453) (lf 14764703824) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 9445723865418042146884) (lf 2617319431)) (node (lf 7315267629) (lf 11275468840) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 116560715481146) (lf 1794243) (lf 1794243)) (node (lf 138554371768524) (lf 9445624753240890982408) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 11812348040) (lf 123154967126112) (lf 11812348040) (lf 11812348040)) (node (lf 93091568007182266614972436) (lf 123155503644696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419007622332438) (lf 1071955126732570632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 6051225691885624573972) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033204142098) (lf 98965375057964) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026805) (lf 126454307012636) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441811996) (lf 14898937907) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445881518900173848766) (lf 8117414153830718210074) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274414894044227608610) (lf 1135023663659057236) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171377) (lf 109964048203820) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806309) (lf 8117206978352254140424) (lf 6778806309) (lf 6778806309)) (node (lf 3490077) (lf 7305703376888051138596) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188963496369373188) (lf 3309929) (lf 1153042459476590672) (lf 1188963496369373188)) (node (lf 4228259887) (lf 11678122030) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1008922878186094676) (lf 7449731143) (lf 7449731143)) (node (lf 1007733) (lf 8707529813608332689422) (lf 1007733) (lf 1007733))) (node (node (lf 46732801187861) (lf 10201686040) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515671) (lf 954848888547016732) (lf 1515671) (lf 1515671)) (node (lf 16711950551) (lf 9933086740) (lf 16711950551) (lf 16711950551)) (node (lf 17114816699) (lf 140747421515796) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537051025429) (lf 13087653934) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 126454441230366) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976811278492) (lf 891802890870874148) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358969569) (lf 130852890460196) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1026919682161262724) (lf 15301959780) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 1135023662652096556) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 6051225685288554807304) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 8707755005684329529380) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p40226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c232845d015602a4014801905f20bec17f83370dca0cf447b85150a1e04744e587d5135a26d447986b701fa049c44b8997128a270c50f89ad0d6e26d42328455015615e44e0854f1dca0d1c3d449458daa0ecc3d4489781560d6c37c86ff13821d9c4e147d589b200b40148465095a0bfc17d82f90daa275c09387d513b21adc07e89450d32225c4cf86f9131e27e43b489fa912f1adc36a8896928b02ac1ad899f112f0e9c3d446858f5a225c34247d5824e0bfc17e82fb05f20c6436a84d901561dbc4a289a506b6276c09386d50d6e03f40a087d50fa21d743d68585138b217c08649a5824e1b5434c89c50c2a127c07e841b0282137c88887d0928b1dbc016802908ca12b418c89450d32271435b80fd134a263c4e649c5933a1bcc4f049a58eea0c6416386b701fa05043ea87d10de61eb450689a51016081c4f2494588ba1dbc232831901560d6c4a285ab0eba27124ebc46508ba02ac0548cca9397070c26c846511ee143c28a833d066e0bfc17d895706321b5c22e80ab0152272c4eb8ccb920623e43b78905143f1bcc894875c93af0bec18c89d713b527961d382f693af049c16386d50156127c35b80fd02861f443e987ad0f4e217c4018857021a0b7425b835d06be16e45ce899e93971b544d689b511e6127c35b80fd024e050c3e887d30f5a1e9c42f8857021a16e425b49c793161f4a4e2c9e10d6e03f43ea49b18b9a185247bc02100320cf405188f6933720944c5c8b11005251605580a9037124ee37f875c91ef44b446e47a986320b1c112821f217a0b7a18bc7ad10160bda0e1c1c309fe266a0e1c1c30a0627a20e1c6d70f521ba418b898b13921b5c374833d0a3e0cdc17f82fb03861b5c374833713521b5c37482fb0ede24ec19e88f6927704944ea86f30eba169c49d41c3815602a44818125136227044a2876f0386169c50f49b18eea26a24cec9df0eea26b23d4c6c10f5200ac36080190d7a07f435f86bb12ae119422a802913d2140c27f85070af204744e489c5133a07644e5499d91ee03f4783854f13a5266e28a89c6862f0c5c287898b89f2271a18bc98b062e275c28189c493170cc43d4c98b0a06261a18bc02900320cc419e811d066e255c01580210d6e266c4f280fd062e140c0518ccb044a07dc6814317858e0c5c4d887a9133927b640187a70fa605024cdc9e9066e140c4cd89a8934f07dc2fe499b8a0613fc4ab899b13ca03f435b8317134e27243ba89cd0de6285a4e6c7750ede1f5437c8a1e9337266c4e649a785f60be4055835b09fe279407e86b7062e27b44fa87d5858e1dbc4d387a982820d7c3ea82dd0f52201a4f6c2fb05f202ac1ad86d712ae1d6c33889a112fa081489d49e5867a23fa4cdc207227a44ec4cd899d85f60be4055899d06b61bfc37c89ef0ed227b24e6c9e50a0627324cdc2fb05f202ac28184ff1392266c3b7835b0dfe275289ec3371362140c4d4513b8d6e0b1c19e8317074e0d7c17b880b0f5a200416e82db01fa074c47850bb82820bdc85d87d0a2731aec3745137877e1bcc89ad0fd0eb944ce1ca819ea2631a7418a512f8de61a92896c0a901ad43f6232845d015602a4016802b004200642d590fd037144ae36582f2a25306e42d55127815600a400c811d0232067c1c882baa24b061477b51238f521f52890c5a70385263e16886d90dfe1a924b7c96f03aa074c4c7496f92de07644af511f859e0bba179c2cf05e54476015801903f5240e47c89030eea23ca88dc14f014544661358fe6a22f02a46ed82811c6d445605480daa22709ac318864aa22322ec42f510f8de61d6a14fc26b1c610a7614e8309053d44360e4821a8f9f223c3e7510b8a6e05ca39fc2d106aa1a4418a42ed859e0bb239ec73f0d121cf2884c2d10df20d625cfc6990bf12e7616883528c030bdc85d88228bf71b6c10985d50c250fc62fd868b0c010fb61f882fb07d92e6e5cf8b9b0ed62e72883cc77197e1da4660510581ce05ca881c6c90bed440619c8242910b0f941ee831490ff139c2174625906618943d2c7a510fd20be44287f7913620ba270c6d509c10a2614482f70fee228c40750ff87f210c2122c20f0c2d08fe11f82fd048943f6096812b0b56119401a50fb8152033a87cc2170b9a184a87bc04304de43d605790f3855a43c63dc88ab0ff543be05480cd019e028404f8139078e0ce484e50ed91521fb2875c3f30f6e20ac20184af016643a60bd8580a1cf0fcc2f0803f08091e7e05787bb0f3e20bc20250e58bc21922871c32b07d543862ad90df8f7a4376447886aa1b70fcc2f38404a1b31b0c35250d7807a089404047f38f4a1fca86ac63508d1434e02583f3080a0794868c8330fcf21d43f350cf8a721a923f7c8ab0fdd433614280baa15342a43f750cb8a7a11a2852c043214a02ba864c0610101431e319828304a1431602582230bca0782861c3390479430619a83ee906f22a441b50bf8c62192285ec2f7100242ee45d880aa17308d405050b78fda22a43db50b580ce02ea859c44304a142c63db90af91521f0a856c8a90fad42ae3ec90a991561f12853c88710ea1efa852c1e121471eec3f2c89b0fc942862a786b30e25043624f84dc820f041c0868034a13f123c33d509d8db6083c18a509b878a1bfc1ab50998926034a84bc1eb03e600d265dccbb0c3a2ee284ac20f0c25) (ReplayFast.packedGroup 6 0x35c46348958f5a1f4c47d81d710be14244c388f112351f4e3d681d70052006442f88f70231167e0e183290f5a075c01480190b3e217c3e980f3022e04640a18393065613d41f583bd11291f4e0eb87ad03860ca42cf885f015602a447d87d30286048c09288f9037e241a47cc0ab0152008400c89a71bd6170405181bb09fa22523e9c1d70f5a070c194859f10be0ebc05580a90fa60ef40dc812302891f4e194846508ba1f4c48980fd123e15b427a88038b6617223e9c0f9126e1e9e09281448b3f070c3d681d70fa61e9c40188f90d5a12bc19480290032217c08c88fb095e00a400c8119015602a448285c1037624d4489859f126d24d616380fd05ba0d741a9894d12e5241625787a9058e23c407e890905be074c48648f991f2276a42fc57310bd23ee167839306561b1c17848f983ae23de28489ce90bf02ac89947d18db626c23d6c3af03ae070c3d687d111e6142442f876d13a923ce05580290032046408e8397033d217e28489a88fa31eb43e880ab033a1db448189348f5b02ac0548029003217042b9856d037604643d6876d120a24d44f0859f128d1eb60148019023202ac05481bb123226b4479859f12710ebe0eb88fb075e17042b9856d1016250c0148019023223fc49489db0b3f03ec4a943af8386075c47d89510b4616142cf87ad075d1f46055819d120624623d4c98911ee244a1d7c7070e8202a4010801911fe255c4de83bf11c6200447c80db01ae028c3d4850906ba0e541c99127075e264a3d6c6cf0152008400c8323128623fc4f48949024a238c0a280d70fa2028c3d6850910be04344ed49518de61b643ae83c5079226844a8897c92a702ac0548e771df2069c76e492781ae067446348fb924e0efc40089a111c623ec4a8c24912e52526054807d01ae238a493c1c3142e1dcc4de48fb92fa23e605482b707de0bf414c48f781f6269a405c0ab0152168c0dd480181560b4437f835a875f0ca436782c70d5e23c44888915120e08141d7812505ee202c3d6880105ba03f448f8509123523c607c89a6912b049c092893c83af25cc0eb889513e9209e41388a19146228244ac99d0385075e0e181d70fab27d43b88a1683af070c0eb87d5005600641ca839303ee255c00c8029022e264c49481d3112a03e447f489581563c1c0c28ede8fab27d43b8876b0f53119c22a8a1b142e1cf43798659053f1b0c39d41d78386119422a80290032075c2bd829f033204744db832b07d60efc1d3c9f50ed6286a14fc1c303ae115423285790af602ac14f819b072a25b214fc1c303ae115423285790af602ac0158019033623dc1ca838f0e6a07dc44a829f0eee260c4d6895111e6074c07e8eea853f00ac00c81f70dbe148429386cf12a6276447c89fb133e26344da89270d5a1f540e980fd074e10f449f829f024a1ea2452d123114d0bd616782f483af070c26484c5098e075a44ac76b0eda26d21a9c0ab05a20d4a3f5c7eb112a2292462c2cf06560bc20ebc46508aa02ac0eb819b0afe23144a4895f11e223ec4864949815644240cd80a9059e0bc417d82ff065606e44ae8923133e26d449f8363129125763bb8968918b02ac22a8465033615fc88480a9118a0b3c17882fb05fe0cac0dc899d0156248c4cf89b5127e0de44a4c1591e852316015801903ee252446248fb81f223ea4a4c99303a625224a6c37d06ce24524a4c2671ee123ee05588ef9dba060c77748c58156066c4778909129a0df407c8eee83af12bc015801912ba15d439a81d711de254c484877712a20e4c4a6894903ee03e41318eea83af23ec4e187070056006448688f1118a257c0fb80f91dd63bc477d81d703b218c4325882f080d270e1c9896d92d21ddc4b648fb91f60e4c4dbc9f5133b1ddc4de48fb805600640fb88fa924f18841f889f091f7264c0e9862107e2249c47d80f91dd5257623284550afe26dc4ae8391133925764a9877112b927064c5889e936f26dc4fc8773136926de3b88777138125ee4b6877112f5267630f8621136e1dc44f8899d13e526de502899d141906fe1de81b8837706ec18581be933b17344ce4903934e062c48149a7815625124d2c6d9226d26760158019134d1f561e587d4932f3b840c28f1492df09ac77d4945a24a3b72481c0ab1dee05f47a548f788ca1154055819d03360e5c2bc48978b9a17da1a9c3b906a51f5605580a9027244820e1ca1303860d1c4c947098dae1af44d882fd0dd10d1e36b86c106621ba20e1c1c30a2a273a0e1c6d7068e1ba435f89db12ae070c36b83470dd21a9c35e86bb0d7e00ac16b801903fa1c243ea845508ca15e4344831909b200a447b8a050ece281c1df875d21fa047447d896f112d23de22a84650af2136436b88f70a36274c3b389d5077e44d247bc1d906320b5c0148019023a23fc44bc2c70daa049c07e82df1e0e20042dc87ad13891c2622a84650af200b400c841906320b5c16386d5005227644f889f9093e07644e4851b023a23e407e82df1e0e3c0c40087090bba1a123eac319058e1f5444b89d913e227e40ec837705b6200c3d387d31392146c4818127028303f40a048978faa0c643ba899d140a076444b89030a36274a44bc2c7024e03f44f682de8fab1154232857900320b5c01489ad136a26dc4e081d90a9e26a428d811d120603f4783434792ae0b5c0e186d509b2)) (q (ReplayFast.packedGroup 6 0x11d47b485bd1f793da623a91331f49286e01c8080886328142188a1b225211ac7b4907708ea3ed423a8443220b3b8c7dc507788ea3e5a7b4c47508f211ec2218441226616d42288455089a41dc748913502f6062c0c291370b5e1d3c79491051ed144d605880ad006e00e40208fb91de6385c13a8069087a053c7c380d5013d41de2da8451089a1efc43a8887226a154c0c290770e9e16bc748913783623d1a83bd07704d6192a89acfbb1f7209ac228844d0b6a1d3c2d485af0f6e22a43eb87bf10ea221c227864b0c921c1c2ed8e91034a06c47a3815f01c2038c77984cd00aa105c28185050f2204641c8811ca26711ac23a8fb4a253286c23a8fa48fb7223c3ed5127a09609ec05887b711521f5c1a28160a17b139c2d44a1b8862281423c847b0b6a286c85e512180a2028a38dc71b0e4e1a9287ec06f087243fa87bc2990cf943d611190f69337266c1eb50bd88a2113c22684e70b521d3c85e807510fe10dc7d750bd9d8a11ac76b4a1b88f211ec2da8451089e11342a2847109ce10dc2d4842f0e9e01d474d49a59102221c45488750fae1efc4d24a07943602ba218ca050862281a78ac4cd02313b8e3878ee29e0f1334073805502313b8e13d818f0c963b8685380b09dbf113c22a8ccb85aa0b4c01a4a1f815a286e853864a886311ac23a847708f211ec22085b5089e113450d8fb71fa6358c6b08fd11d2e10dc03a842f0862139427586090c1e287c76f852719961d2c3a88c810d4a0c542a7855102a2325459d87270345332e6b08d6319960c5419a87949997114c2268cca9dbf114c22686e7062a340e3a88ccb852e19e250fcd611ac6114c22884af09f213342658ef90d4a01040c5874b015a1f04410886d0aba1c1c38787910e0a3e741dc83e10629286e2358fc8942700e411390f4941b1b9c3cb4a0588ee11b47d58a1b142611b423a847b0b6a114c228844d140a28343a78aa70b5e19e406184e71d75286e237846d1f52285e2de8fb0942711b423b8a131f551ffe43a87fe942711b423a8453089a2814506874f0ce6109c7d24a0d88ea11e4273904c940f11dc7d54a0588da11e42da8451089a16a43a78fae93eb21544368497088215624bec04512f927ce02a846b09a6104a4f8c041016627b6853864893d321d444345b180ae105a2d6c5b108b216b24f2c45b08c616aa49dc6d9078a24ea3aec6d90eb92786028843d082d276e19d824293af0b3c087832f05e127560e390a48f8701fc3e188a90f5d274e0c28f8a939b1f04318882110932124225499d905a21324b6c045126b02bc46cc49711ab1f044108854919702bc3dd880b81021ece44d87b28f5b23a43b888de837f119c22e80a9037e44543d6880b053a0eec14c82170ce5202e0548e8b08ce117433c89cc8f5b1eb41df880b11aa232a0dfc0a901b602a474580ab1e8225b40d38f8d037e1eb41df88d581563d040158019015223641a281591f06231c1c888cf0492098c46a8f6f126a07da4b6c0a91d1602ac46581bb133a25b40df874f139b23541438f90939722ac44147ab8ec61eaa4e4c0ab01520ef409c81b8837f1194055845d015216bc2d484e9037d2716232845d21fa0efc2d449c38a0216ca4dec2fd07dd0d261648159069126de1648348936b0bfc17d81b8933b02ac054899c9337208c45cc8bb11710f564cd83d4936314bc0d3815e935b0c2c1f749a981c6057a4d3c973015d2696056800302bd26863e2882d915620b24b6c0ab015225b24cfc837110126761de83ef05fe06e24c9c0e3131b02b44c4c15f130f42b43db497d92fa02b24c1c4c90af525f620189738f82208441a496d878e0a6418781b892d320ec44d87c692bf21bc454884a92bb09ac24080670162255e85880b892a7070c7c94951829e027a402c8a31009253607e82dc902722ec4094949878e0a624a1c1f1073124e60c28ee29223244448a8249121923fe0c28dfc91ef0aa446a48f3841e18523d5c3a711ee0e9c014801911e617042b98929127202ac05481bb1286276c4a980fb0f5623fa479c0ab129206741d387ab11e525261d38029003224a448189398f56046249bc3bb1269241648188c685df1b0c19982cf072607c417747d581f227b416e43a783860e9c42f8808874f1f540e18333072a241436181d7142624a41d386c307260e54233845d015200b4014802100321b6437983bf0eba443c49a8677041e17344d8887f09ce10dc4d285f7022e1cd4481493584160acc14c49058faa070c00c8393005607fc1998905047a0ae447149078dae44e2482c46708ba0c24188820b041e19dc88783a72272284a47cc4e70b5523c625d86a4914b082c14c48958d361cea3eac1c30faa217e36b833b2271215e1e48676901327d44ce8a128fab070c4fa8a130eee0e9c4de8333077e0faa3e9c30905f6090a374c6d706761ba20ebc6d70dd1070e0e188090eee1dac3ea87d303ae26f450d89cf0a0a2692404c7d313e92006015801903f60bca3eac1c30faa1f4e3d581d68f5b0f1440047ab8a2e273a3d4c7ab10110b7616382dc8b3f1b643798758875f22c442b41d7875e075c50d4143914a050a0ebc1c303ae1d9450b41d791fe1eb43e988fb0b3e01f40eb885f015602a447c87a90b82035c0dd88d701f2254c46547a983ae1eb442f859f11f21f4c47d889511e21ea247cc07d0152) (q (ReplayFast.packedGroup 6 0x5ca256c3fb0959104e1fb84128ebf1b643af40f185aa03c2178c2cf05e1185636d86148c331b6c30c46118db6184284ac6db2129184e36d86128c2f1b6c30b443387f210ca217c3f9085d17661fe85d888230fdc208441987ee106220bc3f7082d10561fb8414839f0b4c0e740d181520342066c0a9019913ce36e84f2940b0fdc8eb40cf8926033a34bc697140927ce1fb89f283871d8c0e1488f895e15ea439c88f10e526260be80e3131202ca8edc60f0435476641687b0a3af015c23584d10bea10628eac48b08d1468e29a91a2a3770fcc8dd51d387f210dc4f9513b88d644ea47cc48911f1474622684590af5473e145910ca39b0a2c18a489190ea22428e5c46b07ee131420c51c98c6209ac4f851c78e8619a28e2c49323870a4c33b51c180a211ac1fb84c5087a104a8dfc05303f546f61fa91bb84d645f28dbc04504f2179c3cf406b80d646da8dcc26b015d46de0368314a36b09ac059482f880a20bc32451b3808a46ba8d8c039235d1ed641087b4a35f126442680a78f7202b2052c0a5002e029a8d6c6c30e7146ae1fb846b098a015c20951a98e1e156a8d3c061143508062e2879483f3080400e81f8819f02a40398295019d46960d58314a34714cc35251a1806203bc8a4519f942e1a92893d12708fa11fc841519d83063d228cdc7f30fb9204617b882910211f6645587d8a3333efc0c38f48a32f00bc08e51959f3606147a151938f621ee645587b8a3230fec234513d87ee015c20a48878072221a84dc0ab227921ae168909a906321ac4478830a31f01ec01a518d8dfa1d728c5c039044e02bc8b8d0f105611fb68b887eca31343c4157518780d2013404e5185a2c215fa1abc2d107860d5a8c1c18f03063d2a8c0c6990c7a185433e517f85a20d5a8abc2d702393ade00b8eb6910f089c864416582ca11d44438f98a283058c0078254a27f039c08f4f63825a0f1c0dc4eb7804a07da443c16508ea221c2218fc31dc63efa443c1651d6e120423a913f1d2611d405484431f863f1c139870d0c96221c43a87bf016205ec0c181891e92450477a4eb782ca11d47e18165090211d489f8e9302ca09cc2218f630c9645fc23a84731d6e06940d88f490306455a8bfc47f08ea3f1289fc47508fa3f027b1c165090211d474981651ec61c1c23f847d08ea3f0415284731f8a44fc0d88eb69ec711ac23a8fa704e63d8a8bec0450bc21e7a8bdc8691099220e44188ab109945e62578580a27f02a475b81b7227d05960b28f96810b11ac8bc4083810a0004041517987ee15e426884c1229145de08187cd91361f328bac0e302c51f5e3eb9171915220aa431c8a310c545be105829a86ab0b441aa5151867a0c528a6c74f229945268828468a27f14c42e1874f0af216a436e84a109f2131c3c883e705f2441423483fd0d4a2e7438251058c7a18ec352416582ca441289bc0a92291441622191051f693d8e022844322de02ba770c017004a07ea0b2c1651ec5260e1fb8051087a10520b2cfb31f7211ec77089830e1a3a44138913f1f7a44dc8a785c302ca1eda770cee108f63eca770cf631f6645447708fb8a2a345447484ee188d609c42218ee122e23aea8b9c2e506293d8e7d984771f6d3b86235827113061c3489f81a503623b8413884431ec545c68b780b0a24f41d4836848320d141d623c847720e93d8e89390e51ec5449e221844121ca449a8b7c7bf10ea221c872516d8bb60b5c0ff516b84be192a8b4c03108d1459e09f8118a2cb1d5c2d751638e9e19e28b0c6f906a9457e234915d87fa1a928adc33507cd45662dc855aa2af11044408887115221d43eb87bf02be000c059515585ca04728a9c4af0ab9260e4c18fb2a28306c48a05151815245440d881831e8d45460bd818f030606247da8f4722823bca40ec88f10391f0641087c09307260c23d8e90a29f060c058513b898a15ea4c1cf9708ee260c7db4e798ff60aba4d2c7ed11521fe24c1ce79034a110489d913703062692434c8ab10d1059645487d70a6206942209137068a05940b080e302f6260c7794e799cf23e5a742c227010139e67428e79227d45362e285aea29714c42d7514981a2034c8a3c06901bd3ade298874f1d6d44fe23b847908e6110c7de8fb71f7644143a78fb50a623ade2e185ae9d0b096c12f903e9cf3110c7dc864b110e21d43df847b227e3adc89a80b11dc6060c020817b1d923a1473c91458156450289fc4431f72192c44188ab0ff611cc89f514181ce442a89fc0a9228201a489f80d2a28700e489a514181520a9406f80d1227f09f415783d31f2d44f6073853d02e544ee2218fb91f2e09cc3255139807202ba89ac443140d44ce36e86d90b6544a6228844d20271b7436c85a89ed317842f29012940b0c143508612931b08dc05146258c4a1012218c98d08d610c423d8e95140a26347b48075089e11348944a05931a11ac21884771f9126367b48a0508ee11e423d84411f56263403a8e8e935305f44d4498d8b6a26342384a17898e1b94290498d88a2113c2268e8f1f5e35246a384e710fe16ac2d48435087606940da81b703621d4c304860f1c2a0c547a28039131a1a9426386e50a420544778899382fa264a4c6c451089e12ec25680e101d23bc40be898c88633da4218847708f616f450b8e9d00ea113c2268fd5225310dc43f4f698862) (ReplayFast.packedGroup 6 0x446a988c195236d4c3e027809f014608d406d530d828e0c52985c07906294c260739307809a13240a78118a60b0f0c1aa530389c612b2858c0b9216202b2980c635219702ac86552ff90b2160297ec3c310b14bee2f99268a5f3089486452f780b601fa97ac0450bc24bce96d80ac8f471fcc3d152f18c6a4752977c97324154bb63e787bca5d709bc05752d9a5b242d2974c485034e02f2973c1e900694b9608b86cd02314b8e137822313a94b863028c1c883b11fc302841ca5bf011496ec26f0bca02bc96dc97308094b663e287b9015d4b5e31c92d58c6e1a92969c46f0cb14b460228281255e42d2967c11702321b3488f52cd8d960bd2965c0e302fa26c2964c42104fa180c33b521f84c618cc0e3921ea58f097431991390f822122962d1a30d4a18e423452c387ee11b423452c18c6620fa94ed29d110d494623f9250a57f1f4433b52bd89ca12b278ac0551e2944f6236913ca52b121494a52bb89ca4ae607484aca56f00bc0fd513d8be644f28dfd1bf05e125a62408605050e048621089692169046e090801b02354ad61378221256744e4958d19314354abe3e292ad8f724aae12e80aea553002c85251d98072089492a91d914354a8623785f10bd64a82206c46d0bd217bc20691a30b02194423452a78a7e1a9294ec7b10f724a72952c46f0caa4646397871d2346464435252a380a607ec0178118a543468c2bf857b0e3a23c294fc3c110b14a6e94d8886a53b097489c5297a52e02b294dd19322714a660c584b112f9494e9299138a52f1eec3d9807ea52b069c05c529380ae17cc8e5487190e2165a948c415082611a42f485ef094614ec352524d80a24932947c7290ca943be3df87b70fe642bc877528d801602ea945c46d087217cc8eb52898086071c0599287a16e431a942c4b1080541d683a92838f8a1ee405852818f3249f293fd0ed24fb1edc059527b80ae17cc20c5279a4c2104293bc7970f2a1bcc3b05275878a1bfc3b052738b9a184a938c77b0e75478e24391e2a3f711fc8fd526f889a116c32c526d899a1062935c7e50f7602ca934c6350cb1499e3ed844aa4cb176c32c52638c7218dc930c4bd09961a9292fc52d02c54976278813ca4b71f0405652518bca494292cc8371055495e275813ca4ab17942025253808a469c0ea8404a4a31014302882b106e1082919c051099a48ca053c0a71071493e362873aa49b10e4037809ea4971fcc12852498e9e16a2923c0e30302057a1abc70306ad491618a9243826604dc01a5241a15e02e291fc7070c9902fe05f90a904a148f636484d6a4771c2c32752398046027a91bc1c704a1432e24790caa46b176c20a5233887a104a918c06f006948be27d842ea457097c915522d89ce10b2915c28124561f1405d522b8fde18c4140883f00260942914c631107d489e4068880a447488c1285225901a220487252238fea2122910c1850161487e1438250a43b1edc058521b8a56212290cc48d00ea09f40695217839200d290ac52d02c1484e26186a4a423062c02080b2a41f11242ad520d8bda17d435246018c020f5a905c4b1080d482635e85cd0bf1481e3a78792a40b2244333520380a201bc21c80a0a40310a401a51ff895e15628fec52d22e947ee3028420a3ef013c8fb51f98e8219928fbc235013947d61a08254a3e7039c0b951f1807202b28f7c46b00aa134c20c51ed8c6220328f5c52f116147a602d80b8a3cf09d489c51e5891610ba8f1c05b050e02ea8f0c05b0175477e1418bbea3bb123403a80d2a36f039c08c51858dfe0f141aa5181850a42d28bec1a71362002405c5165805e045a8b0c62d050a19a2893c23104720c52892c48d00ea0332877c0bb0016094283ac2812169340e14080ba93130b448c2462587e61892461c06921dd22ee34891808f3f01143cf48b180822622457c475236122ae23a849891530fcc8be48a384ea450a400c32b1001226e1f991b69133124c681488b891e459243fc17d224921e6244887e8c0f1b4c303440387e6100a203c3f3080d10061f98400880b0fcc20244db8daa136a26ec6d509b9043636a810c8dc31b3c37044df8daa137a3a3c6d10e8d1d2636887488e8b1b443a2441d87ea1072211c3f5084510861fa842090eb186c64942db858e0b6a16fc2c705bd107e1fa841e90b30b448b04829a24e11d483a481b9052206a17bc8a305ed208645188588feb20843fa47e990421fa23e5c8210f951ae645586b8907f22ac41f479b91561e6a3f1c8ab0fc5219643c886490b721e442d47df90f21f7a437c8b1115d205645888148fc322ec3f0484790ea230a40fc875103d1e7644d879c9077226c41d480d915220323ccc8a90f312116454888a908722a443746b991321ae2225c84508952106421844a907f2104225480f908e112a406c83f08950bde40782f68f43203417b40158f4200523cdc79b00291e8e3d180148f3b1e7400a47998f320052417c3f30bc200fc41750b5890242d28ebc051082927861fb89e0874f1d8c1d348f38db623ca887c6d9221d16c61fb85b0a21702ac88550f98db643e2122c6db048905d6055817482e302ac0b84177815605da0bcc0ab02f110d61fc8434885b0fe421640cb8152032a84cc0a92131034e05480d28eb31b643ac435b85a20d6a1acc2d106b11d8636c87608eb71b643ad41738156)))) (q (q (ReplayFast.packedGroup 6 0xfcc3cf4d7d8bc2178c6be52e9a5d226c685589b0a73f014c08d8119059e4e7aa20c06b014550fe20985fea87b2e946458621192550ee27984270a4d50e631684791019255e02d89568b37069426c859aa86f06942d55435830a14b40af54338316504ca18d0df0ab150be275909ca85b14ac23b883ea85713e4217458380ce10822bec57d08a2160aa14c3c70535509e0368298a84b027c050820b2185508e033841ea843014421c88c2a48f14b4923483190621572a0fc34510921fd4129541d90621562a0dc1af03564d52a0cc14d05c70b8c08b54178f7e1f240578001017150563188254a82701040c580aca823018420f540f933a100aa06c185281701140565409813e02840969126a80f124c87d54058876028c283842e8cbf0d1c0fb46578cae114c32f5403842e184aa00c20b04794ffe29e8174a7fb00d4665821106294fee37a86f708d14c5e02a8437262d4fe600b802503fd4fde1418252a7eb0fdc2358468a777010c2f193baa7e71bc44db517f877245fa9f8c6b30aaa1c4a648c39107d5323603a848d21f532263768744974f01bc2178501013d2e8e1cb89d6974332245d38ba30c362e82644cc8d0c42187c6444c8d9922187464650e788ee12544af859487570eac413c77306461b8441383d6905f439c41787f708864fbe4278498a7db18d432d53eb8de61d728acc52b22b14fa629893e7891e11a29f2d1a30e3a15e29f1c04304f202ba9f0c4430c914f7e23c8498a7170fd49c553dd90aa42d284fc74f213d4f6e03093d9a3f6335445553d787961d829eac5bd09294f4e2e38e4aa7a30a1c3e290b4a79f12b496b49e588b627942d483cb0eb54dc69b891f2a79b118c32c53cb88c615ea9e4c4bb098e4b5a909c4d524254f1e95f8496a78b14dc0bb5249891e4922920d2410f5d47d63f787b90c6209ac41f80af0a5200148fa817682b71fbc3dc863104d620fc05880af02b6001412a52d58cbe196437a92d4a503098c0e39280a7871e743dd53c1909a125a9dfc6390c6e134426086a490ab1f2c42a53b384ca18c42f1864927421fa63f48888a71747ec316938aa75b4be445592bf8f6a215283bc74f0b5940fe9d6842081eb10fc7cc80f500ae384c7cb8f1327713c061318f009e27098c7b840f5887e03d483b8f1293ab098c4ea4f139f32384c26684190bb63c4c81f85f31fd646be0e39041844a40f613190a49e27133420c93b904c64eca725c7290af1335e42c817881eb03d47cb8f992772384a66ac83b109d32ae31a82930926033c95f865881eb41dc21f8f9901ea40fc789804104c63fac2f992692396410481e8479031646ba07ad07704c610fc07a8cd71c963354713824b8be61064931865881eb3e6423a83f50072018445788ab109a212c42788370f6610848d3807f0c3a187c655883f04961e6c07a8eee9957098c21f93b323961064284850f195615247cd53bd892216aa9d9cf9f0be63dc283bc43f1f3241dc26684190bb609ac9d98e450c6200e49ddc649214e02ba9dcc039276f22ac9dac8d5015d4ece455884d139642fa9d8c52d107d41de7cc826b20ee126442687b9227237c49d7c041015d4eb630e90c88ff342bc3fc498d829a26329d5c00b27094e1e1fc9386a753008c05153a78a7a07029d2c6350cf14e8e4468666a13706c484d53a1838e07829cfc0e506294816902880ea66709f4999539d8e0e19729cdc14f230d4df6025937ca1a343440f050e584be43929ccc21d05794e5e23f92c0a44b097c9125395a39a4e4e0da80cca7231734352538f8a7614e49b3538d80ce120405c538b907621029c4c4eb085d459e01f840300fe12bc8b35361899a4d829c3c48b22914e16318825f04a14e0e3188250a70305dc97e81729187123403790ff118610ba9bfc06f07f210ec43c50cd890e43329a0c403095e4d029bed25521a243129bdc7ed08094de6273861308694dde4218866a6eb15fc2bd86c50dea1a929b9c53109ce170421a866d0b510f1637f83c50eb54dc61e18176a50b0124942536f90de1c429b6c6330ccd02fe14380bea6d7150429f9366a6d318ec93053678bd217bc35253658f5e20dc8fd48718fb221c29b1c4c526c310dc209535f842617540e7535d887227ca9aac06901aa47348939354a6b7013426991ef0232047c365814d223d4d662e08578a6af176c8525355829a461a9a9c62d0c914cf602883f708da475c20985e924c64cf4930535182a6052c18a515f8a6211bc2e0857b0afe131c25d871d25ae457a9a7c6c30bf14d36241880ca1cb18c487251cd819a473487d534b865e0bc29a4d2db01654d1e1e5867ca68b0a5414b8314a687053c8fbc06901aa47da9a0c5c10af54cfe0da81b7062947361e391cca173013c03480d521714cf62a08468a67714a42345339832a039c0bb533788d205dc3808354a66b09ac3e080aea667069406953318f761ecc97c532f8f761fdc873532d83da00d2995c26b0c914ca61128082a64f171c2bc515582a24552992c63304a14c8e24980cca64301c40398314a5f711b497d531f80ae11442a0853f241a10628d2c1af2349137607384dd23e54bfe96b846889bb05dc0d792fe875f127c26e84b7075e218298ec46d24654c6e8c285b2a633015498bc46d099a104a98ac02503f94c4e0a8814906294bc61fc92f0a36f053c8db511b809a) (q (ReplayFast.packedGroup 6 0x21e2620c72b0cad30f62988c3b88de4f4a25cc46f1c9512d625c86810969050618d8140821b04a40864bdf863a1b821bac03906e92e5603b930a883f0104056835791aa22aa136c41f290e1cbc39994bb0e4a1ccc20f86c30e5e1b1c1ab8b1d07da09b41f68bde84db2e547cf80f304da30ec5e794b698770bfc187814b048652da5cac0f3202a2e5404a8339179e2f661878242972b07e47f382d9172a310a5e7c095067205525bed17d0f6d2b663a18664883f0d5c56c872f0d8a1b0c39986bb16fa2f3c5ec8fad08d62bf4a44846b007601f421b80f5031202b43df87bb083e1f9c3d98fff044a0b64a48441f8f761ecc3db883708ea018420f807f09b204fc2904bd9979e3eb401d846b15fa52248219007086e09dc0c4906b266202ca5e7ce1f29323eb25bec3570e5e1ccc5be8fc31c3e3e7c06a8bcf08ee11ec23a8ed926fe3b2a5e7c04928e252325becb7d0e5e3f0a5cac1d517292df65be835700922b64363872f0d8a1b0c35d948d0f761ee43d987cd109a2f3c09f852117a7126423b84751fa2139c7dc4bcf831201fc0418009043a52e40804bc980b611ec03f8bc58f664fba5bec72f0e663e7a5bdc531091216a25bcc267015d2d0602d847b0f6e1eec85787b3017602e4040947d024a0ed41028577864a42ea1d7c18322f90dd602d847b278e01fa1abc6c30e5e0d5c1ba43a7829e149a1bac3af1df50d5e397948715b20d5c2bb83750ad205eca0587bb0f662d041d3813f1df63f0c0a785bb01ae387c7e8947d092201640308fb907f2139c2348107086a4dcc2fd4b5580be0c5a5a0c35702f61b1c39786c50d863bec97985e516363df21bac7330d861cbc1ba8356966300bc00e811c9637014c8cb81fe86eb0dd40ca8efa86eb0dd458d4b2f88ee125a58ec09701bd2c6e0cd83afa3de3eb21bac17b28161ee4426849d1f850d5e56c94870d8e1cbc36286c30e4a1ccc2a2913f075e15ec29885371df647bc7d68f9f0d8e1b143448b1b163a0d5c1ba8c4122fe2f141b68c3a86eb0de45e243578d121a9c1ba836906fa2cbc6378c5506ae24ec6358b7b18ea1414a598c70965f45fc5e94b1d8d8e1aec3448b1d165e2cc4622837917912cc68bf8bc906da30f2597c37506d20df4597917f17b12cbe62b835712762df463e858d1fa12c7636386890eee1dac58e836906fa2cbc5f3893b179d2cbea58917f077e31a258ecb1d29620efc6294b1d98924fac49d83cb18722de40ac8f4e96371b1c58d8b1d0d762cbc3bb837316092cbe35d86c316b61a245978b3122fe2c141b38b28965f188459783ed05722bd225bc49f096d2c6e36386c50d861aec3538b5516a22d0458d831d166a14145a4849f096e21743d485e505bd2d361de94b0875f1cbc2358fad0e661b1439786c7290e2b6435d913f1df6114409f86890d4e15140a78f9f292e0fcc70f8fc328164bcc4be87bb0f66020ca3e805d00c23ee4a5f85bb1fa20ebc2738621169952fe3108b54a92f035c0c18f4f23e6039ca4b54bd90a2125aa4bc177035e0d52a2dc3bd037a0bfc1f5513f82363bea56cc6c70e5e1b1436187330ae615c489f811b15b2525c77d945b1f5952ee7cf83d31f1d516e2da804928b552e616c94b783f23df256cc6c50d8e44fc39786c30e661aec56c54af91b202b28eac3f923a92b662b9811b0ae22b6420c80371df616d4a2dcf9f1f8606240568adb8f72213424e4ad9823616d4a578efb1c3e3eb456c85c11f863f4423b8497109a20b4a2d80fd16392b662da8ad915b617047e18fd108ee125c42787b30c42020aa57c11b295b3bec0c48f9ea27f15c42b986c70e5e1b143618733227e52bca5654b580ea123421754b38b2604a41d754b1866a0faaa56cfad295a3f0aa57c517082152b670f8517027e52b442787b328fa016402d80611d323ee42468501085d44fe04b808d1f3e3f0ca56884d0f7252bc0c181891e9e44fc77d54afa3ae502c7d654ad8b6a126c23b85c11fa152ae51c8621144d45a68b48176a95310dc2085315802e4c52a53c9c105bd52962358418a947069484c530582ee4c140b954a18f761fdca4fc04b24a95276029811d293700bc0fe549988d6525e0288418a92b1204a11549388f6125aa48ca1b04ee002c0ee548f834e47a2a46c1890159522e13b80b2a91311ac20854878e5e1c947ec54858e6a1ccc2fb54838332046aa40c6ad0dc151a61e5875e9787483457ec05708312bee1bc837d06da30e257ccafb06c62be41af8afc86c72bec1b1836917852f6e02d924101012f06071804128d2058a57dcafb17820dd45e74bcba9022f945e5835f17b55206a408bcf06d62f0aa40c36506ee2f02a32c227044a35ea097c11328c904ae097812b006951fe202899d092d51f601f807ea8f70114057547988f602ea3e1c47b00b61f0c05d54778e5a15f2a3ac17b0af951ce4258498a2fb42b4857848522f951c63dc884d093151be2f08404a5e70114979546d826a00d2a35c609086951a63ed87bd0165519e23184590db61b6433e54658d9a0bcaa31c1330069518643788bca8bf11ec24c545d933a1262a2dc0490805516658d8b2506d62d5aa2bc227044638c2a2ac46328a7114432a4b5f8c3e2d7aa28c61f18c5513e40988aca89b01144d38402a897118c22c94498db61b64339544780b60202a22c07721fd510e02981168f3f) (ReplayFast.packedGroup 6 0x33740c2818b02f601141f982cd0596354cac5913f095e1544a49884d0f36019cac49587236f01348db558b859a0b2c415879900ce562a66ec185031605ec02283f3059a0b2cac687990f6e1ebc415884b015e44fc2028551292634246948cdd01ce459c040805303aa3602ac2c3f32b0a4f0cac6c05b19995616ac2958b8876352aac4c43b1a0d561e21d8d26a4bf0b34164925eab0b0fcc03393c3859a0b2c02293c32815215e42b8672aa43013ca90558381ce535401a50958b9a4252ac0c43b223555f602282cd058e504c258957ca967014ca5952ef808a4bbca09557f85960b1c02181e4aafb062c8bbd1770f75223e89f888f28151f3e1f9897c802b0b3416583f32afa1f3c00a557d859a0b1c2588102a28b06548a2557b8872475aa3ec06128f955e623a8e4aaaef11bc39a9575037a4d662989358aaeb14dc0cb8580aae714aca19486d90da1f04a0955718bca4bcaab7c973242155b69a880a2aad718143125569808a4aaa9d5c84b215e21343f782812756340aab3c459019955968c98082aac7042401a55618ac611a28b9d21722e541060e385e52081557e12e8a128d0b1a144568712aabb09d4454515d87f64572997c03f04d64cbc057555b8c3a392a56ec0ff15b955662208496a76700f49d95557807a0884a635149801607822b0c3f7098215848a4555580ea31129ccc27d2731554e13593b8aaa300e4443919318f9553e1fa852b08fa2032aa6c6770cea0f2c31e85a30eb94ece11293b2a4db0154936554b8a561572a5ec55908ee4374a5e527b88da49eaaa4c0510872104aaa3c225007a53229b1c46b26c543468688404aa8b05d40bc80e70345550e24280b8a1670a048598d02aa8301a406a94068cf7122424786108ceb19ec22d8674a32f16dca1c8867232d54fe0738170a42f0fe403c9216aa7b17f423685f8aa7713a42d5440f881e17dc23784d6aa733d0c0d38f9caa6f1bbc3895535815646568c19194821b162c08655338d9a044c9a548018d9a044c400553183b60b6aa97c8a10dc154b688888acaa27071ca89552b865654a6363911eaa4f043c0cd4f63815602a47b1552584d63df2a91c77717bf1abc5ef5521846a07eaa7fc0ab29fd547e37789b6aa3b0f243af551b878219e291ad2352741255e4ab91f0904b0eb44c5882507ad546687690ad04a6093c224800f02c5545e437889eaa2b2244429849aaa2702bc851d0a303c9544638e945c904f1aa4413550f8e361e424bcc39312f1057e296815f130e02c24e4c0ab015206ec232845d13921e243be85a8aa1b16d42d4550b8bb612bc20355098e5a15faa83c6f10e8d541619686cb03e20bca032c5db25e5018e031806505ed540e1de83ea86630cc417850db86621b0488f497b8902436a4bcc97b12f120760598385103a1ef24fcc46708aa196a4ecc75d0ce5247e48f89f90aaa2762a80c72b0cb553fe1e08b9ca9fb1cd432d5075801a02ea4efc25d20e924c60c591c8923f247c2a8855313bd247e48f854f126124f62c4858d1279238647088df006943c615790f101654db6448936c92a301344a854b78d7a1ba28cdc52d068a52dc8cd93f6a9f70a049eed3dd11550c7e156831f055d40e61389038a9f309c40c780b0a9ef071c86352eb80864baa956d2ad1099531623d805b044e5312a7ac7330d492d5602e8b54a9e701d401a54f189d653be3078314a91f1214a4754ed85021fe668187f9055953ae352910507fa4fa2a39d0af28e54fde31993f6a98f0184a6388aaa9d3037c64642ed865e0bb2a73c43b21fd2636027898ca9cb110c24c53ef80ea214c9f7889108921992916c48924592dee2738b7aa9c7019c8fd54e18a5a52da8bdd17b0ab5537e2c085090afd15de8f0820500b602e401c807f024a0ed42bb54dd88c200d2a6dc29319194906920807ea80f0a4ca0354d984ce40e2a6bc33d120d535601285fb21fd4be601e92f89127199c3fac7f51125534e03790fea9a3173430854cf8f7e1fcc90f54cd84c6487c85b9210a997126442687b9297d532623d805b0932531e95f8080a98b126495f8a1aa98722ac95f91a6a983010ca5fc263015d52ee34c875aa6cb42bc8f150c980c24d9486447dda1e602c2223c52d116111163dc9412802311140088447296e0d143ee94b98fe60952a5bc345030e058aa59c2e703ed52660c9909aa92f08bc0e481f6a92303940a3811c82bf06140af5487a1be02c256cc63315b151762f885eb0d4950de2ed81f8a8472364a0953ef891a214c4258891108616642ca81a509b2034c21a827d0c0619aa597c5b7165d10c624c843109394f3622893cca7ab014420b53d38e1e18b450f53c788f24a144ce93d4a663124c03a860921fd40fe01f884d1096213c41688370f6640fc202530b88f2126a8b4c0ab0a820d3c8b450438902410a964c8bf0e8d496ea2e946ea1b7019c8578837259202ea407c1fb03f2072c17486a4889718c413483450896203c3ed87f302c6003ca0a45e78096436c41987f313d2179c0e382650c62434ca0a864d05ae0d0438383a0a32f14ac8d4517f807e100a89fc0450805410e41b90af00ce508c05c84d9286d392e030842098fb09d40574c758bd217bc8d18578911f05ec4474c718f6a020a637c2752269315e2ad925b10d9315629e84ed189303bc2564c4587f210dc43c4c4387f2))) (q (ReplayFast.packedGroup 6 0x1e6423787350cae4fb42ed91be8f330d746ac8799130e014c68d80e70326337484d917f1a2e357a6dac4bb0b0136c60ce83989b5b1b7409c83149a63095c66690411a6136661cd81690745365639593ea9b0b179443c4d29857a0afc199824099f318142dd951515b133de24191c699e752c41614cbd8c0a1d0c65e4ce980d202a4893809328c51fc636185fc8f33344c6ac42c5828e461a12bc01519c2550406a82c508de011412b847308b6123424886590cb6176c38e87290eb21e643f88dbf1b6a2de63a18ad08fe301146628b788f3333a46d64257858a1e6406a80690592033487d83c704fa095c42c8a9084af11bc16482cb0cb6195c31584630bb61fc412b4cc5808a3312674cdbb198b348c4554a818b6a12723ccc2c50e6a11bc00a80450cb64fb432b84630bb61fc43cc8059150235b443c8cf295031cd4237865b0c56116c16482cb01aa43ec13e8256858b33dc540801519d233dcabe89871502331402283ff2a820b1422b845b0cb2196c2ed86c319f234a4a4980690152013407380350ba24d0c2fe4cf99b32063c9794cf79502005467b4a81998a35645408cf89b03101468bc99d165d33e600a8ce095030b2c06a95411a2e116c32c865b0bb62a0410e823519f2361481e8d809b0b011443c4cf985960b1c67c8d84998b00542268cc519ee0b14674ccf319d201140c780ad0f7221343df881f0fe60b2416382671a4a51341c284430a9e125a6c9c7070cad0b16abe898705920b2c022806901aa0b1487d863304fa095c3f987bf015e099c69f4cf7808a365467b95411b263722697c2e703f1345eabe898705920b2c03480d5058a43ec13e863304ae1fcc429940c998b005422682c90596011466286571a2e261cabe8ce100d2035416290fb150209f411a863304ae1fcc3df80af04c634c2540c2c9058e0b0c1c583931501345e16482c719ee0354543838d1521331600a844d05920b2c02285db198a4bbc4c38ce100d2035416290fb0c6609f49bd8256998b36c467b88792a823722162c0d500d20334aa082c5198a345ca0d8d2ea1a3012c86848258ece2092940c27b27a5466e021928095f7096c8cd415f830a057a56cc48315b10d8e57d8362a80b01bca024bc182fa2f021d5c6a907552e9e21d8ba6a77709e49dd525180964942944c25d25114de62449378a6e712249b9491f82f6247a008c01300210126024948ca29f09ec8a75419809a5062648c32b1921500619d9400a4bb01dc92e529987e64a62905c049241552460269490a92f013ca4b45838902160aa83c3b32a0d51ae245946aa7e70ecc9f953038a724c0a9b0c05526c147f60c091fcaa5712440db83c901a553f61c9952a825f0cbc0974ba38d8e2e8a8bcc45b0cb536c62378db0816f2674a2f4015816e00523f8c0450fe21fcc3fb87bf080e45e4a0540b7a9fa18d46b684630c5602dc39a846f008a0b24165828704ae1fc43f987f70f7e502c0bd8581095e100a8bcc17b22f153f63ce80b6a78711bc32d51bf90f235b23ccc04507e60b341658799278620ac0bd9179080d42de23d89629b57176c43c4b799b56258e69184988f3b11bca7e4359a37e07e205bc01508de1e7416282c916f202dc6a590b71ada18d424593ed24d25124397871d0bd6468c97880ab06b2099c4b150b7808a364e16482cb04ce18cc0578d7fa16e0952694c8791a51348e4ce8404816f00545bc846f0f3a02dc02282c90596364c6bf8d23015614dc13392f1015e35b4a5cc7bf0c6652e25bcc79d008a0fcc16682cb00ce2de200ac0151ab1364e2f28d9296f31e643db8b78a82f0694a0b4d93808a09dcabf80ae9a4b0b24165826704a91e7600a8d95016e349429b80ab08de011416482cb0f3a364c9788d6d0c660a1c12b87f310a65612ac7c195261156166b693df1f311e7623783f3059a0b2c033879d0fe256142ed958eab0b0b24165865924d218acac28d6cab1f0fcc16682cb00ce1e644158404816f56441f982cd05920b2c9e1940b0f7e1edc3f990ad02ba058c05b958eab23060c69f558f8892095aac6c5db0cb9562e3838580a2ef011416682c722ee502a3edc7db0f7a502aac4c25d2899561e39a9574aaff1efc3f3957ea927342443cc405133a4f7a00ac0150fee213c43c8d6d281b4f7c6a950d38a56165a689d57d19f50056a4990d3002a4dfc689957d1a11344e43c8d6d090e55f468986330b6e0fcc9e0d42d2781341e4af8598802b0054a06957d1a0d00560228d091b56062c0338014ab0b0a1c12b50d39aa6524c0a78987292601340228403080a517c25785e5109a1ee4a05817b031e046408d80e72b0934ae131922285c705441714d278d9617da67cc26321a53376257811f05ce34fa62dc05322cd21e60228cdd2afa261c6a99493281a316c6938cf907f201bc43c814f1a562cbc42687b9105a502c201840502f6063c25785e50236561669282e71a45316eabe8cfb1aa65034a498cdd2b0a316ca0587b9109a2cbc6a58c431abd316e073804d058a0b240bd818f1a7e352ca0c814f22360fe4245842f10f2046487f84eb1abe13d484e85b70696316aac2c06f1a95503623d804507e60b3416580670f324f0c415884b281a100aa49cd5308f601141f982cd059656343cc93c31056212c666917f281b154424b525f829e4c3a4c3c185281a261c92f4cddab0a) (q (ReplayFast.packedGroup 6 0x424a5e9d65104ba10ec034848d085e011405787b9109a2f4ab28d6512cab46ec7c75653808a496aafdc0452bf55946aae9646ac9f33142ed81faac9b0974534564b808a5926a3892aaac8f590c7dc564582fa3beab21c045255b4ab4455564180ea123487f963f991a085ca14563d8906471ab1dc4cf05d60472b1cc62d0ccd58de26c81a521a558d6172811a9cdf11e47375633965e58c689b884aac5f09cc387864eac5b16f424e43e987760fa2b15d529023558a61dd829aac4f08949d0562581ca00d2b11c3d31f8d58860179442ac3f18b423f880cac3b18b423f883ea44b0fcc3189224ac370efc3af5613897e584ab0cc4c9290545ce0299172a9d709f433a43438e321c94a75428986860a22b0bc57909f21e328bac60f086905fe0bf9174ac2b039c0de503f88ea40fab09c0e9260540fe81f8498ac0b58143d8537387f24dcab08c63122d5583e2719248ac1b213c9ef560b8b6e3872b04c0752c0f139c21a5605905a527ab01c7530e094dce9b993e8ac03047caffc02f03fd57f602c90faabf711d492d55db85ca52720a6c14d2bb557e62969438abef09f4aeb55f5a50a3baa8cbc52b232d57ce3f79382abe303ac01a55ef859e0b4c0fe55ed8a2e14442bc55eb8c62553a100c74f04013da63028f68abd3188456655e7959a579630f8acaabc722ac4cec99d293d56a630295a8abc308dc1178314abbf064c0bb55dd825a0c52aedc2e5288557663028c8eab4f04ccad355d78c62099491b55d5912256a24e0c9c117bd061e29681870895439644190e4aba70f0414d55a98c6656a23c8c5a70f2120560278237102957460d29218ab9f00bc0fb548385ce520aa77c42f21fe263427894eeab9b06dcae5c29723b945ce0548195228a039c08f81ab035e45caae4d5c923ba0ef41e58790ab930f241dd8790aafb1234abe55c793d242fa40ec491036220740bc50bf84be42faae2c27d1919570e31893a10fd21932ae0c00f020556fe14b81b7213156f6026814f01ce064c08c55bb832e171ca3b55b981d605e2adbc5370b01205617281f68f4320543d055b58e8631eaad9c0e70326510aad8c53702e956be27a8580ab5b0b846cc4dbb8a7a36ea9bad37508d150a68929429191956ae0cb8174ab530a0c33355a7878605b40de55a5981e13d45fd4733ab4615ec39991a2ab4715fc2be84c723454ce629b9338ab43062477a559f815201a40278ccaa9bf116422694de928b0a3c06883bd057d21fe43f894503163d2a996c1f526594ade00d92b6ab3b0b3c16981feab3708cc17281f8ab3317947bb5597831e3efaacac1a31b76067aac9c045030a397c86fd0df01654e4e03893929cbf14b40c2855a9cbb397c2dd8e5cab231144231865aab0b01cc8e6557f851e0342abec6db0dba01d421a4eefaafa063c0c58eeeaafb3e6c0c48ef6aadf3e840c78fcca83b12c4a0e92849bd3060c0c48de8aab702cc4b98402a97301140c18345297202caaacc26304ce3fc2a8ac52d0a5638223ebd2850fae491aa72c47908ee4232738c5b70b7a39c2a49c47508ee3972a46c7350cad518eab79284a83701149dad3b50931388e71185bd1c35503623c84751f754f4e2d185a70a414e5603881b509d203940a4813c9fb73f6c2dd8fd2a6f716dc2de8fd4a6ab17948c3c1c721a10b1646180d5191a0a3c1459125091a0fe403480a9009a0b148c38ccb029a4d546d68ce98db610d2461c0d5191a0a3c892848d2a8201a411c88c3012643fc217869702724272461c23901aa3234147828b224a12341fc954100d202a466588c31b5a10d436d85fb19d14d366b78d7126a14d0e7bc8fcd264b071c99252c588de4b1296dc46f0caa118c2bc5179889a45e281fc47500c240fa935c491052618d48b151c78a5e20328bbc2e7163607e409f821d010544de2958633269943163dd87b30f6e20dc23e955b234d362603091fa9ae708cc6df4d5fa3ee054c69f4d5988f211d48394d5381aa053c8c382391a7f124403480d5272934deaac855a9a270b3c16883a099f70b54168817699c304cc096944293133de44c3c1851e7d093e2dd8496802b00541278ce0903b008c0664383808a09bc93590c4859b039c0c9805305ce047a163c541254d095e02282c6849f093c2ed8257008a34dc163d2db2ad1093e1278d131aa6095c16682c9008a34dc1638d3f04e202bc3db87b9215a213468d959102c6110424c42c784ae34dc16482c7008a14dc40e8d3f04e202bc3df881f19f606248bb8383095e0f4c61d8d72903b14dc12b8d3708de01140738195228a05dc84d81af1a7e09c405787b9109a357c23b849b0b6a2622165c7b9237d093e6a982571a2635644c3881d1a36344c9a187bf0fe6095c69b87071a620b241658d89238e06c489b827d049d4d0e02280af015a0e0469f4d7f933a1272689c2571a2611bc39a865d0c5634dc16482cb008a09746bf92aa9a27354c6ac89871a26346c12b8d370326426c8e3c0451abe4ab459751bf909a2cba40ec2c9058e01146ac8d371a7e09c40c7881c9b1309741338d8884af005412b8ce0a07b007c01981f69b9312440694dbf85c207e26ddc0e702f134c6226845b0cb93496365911e99bb1a2434c85fc999b0ccc84e4799826612b212bc0451aa6095c69f8267015e1efc3dc87f3109a539469242579aa6095c6668d31008a) (ReplayFast.packedGroup 6 0x2e82551cd571aaa4d423ebcd6b1ace4d42312c0d500d243ec22d80cb191a42e4aa08951154643b410e8239046259dc0d280451e26098c7ba8d351a663dfc7758605234a3cfc31287d70bb65b2cb69567781aa3234aa090ed046208e410e8aa300d2254487d849108b2032c85c9599a44656649aa8eeaab330114a31817d1ed202ca911d3551a6a34cc8d28f3ea30f3ddcacc91869fff1cd4b3b4f698f7e1eec44887f7080a100c25785e51eea3de47bd8f7f1876181456c8f809547035464690b923760ffcaa083f121da087412290d11ffe2a8c7b48aa4a1a33df47eb8fb921a2002c92850d1a1a23df2876c0d5057943ae02283f319fa4d346aa8d330c66071c23c8263246e488ca3187f321da14a46ad87bf08de43ac059873503123502b87c69726a153d639094f49fff09ac7ff570d9e8e05f477951318d2244c2b84d6fb1f313d861358f60adef15e4b68c53703355abe1338e12acdb5bdc74a560184ce350a700c2e72c0137c66498c8f0c3e2e926f4cde91c0205f46f8560180a658020aec15d02c2003c9d3c44904a94c26b368f4e81ef03dcb84804523765a147e150b7848e4ada7f7d3a702ed3d861338fee81ef3d8407b9709216e4c22b53c84d28bd42de8dd94ad237659140bd96af1e9e5b447e191bb1ace35ac94c8fcb008a5a9c2ed90b6ad5f46ec77d56a7846a013c29b96a72a4235cc95b81c902ee0d3c1e1880f1b5a5aa625d84ac81ef5c2407b9309808a02b43dc884d2376517c7e140f7a3763f0c8dd8f612e12387c0228efb016e0fcc201805b01ed45de29888f8848f08cc116831481ef03dc07d87c325ee091c3d84f61ada246ec8bb82351ec24bcc2ed8d2f2d5d3d8613383ff02f65aa4b85966d26123d828bbd7092da245dcb57570b9f3e063c7e556afa376099c7cf5177a37601141f996af25e602b44be85db0f7612bc3d991771c3d5abe1738053237601140bd8e1f2d5e1ec44169601880a100c2ed84af2c0151de2649476ad5308d4b545709a3763a62b83c38902f15c1620285db0cad3c4e1338f12ae0711d424b5701a7fa085418a4f0184ce3c02b7fc7290b8e4b6ab66c2672d995bf65a091f09ce311bc32b95912dda15fa3cdc2671f31091e123879a876b06148be4325864a016c8f080b9040a0ed2735ce711cce16ec73556fb9f4616ec7ce51418882110c8a042a386220a8ab7cc1c729715bde0c78e8cade711bc99c914507865bcab7ac1ad06295bcea46835510b218e432a56f1851a19dab3fc4630b013b6e23c8edaa17718ccb3f43b5824a0ed485d56ef8bb649a2b76c17b00c93fbe1318feeadd7098c70756e984c62622b73c2631a695b967e581851e9d5b8e42c8656adc30e3408f56df84c64032b6ec14f2b653ffe1318ffeadb70b9ca59802f2db3053c08b56d7ada616f4b6ac2631f015b4e1318f78ada346ec6c9c2631ef935fe6bf84049a6f364c69b56cf905620d485787b527315b361318e26ad5f0114b57821d288d5b2e39a846f0cb95b261318f76a733511c9cc91e091ff23fc70d56c7846a56060379580ad8b5af415e82c307762214a5854eb8c0653aab5cc3bf0cf15686ad08f98851b0a34b5c565f85aa597ab61c19323e559fe022967ead830f8c1614d999b325afe1ad839aa73703549cd56bd859e0b4c0fb56bb892206c406656b985220c52b5ac4050806176c25796b4ad6f4a6470d56b580a60b9c0cc96008c8f1c1c32356b38036007c99b56b1a8c63de284dc17b21354bf68a2933925fa56dab23c2cf2c8d5abe0228d2f05ce52cc2ed802f080a510c41a813f0f6a4bdab56d33f239f01d4116860f239d5aae2e29248ad53014c1738d2f296600bc0e59103023d5a9e0cb92b722155a960bb81bcad470f8c15d56a187c60afab4fc12d02a95a762a18468ad3744dc0c7927cad33224442993de92e748444b9920aad2f121440656958d964d2a933c52f24ce4b2ab49c06f08655a465ca84f10869191e3168646a483016c920568f8db219d2b46c02f003a047a42ac47b28be215405e4e498a563922386c70d0312287ab45c2e517295a2689c919325ed5a1e36b86d90f295a1623d93b4ad07122c3cb87930dce1d44a78cb95085e53c487f5681972a310a92dc04508f6496a99ad46f266a20d2b3fc4872cfb0a1c877d0ef015d59ee1638178a51b02bc3df87b70fe642bc9469382a81f503c24c5281831e4a02b3cc5b712d9556e14887510ce954661a281832a3249f2447c7b9105a223a3ccc1390f3123c626388f08da701142bc857f095e05ecaad46658da21b4c33256778a6e065c2bf55b385ce56ca26ec1950a6e1372adbc1952b6d59d60be80acace711e49da4c71843a31c2ab2c2212aca4baab38c20b13b5266e18f899b055d59be0ca909aacdb060c7cf566585ae07e2a3bc19928ed2f4e5e996651f1151be022946eac2b0394b0a566b84fa284ab34c3b907162162b33c18b0e16287a8aac05322a959965e9955d1f855756aea87beacc71c6c1cd566187fa072c01a565f859e047283bc5c520ed2d6e3108b5aacbb085c30b565b80121082b2cc6c30bfd43ce8798c7cac7311e4b1c5655829e5862417c26b105d2f4eb2a955d17a5595e27384352ca319c42d4564786560c525e9cbd301be591c12e8c8d04fa011405787bf0ffe0ab41138e1ea1a317948684bd3acaa55745e9509388ee))))) (q (q (q (ReplayFast.packedGroup 6 0x10f455249a987ea09e42f1961f11024d4a449c09f10e3024c6a442c58c0a224a04fc09300d2550405482c5013e354c6d3409f80d2035478990e9013d08e629788711351027e16295411efe0b14aa08efd04c655041628f130086014403480d5087a4704050809f1f9a087411c814b242247343df844d0fce48d2789c2c51a7f55040498fae858b0b1405480691a7e354e1fb8051199534fe0498d46858b34fc6a982c5012601a406a95411e26254421e8829208a3fcc876c043299543ae0c190d09e2734fc03480d51e2643a621e8950a1a3010ca454f1381263e9c7b98db184c63fa2695c633038e34aa31fc5cf0c7e1a242fc4d3f81aa434469f8db128423dd26d8c0931ee534fe8688d3f012601a406a90e921d643ec065844d1ee6014421e91c12812028420a81af07860ef4a828db11e2543ae13e860508fe22ac9b68852a1d33ddc868c2631a7d404e42693de9a7f035469f942100a201a487490d121f6032c24881a51de63edc8f590131e8d43a67f4806901aa34fc86880cb034a43ec24880511dea3f0421e9409035e47ac7a450d181aa01a4145828f1e07014421e8f029a7f024c60a8d3f2ce63fd269fc06901aa428c23c90d1091a323469f860329cd34fe13e8d3f0fde18cc9d150d1a146024c7f48fa4912718cc4499324a147024c7d35013835e10f4a044fe988f23da69da8f5f80024f62781d351013d07664b081d912e134fe13e932499f3099c1318fe899e70b640f24c15808601047814c0d83120b6485180b2980f220c9a94b9189224e4a3f8c3fd089e118432d87f10cb12a8e02796bc932f012c6c248ef8fee101a461c84b2615225685c91f70a2208d423780d508b257b461d873519e601a406a828f01960ef416047ed982a2e4430f8c188faf196c32b86370bf91b4e0be8f5e8c4b1a3444a42ef8dba1482064c9970306063c7724093819247dc04982ef051e0a2c8dd87d68b0f066498340c981260bbc13e91bb2a82364c7be87ed019113766b38d6b062903267be93251fad0276022882d2e09024e04e80d501260bbc11a939b009e5af48fb828f05161894aa080c92d822a8c477935129be4d32064c235009e5af48fb828f051658049a8409d81260bbc147862507fe5504789809d0472230c15982631a6634d469f86d30191027604996c91e260bbc147862501aa5504b60939b09ba0274b6996d70876503424a884d105a527cafa409d80d2035424880cd27265b04aa080a908de14c447785c12aee027427b801f0b5211a431c875a89bb10ec064d6c9281a33e2049c2ef051e0a2c13e8625008a0ffc03480d52a8202a42c3821d046a08e4461809301360acc8c38c0709ba03247b490e9181a03349118dad02ae1b4c2e490130e0e217c29084af080620cc3f9934326f6564a809c65719ba52dc1ad8521073e04541cd46d38e56310466e87610f2614543c744dd9a7e4d5469a40c98da6301c1ff80690152032426e8c0d019a488c0ab819f2cee03949674c0d88ae49bc8bc86c30bfa1a4c2e896250629301e9aa8d3289bb11bc03480c909921374a4896768da73494a9486568193032406681a5244656649aa852911623baa2c3c2ef051e0a2c36991f7009e5af42c3939b21a123be39a846f00d2052c28895ed2aee559a2c3c6d3009e5af48fb82ef051e0a2c2c384910a62170480993508b0f1b4c02796bd23ee0bbc147828b04fa18941f99541087643ac28b850526a24d344148d511ac618143198c0d180e161c90246d385de09f4022806901aa55044778491019a06c487686d3273658ac43f927e8da711bc29887350b821b4a876c8ef00d2035424880cd03620bbc13e80452a824e6cab5819b21da11bc298934091df0bbc13e86252a824e6c4778f6921d35ac43f6962a9ed310ecaa087352b2211bc2a280451ed21b4c059850921d11fb63f6949e91df5504177827d27360a3c312804500d20354054956b08de032406688ef08c614dc8769265080923be21d956b08de15140228f69016605eca81857b11de0b0aa81c045095e1444201809d2d6643b2477c5090a2e171c2c0809d2a06216400d82ff2d49032613e956b0a8a011422c848d01923da4059817b2e1e21640ba88eeacef02a40de80cd08ae332c18a8d351ae23484b7c8d42ac575ac49a194632e2155ae0228eef2d6202cc3df87bb0fe61fdc9a192852e2143b641988350fe61f0405996772e223baa177d0ed046a0bbc06a806921f612442398c8d2a823c4cb508cf8a9bf357468093c71aed33e6b6482631f023dfc7ba8cf91ef50bbe06a82ef046a0af2868d71326a10bbe06a8c8d23760114aa09715043a55ac06a8c8d0c4a5c5404d823104720874868804d00d2032c0d290fb09225504911815729be0afc9379179077a0e5417781bd0266045aa6fc459008a5c5c2a284c91ed202cc0bd962b29bd5c5e0ab8045033e465496780b301c21edc7b490ad28695c569cd90d181aa01a487d849108b2032c64691bb2a8243b410e82390462566486856b1ad623baab89cd0128c63572b87c17b29be3bba477c8ef2cef05f40c48f42aad73df42f28fd72ad63ee2312d541217259dc31288c3048a098c7bf95d91ee943ae36d970e8c4b0354052939b2cee1894147828b04fa42e48dd954121d6364ab88d3251df959de06a8a68a1d70ffc87593510db61a1c34986d70bfa) (q (ReplayFast.packedGroup 6 0x232e667803912fa338c02d8d390d42351c6c28d33044a098c4654d858072361410e94c89b0b015cb5e46a1a2ce34cc02283ff0d421a3c07b8d85293e17942fe8d6f106a4bcc93487c102f6114423780af19f65ba28b3c04519c611ec16982d1059e0b5407b91671ade2a8c66780d700b65b3ca398405273202e42ed87b1034a49a40ff93cd0f7205e4237805310fe02b2551c2351545459e02282d327be21e442585db215e54848f18cce92fb34e48b38093199e4a5c6a3803f07e61a8418291bb1ace52249298d4d25464de46b78d6108f218cc4be8d3304c651344b680af095e16dc2dd87b71ab635d44068529187525f694b8d47254635bc23c91bb1ace0fcc0298cfd25325384a818d5b25e625f42dd85db095e5bfc6ba52a3a376359c0498ccf208234cc0298cfd253253846ad92f308de5bba929c093199e4a5c6a391bb1ace00fc04f8d6f0c6a47143019579107220f43dc882d0f6a47c48bf8405234e51f4929817b29c212bc2ed821d027e34cc9518cfca91302a4350830519960fe42308d4d013e35bc30a91c4a2cf34e40498ccf252e351c16a801700b201d46a6809f1ade0a4c24991bb1ace18d433b86032af220e441e87b9105a1ed48f8817b29c2459c67e52978126333c16782d50072522400b805900ea3534ab58cfd099a4a5cb2f556ba9c222baa44c3f70126333c05482d305aa00d402a805719fa34cca7091f10f761ecca4492f91a99522604983f701520b4c16a8035091a10dc62290ff1ac211dc3018437199e015467e94e123e21efc3d280571a660c1c17c81552a0616d42db8d5b098a522429385db0dbe089431354e182f6062c0be8d5b29c2347294bc11f027e05ec94b556788de4bc245fc74f0b8a1e4a431c8bf10c6137aaa0c293092618d433b5503808252ba918c2d305aa0fe4918481d8a7a2072a73c0691aa5538629b8cfaa973011413380b329721edc00790ad29c1537e133969aa99711bc96a872f0cad429e8539352a8ff13341664e499c92391aa10c00d287148fe2ed923f0af14e8e03a848d2afa08b411993a2a813176c2578416a77b039c1a795dea7474cfc8515341891a10dc03a805507f202a4ac152e1895e0b32967c05726c548d6ad7857e9353174c30948718d961a922a4c03923ed12562728db0883f469418a828f01a5027e20f841b0cc2024c04f8e1910e248d470784951c3e11b493694d12dd64b8224ac04308fe09e44d485e30a524d4c44489e90f82214c059849502f616d42a4913b1c3548d6438809f083e024c91a841b083e21c43308055269a09ac970528580864eda91ad3251c3d34fe2f9926c90e3024c04f8e191c2a01144388d851c1d21c6049841b083e10fc302866100a64d3464747e392da51342a892f2813f21c49ed83ff083e02a46aa8d570fc63e6404f8fc3268248d44cf8f76813f355c6aa809f1a7e3ddc9d192851f7d1f8e6c488390fc600e41ff841f259e3f0c236926d0bb617cc7bb822504ee4e82967c039013e4a047bb92cf1f7d4e8e295852d1f8252647a44871a7b621c29cdc03908fe4ed25f6c0392ce521c620f83f5083619840498fa7007221c4029843f269a18146c48bed1072099c41693971f323804b5a81931f7e14b47a4487190e23dda9c9d5f910954e2e4168e00a6db176ca3f534d848a53442fd81faa687039c0cf534188da0fdc0cc873513e6134c8f7840d265711642c053258be611b4936516580720b9c0298061234e01fc10e813f22ca52ca942c2e7033227cc26991ef08d6046c2f685170e6546fea1691bea4b349646c44db181de5aa220fc41f012636c470c527f8362034a6d8c41f1b6246ec7e18d8910721ee4416927f2816027439a95a0a4ff3bd49428fbe9b63107c6d8927f259f3e9c6c4883913964a4c7e1862d2396176c99551cb80ae472a93fc41f1dea107c93f80391f7e36240c588390f7246d293fc41f1b6248d61fa80a91f4e35546ab8fbf1f860fdc236927b1b1220e49cb92630a5214ac23484911f8123be47787ba8c2f14f40d893bc883f107c1ff8db10836024c21f93db012646ec20d86611c3e181491a86170c0a106c33094d1191d185e049948d2d5e2fb412286170c2217ec17e868b06b148d6b5b8deaa40b213442787b9105a1ecc8f8917f01f651f2323c0ef2605107e6d8809327b638546f592051c3e024c9118e1b140a11ac6678cd1098a2bf42ed85ed2346107c9ef817b109a16044e58646a447062c20f520580ae333c668824b88da092a8fbc26b2ce547362e3872908de4b6c9e486549fff11bc7ff4db19b623ddc04993db1c1d461e3948656a147034c15a80cc9b63267c6d890a2a1935b442be50b9a6b24c0ca7a4ff38a7a06c40b948719fe621c4851c0931c313fce049899f1c9d36ee0d88dba9e27039caef4d5f8a5a34fe030847f2715267e01e8225219121c6030925081ab02bc3dd87b325f1027e13280610c5a178c8fd899f0c91024e04f90b9087a34fc04f90b9087a21c404f90b9087a035404f90b9012610ec7d240d5813e42e421e80d4912b4b5cb6548938bb647ba06ac09f046a013cb5e83f5013e024c78980d51abe3eaa06ac0931f5a024c449809f23ee01a406a81530296473444a96331f513fa607391f49e27224c1358fe89127027c85c843d2145027eaa0809f1ae2027cabe8d511126035404f86db0c0a) (ReplayFast.packedGroup 6 0x32945da861b176d3296310861f196d2ebe652861f175d5ca6b948f7d0bca3eb2a9cd5391d195ca62f085e31ee54cde5ce835501ce150499b572786120bec11d52ff87ee4e3c97f56a988ea46ca053c039014e160ab02c635091e4b0a965c6790ce6085c30a511988da5522855d2c11099230ea1c88c2987f3354a2f4c39a59642aca474c138a7a23e2603c18b0b6e11dca814b19980e4c2a56ec46312f52b5e56b80fb15b92b5e56b80fd1631302623d91b29807131c9ac4bb9814a0284036935096ef0a5c84c49b7ac0a511a388c6ef0e22513c4db4b1f8ce243e258ac2cf065a0c524fdc3bd038127be3bd859e93c7278c1b3837f06fa2caa4f1c9e3162a0e0461f49e386de0db458f494786fe0dbc61c445b88b2116c382493f8eda2ee249ec93d13f6278c2c9893e927b24f44f7858b128d2dc6131911896df2dbc6018b710b26304a5b7cc0916de16245bb4c098b16163460456a586c20dec1b98c3ea20f5aa488396a518f55c96037843900a2493405084fb212a5a4ab91c3f70bd24b12ac9c46d2b255c86028843900de028a80ac26720295aa63a096a8a6b711ac9ad5675808259d23f8c3f70fe158ee029963aa72f0fd49cb5161890e4582a7bc25929ed5c462f59710a6e3039c9b842df8d6e0b7a6d8c5331b61125629f84949b73011460a4d558d4235522b5c6a11b7115862b58560a66f02ac99b440d87ee10329f7c48327dd203eaf7880ea5d31bec234418181c6060414092e8a29b14f40d8914cae3f4dfc7ce571d834a05cab8dc43b12a10486033874f091e19e4339827d0c060482b8cc62d0906199a80ac26b04ba4052859c001000a42cab8bc0b10a9a45aab8ac045276d48beabd93d5089a48bab89c47b133b267424c4081807a088404057118396176630485d8ae1f1ee4b5356f984fa557a6c3c0391b0d5bae21b913ca6cb4f7c9b2884a9957501c03a8caa98b74adc62d52278c5a489c9a956e190ae0a62b6bc67310ae4632b68c4f5296945ae316916aad9f0a1487a567d84d659f291cc01b247150c6258818b28624842870c18b21c24842b64d0430f6d5b061e4875aad6f006c01180a0ad6709bc13a900cad635a9488356a9a20e5aa4b52c76d2d495aa63b28c78ad4b1dcc66143e985660ccc1f456a197c230843b48c2291df011447780b2a5ef016c040832525ed577e29b81950af54ef62a093bc932701044c9535b80a2039c0ca84d326b6577caba569b89ca150ab3bc4c5239a17bc2f491a3187559ce2e690fe8bf301448eb84130d92173c2fc528d84ea0a04946565f8026431a948c3f7002e0084948562ba6fe035ab12d59527fd587e9df93f4a67b02ac99e5617ad7606c440e80732ba603421a1c5c30a6249243a784e30686585ab00cc45002e4d8aafcc1b10b5d57d629c853b08c6123c3a793ed0cb219cc3919390abe71cac9f655f1830a47c2af6c039016537260348dc8a41f084c2ea86148c9b02c43df87bd13d24374907864cabbf066407396e12671201e16e81910fbe201a590c1a509b216b42c58f9c85bf0c6c07e82de962f45e433c4af996ca2d843b58b5286c72be41b18b21162a0d8458b4b2186e60d9c59055af80a60b9c0ff45d98c6e1762a15c50f28555666af987c4ab274d9cabd558384d642eaabbd0fb078e0332ab9c04f03f60cb4af0806b2be155ae237872927d9550e0c280aca29b123c8a65509895204d407854f38b8e5422a73c05b2a8553863508d9ca91318c477151f58f7211ec13591b90162001c0bd91f482b71ee48dc800702b54e6602182792776110c9da52a380ea123487f5297850243d2929c005218d458e13e8da788f647826b3c48f22c5353616982cf00a607f26a3c25d21752e5e16c8b9699c702a416982d507f253ca66fc63508de4fa266cc09317a5333e18282f905a6494a664c7bb0f66435a548d0c7050626964d282ac904b16dcab946a1999e359c67188250d420a946678bd31ac2351a412c6a104ea0a946678ce317a60b3c16a8825109a1ee405893af227202bc0bd8cc919b200dc266811e904b1a8415280df228e333c6718bd327be127445584991a9a110c13a80a907f201d46468ccb04fa00dc0578c6f0f7e27a43ff8649063e0abc15686b119be209430e8aca904b0b44167867115222a1c568835f1049337e66f80571b4d451e31893ba9ac302a4a734ce399c61a8414086a104ba1a8415280db060a0c0c14c8a64904b209416d4d338ec21e3267ec4932132451c0684ccf8d42097466748cb80ae232a667c6a1054a0c1417c82cf199e351c02280af0f761ee43fb884d0932527c23b8475080a34cc6b08d4d0bb607e49bf8242999f11b46678cfd275e1ee442686a1054a0c1417c88ab1a9a10dc89e8d33047a088c94b805100de48c488a80a0a52f1a8415280df14a9333e9b092331a9a4ee46675253859e090c0fb4d87844e531a66fccdf0442361a8b3c4490ab936163d194149aeb21344554d6f93d219226adc26b1a8300e49da4cf3838e011c6794d3982aa1482551c2870c66099c877497d84ce42ea465c2d3059e17cc0ff46a192fa338c69c86a11a8e232c6a08aa31acd35068e08d5b087a0144236913d2632104c8eb8d3319fa12bc2ed804304c6071ca709413181a1efc3de8d410fe6437490f8d6f27da1c1c395855f0b7a35d2551d45f109a1ee49f18aa31a65))) (q (ReplayFast.packedGroup 6 0x1e320f7cb33167e153c59a401d82da54cc19782cf003a1b5c36083470a36146417889d707ba22143c3857d021207bc59d919502ee2ed4120c4592b0907be00e832f0d820bc40a7912d04820cbc00e86c105e2044436b82cf068e22140e483dd048e07ec0a781ef0b9a47cc557836d87ee17da0f7c2b7048e443403980d6803b0cbc00e87eb03de0bc40aa86cb012e50f20f7d18f0fd60adc00e824102da54cc1678109021e0bac1b68b7f03de460c5a68b3923292d3608887eb003a090415b918f05d62dfc08482cf169907be175810902220b3c36d81ef112e07ec0e4920f0bf62b2c22e41ef812e042408883f7086e483c89681fb03de00d25bfc1112a6650f44e78df10b9a17dc1fb8413155e11342298acb0cf2184a1b6c24105d6043c0848111231e1fac00e816d2a660b3c99c836d16fe50f44f9889696ff0b3ca99816d048200743f5918f0222042408782eb26720db436d85170afa2dfc2bd846508be1bdc55788850e712dfe2358b4c86db37c48c185170afa14141b6913b16990db637b85310e720f743be81bd16fe307c6328b8119620db46534b7fa3f6187c60e8b7f175e318c1b68caea3f72e4c5d88baf17320db45b5518f865e463c17888fb0d96195a8c7c7eb003a0904a9982cf022204248c7943d139e37c48f9c2410bd6043c0888109056e05b48fd87d123e62abc22f8176a3f747ec900d2170c2547ee307863509162b2c33c51f3856e4d343e8863506120864a588d67037a42640a780d6a31f49ec5a6518396c22d7c57a511f8cb656449e74fef877a09125a6c097056e44b421f80d7242e55f48ee88851699357e2d68ae31f392ce65a4931f02ed2bbe577861f1671200e20989f3089a11444014cbb895a1c143524b59885e1f42565c6d9077e591a3f5cacb003a0af2115c32704561fac3704b2187f21852565cacd003a2514af28a5e928b0eec36d82172c8d09165da81b883df173455784290c2901ee0878154803b090415c81f1159200740b682b3048207a411681ef046a0ae42ed9533065e0554084810f00f609146468aa70a2e14145658b15176a1b640dc894495970ef41df8945928a28f453a8ac31576292c549836d86da2c824a2c3f90c36238c9008aca88bb122c33c8463257a4412122c32f02aa042415982cf087e21d484e824511e60efc1fe863b0cf21174249918e90eb21d4647407b846a0cbc0aa810f021208b40f481ef07ee2bf420b8437089a11542288517006a05dc03d894501a22c5489481bc921327840aa4425821e068a00ec24112122d6400e85db065e0adc04b8ee115ce2d3c0aa86db041a2abc9079647084a0ef406980d6969f2d3c50a401d848232ec00e805326dd32ee12085db03f6072465d94b1061a5b1265dc5db059e221465cc6db15cd2d662ed943c954b062406449ff95de188459e492d85e21a3407849098bb64474120d533065e0bb469290db29fa043c120845508ca27fc2c089092a6653f4120845505da043c2328581057254d44634909aa6a24b4310890884830cbc88f868b05da436c6928b59048232ec5734241865e447c34582ed21b6349415c82411972026c6458875154932e61978241011218541fc8cb8997718541fc943d085232e69af820c96b30cbc88f868705da043c084811129fa436c692816d2a660b3c5ac8209155e2b9a5dacfef02e12abe1098aae96b30c2422b844f08be11842c08177176a0ae4159909d224e195433b8b5907f2357c8c188c8976b11842278655142a2d3c5accf6112e12d3e310895882db0cbc1dc816d2e82447a573cbb5197632e2557c21904191a4601c968882db0ee419782cf07ce0d543489131048e2d640b6806b00e60d4a39fc5550aa62aba1a9c0d7057905b65ac8353065e0ee41aa913107ce2d3c5738b9d02da1a241788111242e0b3c34882470e021a648c2873f041a086c22b86790c21350e2e2878c96b30cbc1dc835522621a2417882cf07ce1a4412387010d32216439f8353042a0d6410683f7089e196c2fb4b4fae82275a326c27b0e1e19325a4cd5d031e350a573d74307722b9c8f98b9c95cf116422f91fa95cb0ee41aa4ae395c62b945a4859316b12b962c6858b169d2b8e5728ae30b122b9aba3c0730516032aba2c07304195d0e19783b905e25d063448354ae7f2ad451b854f14652ad651f8ab50aa22b12ab1c041250140e63168ee2960f09d481c4aff96022c1c2a78afea6df0cbc17881550d96548239fc1c90e7d32269968d24841b0444ab14209841a082245ec6ef0766322445e825f26dd15de3dd87b30f6e42bc2bb573d831622bab9dc52f132554f6a9e8412ae7318f423457378e16456299bcbd301b947ee2289336987f019c61f91fa92d3019c4b4538580264e12b9ac47b10561fdc8578837109e4e34a4a858b092d5cce85787b3064a286a104c20900695cc637d8758ae5f11bc2988729187a15fc257817b0f9d4a462448c45086e4a4403c89a924590e9e26683a6ae5b0fcc89b50d58152124c86a53cb8e5215f27abd0a70161079e22993ca83bf079c00281de9c5b3d5c7f182271c593d5e11182251c7502fe31980be9abf3e7c2f18fed1eae3fc47138d5f1fd52e7e3448b9eae5717440e7569d8d3e1a642a15627807a589a65bc3451e8932967cf83451e9d2ede34486990bfd175e01981cf0d3e1a642eb969c976b) (q (ReplayFast.packedGroup 6 0x3f8c5ae8bb28fdb024428b82e90f1600741c88393065e0b9c0aa89090136025c21d81fb0e7e483c81890170bc209ac3f64bb39fc630447124bad8a2e2ecc5fb8bac81230cbc088809102a92fde28b8bd317ee38ec06e873e97ef145c04b873f273240c25d9c51717662fdc71a90171823025c39f4bf793c24e6471f4bb39766278471c4bb3a036405c2f1807a975b179403d902696bb01f406f873e95ef2bdc57fc2792dbd2bde135900c956b09ac818407b956a01ea578caff15e22d746084af18aaa154c5fb4a4795ee291c2a9854f15e12bde5d68bb30aa22bda5ffc7710ece309a579cf13277a4a9a523ca4715e52d762a88bfe966f29dc5338a750d5254da233c46729b92ca6232845f00692c3e03480d290eb00741738aaf2c8e0f645b8469f9652092458742e9803a21d4696850d07260e445278387065e0ba400d8023005e042428c85010a2e171c2e0842f16ba32b40ba80f10d1a1a7c1798b3703f532b61de89fb01260fba5aec5370a6603c2174cd2d0a02007443a8393072234b4286917105d232b42278b5c995b00741c98d2d0a1a0e4443a82e922e2160422f8b5d8dae1a4c34383110db60cbc0a7851705e65a4c64c8c8a85d334b417483bf10ea0cbc3c183ef23f60b3c8938acb16ba023436991de96bb0cbc0a7851716b90ba600e88751a5a0cbc65686c105d232ea8fdc01d05d20cbc69688750d8232ee28b85c7059e32ec1ec9127287947ce1358fac99770fbc184823d287932b600e8393072234b42868875167e0e1c19782cf197632b48efc14f05e5463e12e8b70a2eb0824b2383d9047945c622a9170995b1a641fe869f009e203c6568c9922e311942c04cbba34632ea43ac01d1a5a0cbc28b81550a320b3c17385c710ea50f288ed6470db62e8243ad01507b2427443a5015ae4e0fba696c01d07220e4c197857d0226055400e8391072615f4097804f1a5a357e11786d29a5b00741c883930afa04bc027811309f612ec28985111abe1164232845f0a6e03c464c8d2c9abf00741c883930afa044c28885130976131427d8acb025e1e2c1c382cf0afe113422a844f0b52357c0bb8175005e0ef40e095212ae62f4c6a44d5f88aa113402780f1195a34b67709661085e322a656c44f08aa3266027808925cd1d1ea30874698c7036c04380d296bb292c1794b51890a499a5a1d50901e2129428e4a4b809e3b840504a498dae1b742c58d2d1b9629245254aef9386172256ac3112b092ade0c58fcd1f523efc4cb8f78952b01cc496473f8e7e5cfa545ca4b14922934a554a6382260552526c18502fa3cda524ca49149a056451b8771147d293654a87711519292652487711499292e51e8a9302b2292a520c8b3115a22844098a4127e62b545318b3d156d29065498a53167a2a2a388ca3f145e29041d98710925b0c2418880a927fa43ea48ec46d083104160c5941325da04123c5c01d0726195a22ed2ab04ba45c203dcb5d1686153c5a8401d865e007403d830907cd0dc622a844f04110dbe233846104110d261d8834883cf54bc459416d86e254da03dc16d1596463c1de81e700f6549c22e83470a0e1e2c3c38d5f06de2c0a22ec1e700f624b4a93801d08ba246e197823d2202023c044809b03d2246c48e803488bb01eca93892d03ce463c18691752a660cbc57786cb08ba3492577d43d15de2b2c00e85170f1a0fb2577c8fb003a2bbc0a7910095df54cc8ba918f061a079c03d892d2a4e1b1c197952911f611740888acb059e460c88e8aef1dc2598222ecacb059e07c48c187d10b9a11725d1ca330d5a28f2065c06901950dbe5b1836f164d2da61538a2696cf1ab43598b6696af22e4a834b3d864e5202577c61508bb11743094abd8ee21d9c5b44425964a318c5ab42ed95de2cf203dd18f077a00740b6953300f6114c231817517460fb4993842480f7463c1de9175003a05b4a998abd089a11440ba817913ae043c03d802307da1b2c17680d3034630ec06d92b7013640545344b3791e621d255ed533157a2e8c64c8b37084932762db8f889933007455e83ed0b8e1092645c61517412cde29b85788b1b28dc512858d148127fe4ff8b36975307bc7e44abda2ea05b48c783bd02ea11640b88023065e54fc17886cb0d821a2c47d8acb003a19e41f6878d0a2e14045d441e7a31e0ef48ba8acb003a05b4197817b03ce0fb43c58abd2a7e05c40ba82f10a02008c22c84630d161b2c28b8679175310bc30c887590ea322a55ec1e7003a0fb43c49175159654cc0bd9195167e293c33c93c31579293e226932a83cf05ec8c783bd22ea2b2c00e816d2a660fb4527953f232a15f40f391d10e5219e455ed309157a09a40c18f5123be3d0255ecf8304be477c7d04ab5956a15442a98c9c956b32642aa8cac949f00741f68acb11f60cbc17886c10f191cfe0bd873f1569291e5d485551765164e22684510b5d162e2c9858b149e1624523458b8b16163455e518f865e00741f35175803a0cbc1dd83e6a25b0a64991829a995f099ca8c4ca7877a06f210ac3bb042a591a496c32f021224b2631c36f1601307603c848b22e92ebe3b88b6280f70cbc03d4aa583063d12369c1c903f5032655280c903161b4a5bfc09f1c2d2d36243862d2cf90906a9f817704823fba59fc4532cfd2ce68ce8f988b272b1c55c859314912cce36b87eb8db2) (ReplayFast.packedGroup 6 0x1464048410d84ba098c7f14091803a0e4c1c880910226146c0f782cf003a0e4c03d86cb0dae0244089810905ce141c35583910afa044428d8387065e08541de8fef2c8e02a4a5a810d00e6031410681cd15e6329cb0986a50a7616a43a387531f6a027c7e64215842a0b3c00e839300f61b2c36b80910226042417385070d56053c1c8857d0222146c1978709089a115422885ab1f9216242c58acb0e8e082415e470987261b2c36b82cf223e1ac620983f084830efc3ae421584820b3c00e839300f61b2c36b80910226042417385070d560e442be81110a360cbc1dd821508aa271448f8f631f92447c209893d176e1e043ae458981ae037ca5a8588842b0eec10a93fc8d570fdc1fe844f223e17fa2c4c6cb0dae0e4c1f183d9056e0ae4384964700e6034c10d844d22f20734a1f4241803a0e4428d8b3a825f098c804410d9fde01cc1de85070dae29740868ca70e8e12442d4845f12590246197801d00f644ac28d85130a32141c0aa812f010e1ac43a3911507220e4c2be838706ba1aac1a3876304822d145a98b6516c62c9c5a586ed21421624048424190fe09045214747877e1e041f747118bb601143a3878b03161c449578f8a8f173bf473b89691de51d1ea0587b70f7642bc3fb871124163bb473b8ef323023bf2388ce951f163f348c08fb48d57007403d832f2256541428d85130a32141c0aa812f010e1ac41c883930afa1b5c1c380db0bce52d42f591792b220d1c1ed87812c8e16a435580c302ea21fc5718ba88d57443430882e98c6a2c5a120c1f50dae0b3c1fb8413263e4cb41a3845301de1e04382920c825f07d4a8286d7059e09045dc408d8dfa433a044d05b03163c7203dc07b0a2601ec089812f003a0cbc04483d902aa200411a85112239022603d8113065e05543a3801d072201ec097808d02261b34174878b070e0e4c1ae832f059e200456584fb0a1a144452589050112129407884d702ae475c22684510b5205d41de81c1234a0fbc3b1885b147228a451f8a3d0d561914388485b9ad62aac53486450aa62afa044c08903d2013c64c88e11192154c4764801809e357a3a3c2e90f161d1c12e8ab48e8f023403d851114d104163b88a6e811b01ec089812f05d21e2c1978bcf09f60554286808d0da604145658fcb1aba3e2c13a9647077a16b442d4105803a01ec0898bcf025e0cbc0aa808d0da63b8440092b72cc2025c28684fb095e0ba41c88387027e04147f794b5191504165658391070e0b5c0b885ad020a21fc5718ef883df1d1c0f74a6d877a0efc1ed8aee94bb54fc7898fef234a116422f8a94948f0f647c948b584be2dc23a3c7470aaa154464347479906154c63f43b3aa2e54da048c3b30e8d023e0b693f10dda2f7203dc07b0122023c45a8bcf2879290e7d4818b1de122d6047801d05ce22d4484c095057208fa45ac07b012250f22f3c0df19b2036a082c04102090bce1358d92811f01ec174878b003a0e441c38393065e24242f382f3011e0554280811102120b9c20b8a31116a54fc7f794b51b2609e47b991bd1ee9023e00e83930722179c179809100f61e2c047814f146225e60c58eed04ea3bea45ac98904f25b92179ca7714521554535408f829e007404983d905d20e441c3832f05e6006c0478bb510fe27fa065c3bd0776032a179c2cf07b222d41798687224e2ee22f3c07b0bce29a2484c07b14d200741c883930e7e179a45ac2351495179e13582e90f163f2a048c32f0122055400e8393072201ec0488519116a1cfc534801d05ce0ba43c596df04f2179a45ac01d0d62024406f485b96de3f22358c3e3068d024636086d700f60074197814f05e6013c04880950da6591c120c3db068d024619786c1029e0bcc36b801d059e292c1a383db2bc101ee28d801d07220e4c28b807b0e7e0242086c31104821ac4ba34091812201ec282851705d21e2c08689e1012603dc7d4410d8bce0074197815505ce04241c883d905d21e2c1c3839306ba0b3c0868acb2c8e177413c8dc6821b0c4412086b115fe0432358cfef037a124456a45e7803a0cbc0aa82e705d23de203dc01d01220f641f185050a2e0ba43c5838707260d7419780970572055407982e700f632e4b2386b10bce22d442d9010916b0d741c983870a2e141407985e70bc6145c848885b92f22b9c5a78aae8d630cbc0aa801d05ce0ba43c58af6837f00fc5e4407b857200741c9839100f62bc452381d5065e0554173878b2a49024658e801d06ba0e4c1c385170a0a0e4439f8091159617740df82e90f160cbcb5982e702aa026c95b86b12c8e0ef41ed85ad0b1605c45458f6c8d6309d46e345dd94da29dc5338a6f17fe2cdc53c88ad0b122d5a048c01d07260e4428b873f037e1414174878b070e0d74197830907de1d8c04896b314e229b453b8a6714d62cdc36a849f0d620b2437788b30d0a20842ee84b28123024400e832f05ce1b4c04d8154821b29b453b8a6714ea28a45358a6f14861bbc3b893f12a5a04323f6c489087d1c4e3898c350aa230c2389c5550aa630ba25bc8a110422cf425b823f171d179e60d8bf917aa30646058c050dde1ab425b87710e26216c45a41bf812200741c981bf0a2e0ba43c58391065e1fb44848bad00fa05540848b5d1b1a40c42f18a5d0bce405a52ec3f722ea037c7168a5c96bb2dc457849098a2e)))) (q (q (ReplayFast.packedGroup 6 0x734173807b03ea056404785db070e0e4c1678207176a5adc288843d0afa290c39f8045080a1fdc4278fbf28be3a52103c87f0afa144410a8bb8839b0cbc00e82e900f607d40ac808f07220e1c1c982cf039a13ec288820701960284b5b8fef00da05c456585ad15c610ac1ec8a49177110ae1f783bb1f1a28ac5b48a28840f0cbc00e82e905ce073428884fb00f607d40f68159011e024436583910726021c1038b290762273c99643b187f60fdc227857f09ad0bde49289232659081e1c381e703ea07b417386cb07220e4c16784a501e208141f78093040e05d40e0937f05ee08c42e686a506de1d4c9a6437196a62ebc5b0436f88b616a217bc6db05d9081e25285370a7a15040b784d7231a48345718af91b95081618683bd2b6205d426b854124190736197801d05d207440ac808f012201ec1c88387039a079c04b851d0dba08141de83d91222081a094c1f503da1b2c16781288477023c04880970a3a01ec88a820682534cb42338b290251081e04380db18c647746e4845709e612a4996420583ce01f41c883ef2c8e0a941018b3507220e1c11d839107260e1c17b8207175e08ac1028ae8839b00740ac80910722073400e82e903a2056403e808f01220e441c983708197024c06583ee840f0e441c98b1115d6081c1b7420584922cac1028aec86e328ac5138a3f174628f451b8a29054e0816102836f8ee208aa174c07b065e053c895423b8d3e2c12118c2cf2c8e01ac10d41298e0a4572047c07b025254140a7808e82230c2411883ee811f0ba403d81292a0a0424088851703e2143404783710d61023e1978129059e007403d81f1011e40541ec909d0566541408885010a2e0ba428686cb1596591c33a86930bfe104c226842d04750ba600e839307221434197807b011e04a40f883492b2245e4a8281090222145c16782e908a60dc453685c91596591c84e814f245a19cc11d42e9803a0e4c1c8850d00f6023c09481f1069256448bc95050212044428b865b27da29b42e4836f212a053c916964704775b9c6688d511aae4e6c6b842159a4205f468041298a1a00741c8839302520d24197807b076204a400e83932b22145c1c8808f02aa08ec048838710fe05d46f88215195a25149bf82e929a104a61d8823b025210ac2c4c5890d5709ac7e54589831625ba215c32f076201ec0aa86cb238210ac2fb455584d61552215c07b0a2e02442e68df08763145c00e82e70222023c286809100f61b2c19786f10d560fbc1de83bf0762173421585ff0a02200a215c07b065e023c00e83930d96024428682e70de21aac1f783bb076217341df83bd0612042408882cf0b120ba4b95865b223e186421584668de31b6c6f846ab803a0e1c1c88109054a0b3c1c9807b0d96143417383d90a021c247f780a92c8e1aac3784709822204a4047850d0e120fdc209880308aa1b641d8846d10e91c2600e82e700f61b2c1c983f10fae162600e83932b2245e41c8807b0a1a0b9c2c4808f08aa113c5778acb0de32abc1d84589967e27cc3ce83f08aab59147a743b1812237c21a4cb3f0f39081e1c983911622080c1038acb16162c4c36d8765148e591a11dc01d072208ea17bcb670d522d1a11dc517167504a600e839102522c0a0f3c3bb056e0fba094c01d072604a428b8bf08253024460f801d070e2f5c0f38b930dde0b2436786b30aaa00741ae832704760ec41a48817103622dc0b687650b122b2c280820305ee04a428b8be88b13145c5f9423b8a1a00741c9835d0b1208ec6114589811e0074197821516e908ee377876504764fc20f3c50d012200741c3839306ba2e345fe8bd1064e1bbc3788c010eca16240f3818527e5079e0f388168de3143400e838717a20b240488bfd0d9e023c1ae832f1596140410a820317ea2db41d8834902521e822c4c50d003a0e1c5e8809117fa1aa41c9816d047722cc0f3c8a103cd08561df85a3195a1d7465393bd02a9056603d814f2a09023e0ac808f003a14341c982150aaa145c64042158a2e3252106c6ad0d5232820f3c3270a2e1b8435686a91905056600e8391070e2c9c581815904922c320acc01d07220f8c0488b6100f625145af8af52a0a082c084891a811f00741c8838702b22c9c0ac820d011e024400e839104922c340e6c9452305056600e876306ba05640f3823b0d6616243779537116622b4450881311720d243c18763012200741ae82151702073466042158ec608522c4c159011e00741f18091070e16244a285c71f160a9c6154589a8a2319211dc01d070e0e4c63387630476204c45c8589003a0e4c3c18cc28b1300741c9835d0de20d249f9950702ae16146538b828477079c0ac801d0ec602441c9889d167a32fa10ac3270dc1079e00e850d07263284286801d070e317c0ac850d0122327c00e876306ba0c9c35481e72a6d0566106850d02b22eaa106c08f003a0f8c03d81f10b8e04320acc01d070e0e4c1ae8158839b4fcca8381570b0a329a0acc7830ec617145cc81cd02ae05646538b6a839b2ef49f986f1103622dc9f88bba811f1e0c00e87630a1a0e441c3839306ba07342e38b0317f621fc0ab8bd71842308c047944f27e5023e359808e839b171c0e641efaa7a17f20e6c01d05ce042408883e3065e0734484814f0476233c4698208839b007417383e3029e037c7168a508123) (q (ReplayFast.packedGroup 6 0x2cbc7a6449d81264ee447f439d90fe46540bd8045073a02bc3dd87f7080a38042f28f3e873b3d2c1ce8f41093a1fdc4278b2f1e9a46ecb72919527be3d44b168f5307c61cac45f4553a38619dc8b18e80893b011443f919502f63804b74439d808a21fc8ca817b073a21343dc882d25d638044c4439d9e9612742a895888137026c42685d0813721fc02682552dca46540bd87b9105a4bac4c482e7073a3d142f9913d03fe07e404d9620873b0114700425590fe46547a58d211a3a05ec13a855311fe1744426884b0f72272c3f790af015e4bac0028007008a26247a282e72c2218c485985ad04aa1c1c385854d285a20fc7408f5106820e747a98f4d08e611d403483db1e8e10e4a7745539e9609d489c87b9109a126424e8553114517467a585cb965e22ac7a6937f1e8d16b612e92532555130e2369593098655222bfc2251ef913562a28f452dd221fc690919508da49ec2f984d5098656bc96b81cb0cba15de38f86a48ae309ac7a7454f8ae25582282c3c90de64fac887873b19be1ce225bc33703ad12961df918c88cf0f1c92242df878e57720a0c2df138e0502198c56f0b910516093814482771b04198412b827651b200ec12b0039116eb98859f0cb510ae12d93f68767046408e82e7033d0ec633087630e86167c64b436f8c6611fc424432784c642ea18fc2870086098c87742f784c64d52176c52b0b6e315a174c74f0593171485e42c58a1e14243cb423b82f20672084c05b0211081e01f91e30f8a1f1c41687b3040e1012118c437254508ae14382c4841b487c85491e2840700e410180ae840f1874a234205850a121c3fc4203a326469a05ec17b1ead018e23c862d0cca42bc1429161219a02f4157831f0dda0eb4a10859100c64b220f3d0a928f1073623b93b48387037c87d411399b235846ce4109a15e51e2065c4770b76126c4af85968123220c24d408f8b4e0f2c09c875d0d3613ca045c05b08f602bc2bb92b2810f17bc97f407b8b7a3e9a00ec0870196037c00e83e3012235dc048801d07b20f8c043832f02aa0b9c045807b0bb60e44047901104c62c0c0f380ab0211023e00e8087065e0554173809107c6044c047839107265b54578409181960ae400e83d9010e0cbc0aa82e70226022c047809100f6176c1c8839303860734084837103ce5ba457841e785ae23fc01c8f7904c6544a0e6cd5d2dce2bc20b6c5b91f810426b238087065e0554084807b0d9600741c88387059e3c4c5798bb508be1744ba2410595862b143b28ac681970cbc00e839307220244047808b010e055408283e302261cfc06582e72da5032e0658fce820b00741c88087065e0554173811301e6022c0478091070e0e4c39f810d14d628a453b8a6714ea032c356816d116612dc2828a68819729dc0828a748117021c047801d07220e4c1978a630af901b603680a0810f023c048807b003a0e441c3839301960f8c17482e7010e0734045845508ca53cc4819115118d07360f882e70ec61b2c1ae8031089e117ca7983b102ee21fc17b8921125e24cc48b890b16ce2cf42a783b281170074065808f01220e4c3f5801d06ba0e4c1c3839100f6024404780cb07b60ba4173808703da07d401a81f103a21d8c03e86cb059e591c10181cd0a22025c28281e70e7e0814103815704561b3c1068a6114ae296452986a9093e0b24377953701161a12115c1570ec6081439f8ad315262acc55d82c90dde1acc36a849f0d0a4fc4045c5cb01162902106c73f0ec6187c56783270d5208ac370889f10de2cdc0b682a7151e251453d42058e7e08120f3c01d05d201ec0f681f5010e00d40e6843b012e032c1ed9647012207c406794d1012e079a102ca33144e28fc5d18a3d145e54dca8b8b3c83cf579c52f41cd803a032c1ed964704060cbc1c98387072201ec048808f07c60ba4173808703ea07b40f886cb059e02845a180ef039a1a6411d80db01864d149ff8d32839b2d0c07780a107c6036c352854102ea01f406180c503a21e3437d9169081e1d8c6498ba5041a30b45f782a7045505c67c68c9d1f15022e07786a50a821d340e08174810f0cbc00e82e905ce01ec0fa81f101960f6c047809107220e1c1c982cf0046022c043806900d62ed436d820705d9056663082491865032e0658205012600741ec838705d20cbc0f38097039a0b9c03d81ed02b2023c048839107260b3c0b886d9046217341b7857d098a4a848814407808a269c203436f83da1b64118887f176a03bc215823b03821d4c9bf94d082e3032c1028093003a0f641c382e9065e079c0438097039a0b9c03d81f503da056404780910d960e441c982cf02e206e47f781c102de03bc9bf86f104760dbc38284fb08a62cfc96b84130b12290c5788fcb1f7e57ec7da417183da116c5da821502e1116e215887f01e212ec2be442b81de05d42a086f104771b2c1679391046108160658087065e079c0e6801d05d20b9c047807b0d960e441c38393059e0fbc18683bd077e05c411d84a5040a03c20b8c1f503da05c40948b2910fe11542bf40cb839a0cbc00e82e905ce0564047809100f60e441c3839306ba0b3c065842b061a0c241de83bf07760f6422d802302e221fc2a2857d254213ec2aa85dc88b707d40508511087a10ec3e8857d148621fc0ba845908c619f4388442b865e032c00e839105d2) (ReplayFast.packedGroup 6 0x27bc2cf876113e637c2337c053003e00645208a470e561ca43bd8df10cde11a429f8a498342032459d4a478de628ac18482fb0c2a241c6f84a418032005c245842f094e4bc2515d3eb003e006436c875b011a4f9a49fcbbd127e1dbc28a8bb08bbb1b7437b85dc944f20ec236841493e70c243a88612938f1214295922a840b09d41028285000243ca2bac575249d1f7e19480f90d5e1f7a4e2c1891de1270635e85f6936f09747c749a784d63f0a40ac815005e05324d2c53d092257e216fc33507760b7c18a81310b6525be1c888c492bf1e1c25b4141824e05024a2d4b70cad24f6262857c926710f48904819a8e202c23efc9c105b90646a8f81910fbe2062497cb95086924b635f84b68fab0c6c3ea492591023b92491d32101a524864408ef08fab1abc3ea491f8ce6085c33c491b88da17cc32c480d8c621efc3db87f3270a203248bc04304ee02ba488c46d0825242e907861507fa00d2469c70b0b7a234a484c72908de473432d95910be24b5c25d8c3a84a309d4140928d0c62001400082512152340a428c7bb0fee51ba41fc851107d02462de8091247521ce2db852b08ee0a4c24987110b320694069805908423354597471190e61c42482c63508de124ca24915d23464352481c4af080d23b625782e72d1a56ba46cc47b1269234e63788ac919318c450348bf996232cc3b98c72917310ec30494d2916f236497548ad91b231f2451c263276d1ccead18733097653d2450c4c123464dd2216c6dd0db610b244fc2811425220e13793b4910305f404d4875813a2132437d1a3098244149fa486785fe0bec0e048638ca2194c234485b85f60bfc0b481bc90a321445f2876517c521463b68769184920fe6148be70ee6309a1a4c735069120ee9c79604904f14fca2e481b86560ccc0fe481788c2113c32d48138fae196a401c63104ca19223fcc03f12c51fae38b872322b91f5e38f873122b91a0e36382f08d032fac625837318d519fe341889d0dc219fc34088630e891a0e45c91110e8a1a0c26f47c78752209a335c74319ee19ac22486030b2a1364b4947a1ae224aec352478b8b6e4f023a6c53d02e51cfe2db852b29791c464288b2e8d63123c4158add0d61079e316847b04d60a1c87780050002079c9c1470984ea4d4c4408889215e1f04866800118f9081e8f187c9112218cc1438487040e199a378c1950a6e45149b881c08ddb039c8fa46cf8c5a4eea365c22729911ac641587f72086213c2da97028d3f3394349d57d1aa11a168be88668bbb129ca2e449d9f623f3c94c8efe873b170cb97409b81360e7412e8f408137026c7a44255aaee06f203cc0790c1e43fa04dc09b1e7e0e747a092eb0f761fdc12a949f1e8909561ce8f4101363cfc97587b9109a22ac7a3849d0bb9026e1ce8f411a42347404d8f4f2aba3d143428f4711564edc42680410f72272c76e80b102f609542358a0509a647bc2ed85ed0c9e468cac54685873a3d0404d8f4f2aba3d142ee86850f72213424ed37f238212747a646858bba0e747a0809b1e9e55747a293af01623b749ae82548137026c7a385dd25163d1402293b508ee4dfc7a645dd873a3d046fe80df298a284cae28e8081370e747a093b911565c546fe93b7109a3d1402087b924f63b7405884d30135159e24985668ba311ec9d584988b975754955456f934a53da24ecb2f1e950e767a4849d1bfa024c740847b09320e7479f856f1dba21343dc8263275d15be1ce8f3f093a37f47a4856f1e8a10f498c93991e9d15be24e8dfd01263a047a4839d2e263cfa1cec5cb1e9e0e747a2856f1dba12746fe80931d023d2423d945f109a212c3dc89cb04d646e431891130162192400385db101a47bc2a68f4a8b970e747a28f490b964bec41d960d1ea10e7624e8dfd012603dc1ce8f43008a12746fe80931d023d2423d857184ce4ed21cec56f1dba12746fe8f49046a34bc2ed92f3073a1cd42b845cb893a37f40498e8125f64a2c7a894e31e8d15be24e8dfd0ade3d148e08f4b28261ee4426849d1bfa47047a585cb1e9115be94c856f1e9515c624e8dfd012603dc2378f4927da02748098f508adf12746fe80931d023d2407b8c0903123d0c39a809d2d4d159e2b785670aea02122a9c5db12c5135611289b6893b3d2401c86931e8e135405787b9109a12747a7882f28be3d149da8e8108ee55547a6449d8d263d1c7a4803909aa02bc3dc884d27be3d4424587bb0f661edc85787bf0fce0fe46908d1d0c6a154c30485711e8a11b497d8f3f21ae0894005805b03c23a042ed80a90526435432a92a523ba19e43838f4b093a16941768f4c8ae33d2401c84d5015e1ee442693df1ea21eec3fb85dd08de3d2cb168b2f0ba23d4c9358f4c89ab3d246908d1d0ae23d449ef884d0f7247c426a86851e9e098c1338f3f1e861cd404e8f450be649ec9df96ca8d0b3d242b885491ea115c63498f471e92348468e86851e9613548f887b9109a58b45978f531e9a1714273924908a257d42b846939e924f6c45793b91ea21354342c26b04ce3d3c7a186658c6a1e7206ac04301a9158626885608bff174c30a45ddadde10122e8ce810a8a011468d8d1f25323d241ce96fc89ab135413596e489ab0e747a58d1d09a912761ce8d1d1e96127426a8570893b0e747a28f4b012623fc01c80af0f72213424e8f472aaa))) (q (ReplayFast.packedGroup 6 0xf5218cc6a105da014c01b85db080a1fdc4278b2f11564bbc7938d1507a90bb60468651127e0c620d0c0a701f2014c01b80170be61c1c2ed81a10aba0bb420287f7109e2cbc97788ab1e76310c79442ed9e3e5cf40c5904d05da310c830455da7b621e49ef8c85109a16dc3dc94131e3a310c78b42db83160bb20d0c0a701f2014c02780370be6176c0d0887927be37cc222884c8343395c9778dfa81f3029c0c08053009e00dc00b85f30bb603e40d08c4329ca258c7d441a18bb63564a6881a105b641cc43c904685b7323c3028f3520ba481424c41a19cb6576473440f9814e1a840c0808d03ea014c02781f3006e006c2f585f303a2194436185db01f2180c36d893f07aa185448f845909263ea4202882b106a42bc41b87c1034255e479290711d9247c4a73817b2e3a220207cc7071be219cc33a86df12be11cc245849304fa321416d89631ca23c6c8238ebf0f8622bc8f080f901f61ae43e241a19bbe396cb9a8e66814f0604046804f006e17cc32885db014e06842ae86730cea11cc249827d1d9e41447308405134247822aec1a1014e060402780370be6176c30186db1b664144730893f080a41e4415883707aa419c23e8e4a87ab006432886531482475437b945c8343029c0c0804f003e00dc00c80170be6194432985db0342310c8288e6120fa41e41f98405090620ac3fb90af23c618cc7678841091a4cea0d0c5db20a2398483e81a120cd029e02985f3014e3c6405383d500a600dc2ed8405105620d485787b50aba5cb4797455d80a6013c6fa8d0b011a007c01b8019002e194432984d708d2247c33985dd16b1135e6868d0908e6124c97b8e7a87ab0234029804f006e005c2f986510bb63c646858df51e5a1014621893f10563c8c41b8d891e5e0c6624786728343496420240a78302014c027801f003217cc32886530d86068426b84a308d20c641ea90531c9e1224248848f0316411475e90570c0a029a1eac5db25dd0c662f981a10bb614ac2578707190a16e418c872b1f320634436855c86334164905818b10610b6e6268bef174a325c636831905561dbc1b983ad07aa0b6a0d0c1a1096232020d0c18100a6062c34081a08ec3005c00d84e5095a116421746818d02068c59d4681872a2cea0d0c5f3009e393c6cf8d9d003e0064328865303423e64395871f28ba20e428f94d70a3906862f9804f1c9e367c6ce818103ea014c00f80190036194432986810342517438b807b20b106861ae8839095a14fc0d087609073136425384e508d241142399411088a20e249fc6db003e00642f586510ca619ec23493fb107b14e4a2e421591e24c0a0c0c2150302013c20e456da03a0a04762441d81ae2a9a10ac181003e00643288653042a11a42a78d550aca17ac36185dd23460ec636b851c842b060438e81f30bd6124c24694d11aaa085447882a38dae37c210ac493091a53442f981810922116438e872903e6006c3298df10dae517425684ff0af632140bd804f00ca0a8410a8e59209e22bc82c42a1a0a6394c4579048842b0ec42dd90568303014c027801f0032006c2f585f30ca2194c3618d55127e06044f984690a9e08520c0c04f01ae060210ac5dd2346159418983011a71060632986510be600640278d550e3a1ca439a81f30036085422c81810fda0a8c2b684fd095a5174180830d06220fac16182a08547194c32885f30032013c10a84590fda17ac0c0940308e6006c2ed8d550e3a1ca404680370546517447892a1260612b40bd84d909ca1074979904f20922de4826441d84fa107441c883d105a1f2c2028a4723c2394c72c8cbd1cad291e7608ec7197a3b1220ec41d282252546f242a3861a0a8a10ac6c30ca619442f98019003e013c6aa80170bd611a42ee91a319d210fa0c0c735030207cc15e8f830e5207d400d8459042a15cc9c083ed0ec344241b1421583021ca40f982bd1f261cd47c1801b1aaa24fc0468267183e308c3b58c0e8303006c32986510be6006400f804f1aaa24fc3948735011a07cc15281810a6e11a44f980d9270215cc1f68761042a3e8a4f9c48d087d0606152801b1aaa24fc39487352212060249fc71d0bd61b0c36b850f28ba468c28184ac83030fb40c0421584e229ca0c0c7350ca20a9432985f30032013c02981f51aaa1c74394808d03e600dc00d81811f461d842b185730ada13f425680df28ba085451d47618ec224fc15589ef98ee31cc3b58c7a927f307c5f08777181d1d8649f8b9a83030d8c2b487ed04b606043b08bd7044e2e1c1af8b888ec339d4706866f850654620c0c3d317c102366aa866f0de61b640fa8053009e07cc00f8019002e17ac2f986510ca61b0c2ed945d011a1d843f6853f13de463425291a312760f2c1e48b770e760e64029817b03e60aec02785f313e601945238dd91be6394c7018e3503023942523ca2b1e163abc7ae8c39203128ae1138a5e93e7013c06c49ef8e561ca43be81a110d60d8c7ca80c925e51fb68ea843e8ec31bcc36c80530036291c2cf93d70ec249d439587292cf627cc0d080c92305023636c808d0fda11a2337cd550ca627bc37986d903e617ac32886c30cde51724f7c6f30bd6194432986c313de1d5c3a78d55145527be328865303e617ac36189ef1be2291e3bd890705f6443a4f7c6d9003e006434b867b011a11a2337c6f30cde) (q (ReplayFast.packedGroup 6 0x27061fe83f71a4d26b61fe83f71381268e4fb87771429264650e876f13ed0a7e14f83f723e625da4b0c3f71ee50db61fe836c8ed71dac50a486d8726438a420c46108ae1f5e1dd96b88dbf09aca6c464592ee28043228a1883b32d3c50041d583b2074c0ea89908adb0f2c88743e98ada0a1c1418eae853f0fa414f83fd07f22824479861505fa0c244208b4f0dbe0fbc4df43e990da27cc4d687d710da27cc49c83f7140226fc40b94e107d11f5e2308457289225821f4c9770d861f5c8ae83e90df225fc12489a2927324e450a49f390820cdc4df486d93e61b5c43649598c3a25624f9c6df135b186c50a46df942a0f3c2c383f707f61b7c3b688311402287436c86f30fe25384a2e49a18db21bcc8ae496b87ee0fe404c843e90730fdc1fc8fa48d3b0fdc1fc8d9b0c0a36a232fc3f707f240dc302903a85e30ff41fb8033003e197c35e85fc853f3554230844f0cb2118422788390cb61fc44b0869d07f6517414f82f092c30fe41fe861107ee366c6d4860514110bc63f889610066007c17849618b0e20e44bb8461089e196c37c83f907fa184450a8a09143a268c3b689bf049225fc1598938927f285450489398c3e2562436c3470d1e210419d86e5089e0ff41fb83fb207a17f496a484188c2113c48381d70d7a1952347c2f90d1e075a41cc3f707f21a74a70845708c2512440b8839053e0b6a41cc44f08c2196214fc461089e0ff4016845723221bcc14f469d8b0e11841fb84570d3a20e4a248da890730fdc1fc8d9b0db21b5c18986db08be115c0188605141628443b2876d0e86283c4dd8da307160e54899809f1fdd1a766aa869c80f701ec7d44831943228543b989be8ab7437c2ad458793a20fdc1fc843f07f2161c7de48278902094235cc34502b9161e2c38fa30d72060c0c48f531dfe063cac78fce8d733f1c1fb96a91f61161e7e386a108be113c1fe83f707f600c46bb8fb1104e3f3c2c394f51dfe5aa40bd86b911e21602413cfc707ee3ec46bb84750d424a6477f8827013606148d94827803e00c40a78193277a4b948ae48138d9a0bd23f6c4fd0b651f0e3e1896b06ce26123e1c36106be258237bc6db061a0c4436c90f68d7311842278457031222048b48fa28d3b118422788128bef1b0c2fb4681892202a429d97388cf70994ae1408788da021a328c14724b9050e093832902861b822fcc2ff1359177622985f88b43062486844d788d61314a54449d815614dcab3431981f24c12178d4b70cbd0bb6037821788764c3a0d0c4c908de584ca88935883031d549d240f985aa03bca2e40a785fa0bc4a4b408981121cac0c08053014e032677781a31475029e053804f01bd029e00c8651003e194c2f9804f014e03e44f984690a52032404487170e56060402981f3006e005c2f58707034210fc6aa8eef2afa51742ee8c57094610d42da821705760a4ca0142178f0e0f7415b83e50a425a7c49141a18e5643ec65582c328063bbc0d18787230503e6044872b0302014c77781a31476013c06b40c981121c5c395818100a6006c2f985db01f234446878f1b28ba032497940f981f217cc0c08fa881f3176c97981811aaa022438b872b00a6006c0c48d9701925172046ccff0649022626b818100a600dc2f98707042e0bb404490590342417a044c2170be6060402980370e0e022482990510b7203e2044c2170be635540c08089109a093cb16905a8113194c2f980530302029c046804f003219443dc8869011216ec65a83190e863684728905d23e21fb41ea86f7104d022604491f11ca50c66053818100a6013c00c85f30ca2194c38391590e860f540c5818f06323c7c78887ed0e3e209a127c477049d0bb62ed80370302101441a87c1042e17cc02982ed093a3efca09859d9e6216e4796449d880a1fdc427849d25de58b45978f3c893b12742aec5bb1f91146679b85bb1e650bb62ed8d5500a64bcc28c818b1dea176c01b84050fee213c02988792c5a2cbc77e82ed1e7914662ed8037030235fc7df44d78302085c2e443d5910224e478d43199b42062c6824217814e013c00b85f31aaa24fc21f84892c0d029e0c0805303e6007c00c80170bd6194432980a7042e0c641ea82f9060a241c6f8867b0fa211a42ce842e87ab0f5438f81f3014e085c151801b28ba24fc6f8850b26050f560f980530302029c10b83190546007c00c801b0bd6194c361873b0d3a4fec37c85a12cf6292210bc18100a6085c18cc72b054103260bd80c90a7e4e02150c1a31dde2cea10bc217014e16d40c08053006e17cc38382a101f3414478c80f920a50a8610b80a7030202340fa804f03e600dc32885db080a4bcc6aa8833105605ec448883705420c6426b86030a320f5416d84731cc2392c83345198c06085c0c0907920fe2b6483e44d79be2142c28c8ad719010c660c080531e550a862ed92ef006e101441a87b5105642bc3288d55042e0234029804f05420f546f584d705b7247c3e8867285430c6410b808d00a60b6c150431980a63bf216dcc970e863be2150c0531e61085e05381810b9207cc053804f154e1a843c487851be2085c15d80de842f17aca01821707aa1f420d0d06305b63c8207cc52b0316315a053c0a70d4206841ea82ed01f20604029804f0be60c6415085b719090a8604482a085471b6c15143d58032194432991d52896) (ReplayFast.packedGroup 6 0x2c3c06f4219803e084c10c80348437007c1e4970083b3007c8c692e90eb90756af48ac8828b1af426593d48287010444080b2828306f4491403393a6026a018d351126500b621c94b4804f089c1128fe4803f05040ea829f003e009c3c389be803f009c1e7802d0282075414f86d708c2113c1fe83fb0cb200c438d81d5053e0504230802d089e19643bd89d111ce0fdc4ad8901003e419430c866301320ad200fc14103aa0a7c3bd895b005a27444738033003e050c0fd8099056a1a744bb41438c3625da018c1d507ee007c6d2959d1afa186c4b8402d82821aec22f86d703aa0a7c1b687170cbe28543e14027804e0b3c0a086d70d82457434781d507ee3ebc1fe83f90c222824302876a804f05044e881d511ce118422783f70066007c22b83f9004e196c4d6802d0c8a07fc04c82b5209639547fc8677133e4192016c619004f050436b81d5053e0ff400f802d004e00c41fc895b12161844182874b0dc505064e8814505e207640ea829f0f1e13f41fb83f90282113c230832b0caa142430f86db29a21d2c8ae86a70a2e10fc03e876310e2050a0a2c2f103b207543cb829e82830bc40ec821b13a2075414f876311ce0fdc1fc8a0b141e26ec3548323087e1b8403e8097114e23f489187a7028a25040a089e685e3086c504832b03aa0a7c4aa89ae83b30cac0ea829f07f21b0c4aa878105e21f440ec478191ce1e0415c893e8f03075414f86c306561cac4fb8a568d87205c195469d88c2115c33981d507ee198c34e432b8656292c4e84303823e144408b421b84360c0a30dc1d504ca2582181c60313a20c0c525861a8d3b09a481d465f83aa0a7c39583f71b1e36443f5421b8f02075414f8461089e0ff41fb83fb08ae24e432d87f10d861cac0f8821b289224043f5877d131e1f0c6c7421b83aa0a7c395895513a2239c34e865f0fd60b4417c821b0f851e064e888e712d62702371c6e322b90ec636e83b08cc7198c4bf476b83aa20e2347c1d5053e1d2c480461f83aa0fdca7042b5856a59c230cca0112b228222d7d72d10950cae4e0832a8b0f0efc19b878107d50f76105867683ab27440ea8a4911ce0f7440b85e687bb0754230844f0126196c07b432b87fa0fe44f288f303b1086e04c82b90485075634789eb043607544c8858683ab086c4f5868f13465a1c195845f03aa1c5c3f58a150d421f0c7cc41d593d61a3c10d89a313a2239c52480990d7600cc00f81d506da07ea0eac9eb0d1e086c4d1845f13a2239c5248099065624ac4d090db03aa05ec3e183dc88bf0b4437c899887bb3e6466c8c091d410cae10d89eb2d0e0ff41fd89fc8607187c310861d1415086e10d892b072a239c4e8809905720ccc99b83ed06060f9a10dc92b072a239c4f5868f13a200cc00f8d5504360fb44fb87870fd64cdc42083e7065607dc4d081d8843727ac347821b0b0e257c3b5421b9aaa0f941ee84570d1e239c15b89eb08be00cc01386190b5e16a46d6895b043518661fc89d107ee26043c3846111ce0adcb3484570d1e19e449589d108be0ff401883f901ae259c0bc89fb061e18624b3c787072a067c38c872514a64572420c8e70132268c1fe83f90612210430cc619127d24ae4e8892b12ce239a52cc09301ed24ae4f5868f125629642c3895f1321296636b8a579aaa1faa495c9eb0d1e1dac2c387290e5635543f58b491255294e47380990db624fa525c96b11cd27ae4e883f707f210fc4e888e7013214546aa89ea94930fdc1fc843e93331b5c35d915c92cf0fdc1fc85e712ce2606049843e92cf239c07b85e68f871f0c4cc8967130126861fe83f72cb11a3e4e888e712d61a3c6aa89a103b11a3e35d877b0d1d291e8cc8f9886070c3418187ea938327041fb8033003e291a50ec285008a4b623b5c76b1439268e4d187950b0d24de49b8678942b0ff41fd8a14948f07dc1f849a18d86268250ac2cf0d8e1a924b3c37312cd0bbe36b82ee94071bcc35d92709347268c4df49fd9aaa1c6a4fbc301061a0f9a3b5c76b13ed27ae1fe83fb127e076436d895b0d8644ba4adc3fd07f224043084663943a198c504495586220c143f5461f9406187c4fe461b92b6186c4aa49dd808a4d224cac6af0f212406230801f005a009c22b803107f2247c485867290e30ff41fd82cf10e1050e50a89eb120226540a189dc93cb2854504861b140126be1fe8b20929f0bfc5ec414381fa050a3c8c31d294e2f7a194c3290dc105060a083fb07f204e427985c50f21011e02389ae929b118c4f2470d84f61c32183c307129d092e465824a8ca303943284947863625321b7c3f506dd044617e8110874f10f41d3437b86f6251a520c3cf2d61286602284049173122c45c4747866e1d1a508c5c122ed257e35d895e80f3122c03c49f3ad0e5a0a4dcc03f168104862408120936714cc6da49af84ee3032386c0410e1926ae0209666929f0bfcb48424b80ae092a4a5c43d267923d60c194b890630fd4b0e440f8d92103a178c3fd07f223ca0edc5a30b9107560ea8955129e076c4a5414193e620c417888f5028126160d3809a91eb0d1c418c8310b0d0bc628d89aa8283261417889b9053e23d450889af1356140c4d985e50281284628789aa93e7161c50889f285e352dc1784a11942214544e84a118b0e0f3c4184991932226fa347c68f134127ce50c877513ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e149f68958912b02746ba435788ea0d5c7c28fa904ba22547b9881914860614b6e809a92b311d47d789559ebe592247ec8350f82098ca3d4357808a11d4956940f2d523e2c257817b0066062c8db8eec86333844b218e1484c303b4a2e422b88ea092c350822b11fa352470a8fad1f2a0d5c0498e8f12823ebc133826108de49a49f685f10bd61c748d1881902f60c6455242619f2a099c31a8fa9031e02c43db87b9109a25ec59782609283024c61f8e8e86af3e144a08faf06ae3a3c4ef817b154a27140c780e7260e3ea21abc01f04ba11d41ab8fa908de435429b8aa510310d5e12e818f06ae02c24a0cf85127f4f7c49cc84d12571ee43f785ac91fb08ac12588fd120224ac49c893f08de49a42ed8cc4927f024c02296a9114259b249cc92b046a013c49c934d198a176c0fc813b15cd24e649580932d5224e40bd8235009e593c0179306927359b461f956e9257092cb579714902f092c308c611102e388247ec045255a3e0c1339714914f3f342588efc84b34f349c0422b849608ac12c88a71c2a3dcc7ca8c15012609dcb428e8e914f0964115824b2bc6383c7b88eeb01260624453425984b23e147b988af86ae4baa12cc22b08ea36e4af196491edd08ae1258259115e23f470a8f731f5a3e54049804304ee3a3c03380af0f6e42bc9c681a5228a026c94a8fab04563ebc31a848f12f508ae1258e15012608ac74748fd915e096412595e311f9240652c8e1e91fb383c7b880931d1230240c188e7ab1e026a457c259049622bc70a8f731f2a3ea4049818f1d1e5c3c86841219f5604847d848af84b2092caf18e0f1ee23de4049818f114f302474448a18c6a11d44558963109621c62ed926f12f509862478faa84b309640e3887104c24a1244ac043276921c67c18f9504ba4df212cc4751ede3dcc12c941a845711ec115484193624a5241cd39327bd1ac635897351c39205e61f8dd08fe347047c247eb9df65b747be47a789621562090c6350241096612c825b1ee10dde2f1822306ed061e8e08fb4802300440c34461850611823c3c4ab28b9159e00f8a0508d6124c0548415082617b42b3856111411c8630191c48c8b112433446018db65a3a2aace970b763a72125c555007a4eb41254589807a13522aac24b2aa619143c3824b0b124a4c9dc88af08ea12641338f9f02f635ac23584750d42212c42788370f6650448b284d90aaa14dc6d884c517861c842c045898c8a1e1c125860125f622bc9dc970b2dca51fc2c446018f0e092c03087a727b23f5cb9e846d0c011e9e9ec8fcc8dc71b8c74646458f0e1914125807d27721fac06b8e892a4a01849ec8f7f1a6a1a84236926927da238ca61883b043a1e9a3f5c24b00c24f647bf93b91a6a1e1c32286a10dc20bca3d3c8ab27ba212c13e87a705760efc3e1c77d27d51e9e03090af106e51e4a7595788f0f092c03084750f0e3dcc45793b902f64f647d7826b04ce3eb47ca86350f3a290c5e291648f0f40fc12547818e9e0b6a366d33f1245191636686451f1e554c125476b8a66130462446e38c6209a4324436586ca5052322c24b0c8a00f4451465f87a60ac2322c64504961b347b7865f25263e1232fcf6f0072018423a88ab298e22bc4b1884d109e481410e817b0bb620b43d98c5b1dd9191612586450cbe555c9cc8f8e8cbf361c7b78f8b1f1e00e445593b7115e213c13d817b12f21ecc3714645803e092c322846d0cbe1dacaab88af25f2267c01987b31f224c04427877b965e3e323b5c24b0c8a197c3668f6f24f61334b9e8eec8dc745947c1464584961914366cd870495197e6c38f8a8c8b40fc7c246019efe34fc77e424b84963dd432286011aa21a849cc8fb90d9a3e9432f8e910dc3007c236926927da02a414984932a82435441d93fb0fa24d9c18782fd061214fc0a046cd849641047ba46c3a57e2cba360c18f23511a7638585bd2286126a322c6011f761914748865f8496551c7ba441d834a06c4923809a86ef193c0ef83770561092e03e824b087e1074300865f04963e948dd8fb90c6a01f421f91c5241e1a747cb86a784ce2fba34ed1bb1f7218d43ce8fb525323bcc347d5af08ae52ca32fc60104963e9401f8d4f1a9650347dd864527be503c748884d10962f24a6487b9215e0c9407d91f08c0301f4300424b80fa092c300cf8701be097489c87b9109a53141138a1309323a44959827d08e657f220cc05f04fe1802125c4191d22197c7dd824b0cc7079c7dc424b9aa2092a32fc4191d2200e497d8fb92e1e46e220cc0570c8a3eec97d8fb904d618c400f91390f7221343df89e9105e3e9401c86451f760a4c05a869f0d4210c49da864908ee176c7db841924da1a0477984c524c23ed431d89ab1ace3ef2322cbed013e19141358fb88c8b027c9ef884d0f7247c40bd882d17da00e405a869f0d42187c7ba82671f2e1914779970d03163ed42378735013a55d47d284c109a217cc44a46459c024c947d2461f84c62fb230dc2671f2d18663dc90128c23024c5bf8e208adf035c514446184b215ba0e5c1fb03f2072c36686a488bf007c073805500690f261e48671221d115e10787d0889f1f34ae043fd8e5239c21fdc1a7090a061485843f99f5647ac77843f7894e12a4978920086db13ecb90432b8bc63f92178c46f25fa1cd4adb42b5865a07c4692429f81b6) (ReplayFast.packedGroup 6 0x17b42fa949101d2024435293451f7a1d2c45d44758242072c7ba80bd0496385c0438cd91f4a3ee47c38d510d4231f446988ad0f6e3ef42da85b7215a3edc8a6874f013614b418c8ef3083a33f413e880c863310f40349233131a446c2c9822f267d072e05e8121010e3ee47c3825d00864bac87a82230bc6234c45687b704fa42947de85b7215a33f40078fb7034a4534a1a809a817b04841258e17010e33647d28fb91f0e0974a068fbb0c5a4eec7718f751f2e072c0208ef3099a053c17389e10236176c05e41cb8c5a097463e88ad140e1efc3e085470fe6597c424408782423e1c054825d0496385c0438fb50632259c7db847703950c66090825d0496385ca0681cba83606468e08fa4810f04847c381910c6a048412e824b1c2e354435080871f4a0114ab487b90f3e4b7ca269299276a21342ed8f75095e3bcc23b962d029e3edc7de93951132359caf095db26890646090825d281a506c7d2808788da092c0908e1700a202a46a886a1087a4c648eb84131de612bc25e8825010e3eda0adc051046a11ac93d85f309824efc32e871d03950486090819102b61bb423a83f5238218442c188ab109a272c18c826b2452444c2a6881886331ee41358319275e3bda2c1c6e3115610f489e91c11f96213442587b9215e20dca0990b50b063bec13e86032466113422986768dc730fc21e913d238211d47e68fd7115621343dc941306323bf2308c43d227a470411a809300a23a644558611109a13340a7911b1396278401185db076656cc37146ed824206440ad88a30dda024c4c891c108ea3df44558873063221324c8ce8927323a62451c15b024210f48e093190dda21ca44ac71f27d9184674a92231ced056e090824b0c22225423a83f525f6387c455826b103221349db817b02b6010404d8fe91bd522561258e0f0ddb010c4514611849618440c8468183ce387a0c8c12108ea092c340819101b61bb47088e8b112a3e3ca2f884d0f720c648dc80411dd9225623680511a7a1a848e0843d24663e2c48888dd1dda12bc51388251f191bb60c880db0242092c376825d112922be266814f13c2029491c81f10239225621e8a688ddb53ec6e843579282150a13fd34506ad064634084930242092c35086ed0322384469e8069238210f47c588ab273221347b787b928263bb491984cd2236263422989e1045e07c43e89491268a0c549a38cfc83231bb43408121049609fc8e08895115e2644911899104ba11d41fa88ab255a206442680050321264677b8041255922be21e806904ba11d40a784cd223627840f8811b02f6206244ac12104961a04376827f2382225409091c104ba053c4578475103205ec7838988930319e406185928fd710742c9427f84ba11d41fa86a119a222ac9cc92ad103221347078037008237ac266827f1c3623fc0c782cd1c251bb634080a90242092c35086ed1c2234f47c78051238210f4513891126323e2c7c684af104a3bb2376c12108ea092c12e86ed23822604956881900860104b7287eb2e152606090843d238244f498c8895915e21ce7bc92231dd51bb670f92ad0086010470793251bd51a063768873112a3a2c0f38f90803f007c3404863803e218a2a7c01f0a9d25fe00f924288cf007c2334979803e5c0200ec01f003904ae00f812a8a0b007c2824209803e08224bbc01f191125c600f90d492d7007c9804967803e337a4b0c01f2659256e00f959e92b3007c9624955803e332a4a0c01f27f5240600f93e89073007c865478b803e425a234c01f08d1041e00f8106806b007c01a46ed90e622547c8862d04960484376847507ea470421e8f8b0c0a2a9c41c878b191e026c7c6965d0362124414f489590e6092c09086ed2382225412e847507ea3f3445592ad1032213400280410323063c0c84895a7b2000495648738242092c376889510e522860c2809a912b11d421e913d1f1e09747b48fd690e711d443990ed1edd21ce4578872810f1244043487384ba11d47b48f7e8ddb11d470889551c4115863f994f684ff272c24980a9245242fcb0885290bb61c1ca528561010908ae21e913c824311d41258121045657ec70a80931d1e35d413587b906324ebc778422b824208acafd827f1f090d5e350933f19f909fe12e835d08ea0fd445593b510322134002804103231fbc4e5961102b648a49c194150a9a09fc0c8431982b61bb404d422b88ea0fd4afd8f9504f622ac40c884d02f62a947f489c48243092c18c812112023eb2090c3190456092c1ab8e1501263a3c4a08faf0c6a1e7409046b18a7a5c1c3a641219f5218d403384750242125c426884b0f7242bc4bd9413271a11642478ef1034a5b0c7d59295013504867d4807b0b6e04821abc22b06ae1cd444a4357863208ac1ab8093008a1ac4af18873102e228474a92991ced205e11a8d2f0bb64bcc0bd8816914f4dec7e74873808a228474446b1863208ac1ab80932d5205ec43988a72bc61ac2453c235102d21ce0228475198a503c2ed88a7188230fc74e8e95278e39da40bc04d2db51ac67bf8c3f1d110d5e022824b102e18d43ce8e1b253237ac1ab8dd10d623024a4f817b1c02383a1abc6350f3a386c94c8deb008a550414984930c0619e43a088731c3a49aca4c8e2301365c0c46a954286330c647d689b72e290c66125822b06320d5c2378735112a)) (q (ReplayFast.packedGroup 6 0x106c34795411d251a3e907868e914b22ac7c447c9952a22ac94c8fa688bb20f43e4845d115629e47bb47c988ba0a94452927b227a02d4455822b13a2143c06c89df08da22acaf9825d253629d45378e650eee1f22452c45d115622949689050914b117445292d111563fd453cc26f14f1229622e88ab114a277e7cc818f13bd229622e80b5054a106c452843f01b25932452c8ab25a2277c0c581851e325b747b240dd81ba295241ec8ab1f7d1bf63e988a488bb117454986fd0c6a22ac12e82a5253638ac97587bf0fce38ac021883d08da49949d046fd9156106c028843d130624442ed84bd156611b431a849312e23584a2482db0dfa4e3c9b58542952722ac549845d8c6a246c4558fbf11563a4c557845d115609747d38635092651244ad8069009e226405488ab0836011494c944d04ae12bc2ed8c411f323bd40a78abf04fa0a54657887314d6026c17582e50216469410c96610fd619ca55fc899092602a433b8d6701a6585410c4a9591563bd222ec8ab155e2a5412e8fa70bb60a940229299289a12bc77a814f157e117455d8a6c957f176c10e86211a5e52741f68a6d068e31da55dc2e716352ad694d8e1895674b8c7534aaf854a037c20d843f2c992a4e5498f76952b095c7d34a93a5be3e9a547c7ab27d92a2e07480e70a8529ee05580e7006929e61118067090253b23e4c0670902340c14087c90ffe0aba53bd6e10ced29c6055936b08d129b67cc96231f1129ae029811d268621ca533c09903f1298e4558e18907b20f470c4a618bae00d425580f082db05b47df483d844e08947f0401f92e2007c41e4a5dac265172370d5410db61b8252cc8ab1eed295e18487d110ad1f6605580e71aaa015c17389f72cc217b49fc424d8fb21ee40c2852d2762550c058824d0006058a529c5f32919292e23786352ad6124cb6b8970949318e44784a15895213ca507d4c51f0525e64bc8922941711ac26992fc941313349ea4a01887a133478a89fb13c207c40c349e7869a1c1230dc275103106864f38531091e186c0d049fd81f24ada4fdc4cd029e046a4fbd3bd24260b324f5c8812a05279e31a846f107204da4f2c2150d49274e38c9326917711bcac34195a9660664173968c826f18d423780ab0a6e06548a280e708d225c49b881c1026e04b467095b312c24e0469846d58ea622ea368c6d10daa439a4e8d13d0a1249ea2c1c46f0b05270600d949a909318e4424490b8b92148210cc219121526fe9b38410930711b44c149bb83063e724dbc5c7279526c62db89af84c624d2441c043110526b68e08cc72cee379a4d1c5db13c126862578910933f1d049d245578e0e21a42ab49998e1e459c77147238e4619524c8c5bb11b1244e31a8d6691fb1d5c33c48d38a5616dc8bd8b2e915f071c6c2484180ce2102455c41b0121228e872849890e758d49cf4781891e1e02331c48f0cc5212629d8468902f124493f480da93236ec29e81b126351fae36c80e72cf646144c782cd09465b0a3cfc3cb27491bb6338878e8dc714f4b5546638a7618f4234461b86260c340dc91328c2302a44b38cd88c0302a44b345838c6a4a3a2a6c729166647322a3c531092211a223ad3c90af10c663978c0284ff053c07381931e29092e148935083230a4c300418780364ea20adc48f128204862479449219e11a2048c24b0242385c04380931d2211ec0c88fb5030e04840c88fb502b602441258e17010e024c748847b25f611bc7d29269008a154a0c8c121010e056c1258e17046a024c748847b03223ee4b2986311f4a3b8c7cb827f00823bcc17394b305eb13340a78b3084ff021c0ad812103223ee41258e1701263a443188ee31f2e09ac11a847b11b243bc2de827d2d463ef20c8c121010e02440ad824b1c2e024c748847b25f63e9494c8ef3102e3e5c0c782671031061e7dc96530321056e0ad81211eea010c1258e1704c602bc3dd87f724aa06420adc1211eea010c048824b1c2e021c0498e911f6a056c7dc826b27c64eec46c87bf0c5616f42db87f31f7a3edcafb8d6682b704847ba8fb502b63e94236824b1c2e01440488d510d4210f4919841512223bcc2f485ef095e49840c58825112a3edc7cb81a305ea289c16c891282b7010c2f288fd08090246090824b1c2e021c0498e911f76198c12581211c2e3eec0488f75010e024c748847b1aa21a840c38fb502b63e9402293df276a213404e87350c35061e09080911eea092c70b818704563e920c3c24b0242385c0488f75009e021c11a80931d2211ec02293df10f2503c94c884d0bb612bc77987b9256e053ca0580bd82f60462048c1210496385c4cb8fa50d9e3ee40c381210496385c04380931d22265c7d2846d24665334779408782423e1c0438e9108f602f404841cb887a014445740bd8496048470b8f8704ba021c748847b28363e9421e913d252e3dd2048c2511f71021e090824b1c2e021c66c8fa5030e04841258e17010e33647d28fb91f0e01a46a886a1087a02f4048844308ee4eec7db8f7503960104779898d22364e54117827e8397092c0908e17087a09746a886a118fa234c3df87b71f7a27a485685c50e9e192418c85db1de61fac8eb4091817a124c12581211c2e021c66c8fa5087a3ee403480a91f0e09746a886a103963dd423a80411de613344c6911b13c208bc0f8878b0bb6) (q (ReplayFast.packedGroup 6 0x39da2ebc86b26fe175a370c46f0c6a1b822ebc5d710d6168424e894b013525ee06d891c929711bc31a894b0dc31cd4370494bae263dec7b8818312532df4a0549058b8e27ca480c0092161175e480886b0b4212742eb809b23823eac3328f9503062df487545d781363dec7b989850a5e4d744c98eea8b4321ac9bf85d70b42241248ec06f2e3524167448e951d2e012c4824901a6fe21aa2ebc86b26fe168474786a108ba175a452c04d14f5175e435843b091610b403c86a108da4d844a58eef114a00ac2eb45a190d64dfc23d85a1120226747bc49018b4221ac245806f12023dec0229299165e3bac426804d0f7210ec34794d326be29ea480c5a10c2311ec30845a18d42168422e8f7312023ea222ec45d10d524062d0804310d61a8422e8fab0b6e1a1613188d888bb122c21d842d08b91686350886b091618d42d08d351ef23dec7b885b7031e1a147b982cb28151a16295846d2a92221c257809b0d0a15622d0c47b120216847ce8f9b04c659e22d0c04b0b42245a482cd1724a9240623d86a110d6122c31a8901232a2d244438fa9031e3e52480c86b091610eca69935f114a24047d448a580de10ec8f284e509d6122c21686a108da01449b0894b01e2229401a49019f5616dc02194ae914b1a8424586352892221c0cf8928910f11b4538957a90e313ec8f2486b81aa21060488fb2907b176c69b445d88da260c22e889526cd079602188ef03ca12bc8ab47e384c6099c7f547c98bca348c12746e1808a11ecac68962889f062c227465f983a0c52308c2630bca1f8a2f5c0452d0916863dd87f724a915a621c924d240601e4861445d80a210f425e8910889f16e4295941c85e3060c178414392fe0c52035c06b01da00d20a0c1430f7e1fcc74381c70281011e16c85a1008e113c3dd42f18bca2772104c2090479068632b93cd19ad05061a293a7178104de237853712e1035631a845d026e22ac0a08d5501aa11bc93493ed0bd617c438e89051d2504de31a8137091e512405a81411aaa035423785c124d225ac0d0819b254104de4558f9902824bec06a846f24d2176c17881372b4215969798fa685e322ac178919d0f8a1ee4a058fa6828318d40a0845d8f3a0352178c45d271905060a080d48453123c29e93a5230a55120a0c141015618d4237853708d211cc4b888ab1f321e6c17882291d4e010c50180b30f761ecc97c91c11bb90bc629b817b2b425bcc99c937105e20d542698cdc845322ac11485650f6e02ccaf6804302c64d6c715456580ce22ac8578837271a06948a281631dea02cc3df87e71eee0b640e38cf303ba18742104229915615a43dd87f71f4e527c7bb4141813603540a085650c6a11bc48080a9091e22ac7cc8d550836060c3cd8229115615a43db897b140515a6a3d80b300863fd22b2c63508de050448088ab1f32060c3cd819b1219058e02180411e0905064558f99233a106c0b18d5508de22ac31a879b0aca3a4c14984932a82024c4b8828928924e94435865f0ad2050432a4565915618447e042898526124c9d2846f12e202a431a82890b0619540ec85650796247400b90988cbf3e6421f834516451846420917d000649f22ccc7170e961e3222ec98508b9058e2cc80d502c622ac8e08fa682c7229445587c90b32035445286e111562964237897112b614a429b861108fa19947cc8b3904e2502c3df87b70ffe42b441b883d1f8e026c32f834525e61874b2d8162907b11bc4b885350b0617ac2f889048c23166406a88ab0c223f023e4d2d11d251b8696f88a48b3322ac7c488ab1c32037c2cc826f03a20884353c23f14a1166653180d50b3203544558fa725263dda2ccc8ab110e4a6c3d88271013a1cd47cc421fa8f63e9a090c6630241080e24981a50186267c2cc40d5907a0354101821f264a22ac7bb88ab14f23862347d543013511764558fc0845311b49368635091e512416d87532c264d9a10fc203263a0352101c21f01aa4bec4558ef528261eec3d98202843f03546aa88ab1dea504c3df87e700a24bec2368d571eee10f48eb89110bb617a493088950f3633cc7cc40d58f9203544558fa70c6a22ac10f8f99031e502c97988710f6d087e31a821f215e25ec9c6845924de06942ed96c311424bca10fc04511561edc4159543293e44fc04d92e11eed080e70c92f91eed035610188ab043e3e6497d822908ba22ac75380d51bb9117610189df1aaa106c370428989260a4c31a944908da5504054883b14e2050652b87d1061e0bf40a042298406277c97d821f08da48cc4558f9901263a9c48b87bf0fce09dc73d8cf30bb6260a06ac27701a9087e1018d5508da18d4455841b13be4beca8093ed0cb21b847538ed3043e39ec9198a791bb9087e67a87070316504c3de90dd22b23b443d5883a8407117433088ab08361a3c7cc818f13be1a9c501849301260a4caa0843f274a180c3cd918504063fd406a8e4e840702c43dd87f70f661edc41b88ab002a527c6c18e2b00c2080ca3e84230452087c6168c5d024e0a22501c8ab1d7a55c475346a791563e6420d8a03087e1a9a501c6351156106c04982351d7a4bcc2ed926f0cae5484907867314062b9a4efc8ab08ba3e22347c7c908ba229434789df115629d47fa8e4f14f3098c06a4a7591562964a4f88350f6a4be470c49df9156024c749468f9156) (ReplayFast.packedGroup 6 0x1ee485787b32be21ed46d3944704fa08741a947b58c6a51247518e8308da29c493445df83c6021c2ef848b0c6a512435086c31ee51c8e3618ea28bbf078c7bd42f789160a4c8ee93a5034a1d0417b85b70a56177a17bc03905ee47c4a09868f1ef6426c77542f78f722134b168f7b24d618442368ffa810f078c17b80868da3283c75040878072021c342c4770b6e24d412e8f6e810f021c00a92991d1200e423d94c517925324a398d790649021e01c8087009653a403a848b09ce10d406f86712d761a3c4c387bd0f724bcc86e884d0bb620f49e6950c810f021c7f242f7a532005401c81e305ee3dec23b85b70a562cbc425884f215e210c3d982031d120dd4a2386d106490bde0f1848b0c6a00e402582f71d1211eca3987228c5300e4b4242f7a4d60a4c8ee81b10d1e1ee4426962d1f01078e02581e305ee386a308c48b0c210bde17b860788ee43b22efc4771a0e125a2d0c47713390bdeaa381e30122012c06a86610d0a089411f85a105ee3ac406c92df14aa10dc75f42f7844a078c04886a1009655f4a74827d21ea0bdc36190168b4308940218dc31b8a40bc975826f21ea1684ab292b50f7e462c005805d00be1f9c3d28321075242940ee8b551022177c44e887b2a46181c3144685a082122c31a94490d423f2434286c31d7d1a16245863501520a4c8ee93a50b4a4b0c7d44611852625c48ee85a52749078e34280910096078c30885b70bad1846308848b0c6a512435087b50d8638523eaccaf1c851ed630880430c6a394c23685d71cd654043d7d6cd2d09078e34281e300963742342c1e300961a1406c804b047e089452f468580861a1423b89b08d0b08940f180430122122c02586350d0a511c3d790af0e47369c13e86770c1e035c694468583c60244820848b0c6a51243508e8f0d863a5a2ebc0430d090db629585b708ee1c4410141e383c616dc23b836c83c7024402581e30bae1c8c13e90f51c211c8e2eb94e88c4f098c02180af0f7e1ee43f9884d246e110c24d45d79c3a0a4c8ee848b274a02a4021863524d616940d892c30d1e1eec3dc87f7109a527cb168e5883c70244abe80a909161a840258635044a189c2de81e3047e53a413e90f51f261ed4820874f0ce618242eb846d10761c8c09047b58f6a098c3bdc4371715078e054848b0d4218d41499541274a4774301860903c61dec93585a525863ec23bdd57d0152122c31a8fd51f5610dc3a592c3296a252cb4d46278122012c313804329d209f40e38263227224d43bd87be8f6b0bdc80c4627844a02a4021848b0c6a0a4c9d291dd0796189c23692c30a5216948c695011f3a063c13b8c5725661c1c00593570ca9189e14991dd034a550430182250086078c7d5926b03621a3c3db87bb0f7242b43d9884d143658b400494351ecd078e1128043293e17948ec8833106a4bcc005805d0fce1e943da818f03c6189c3ea9328929711b4538854124f1080e03a8293280e080c8ee492989b21652443c0df0b92296a3bdc44324951b0e6228437002e008451345a195b64baa1b6c043135d086e42687b90d1d079636190d68097012c0f2809304363ddc96f8f888437086c8e0804b1f4d086e0258f77009607941b692df03ca012c10d957d00d2124c05486351aaa3e9c23680512a9210e444392c3005a1dec266894a86db024c7c4421b809603547d9408786da3dea025c04b01220794043821b04ba506c23b83f9a6fe3dea10dc21b23823dca10dc0a904361a847b98f7908da55243bd8987095e1cfc7bd421b892618d410d8f7286db11dcb25408781263dba025c08726fe0db402192dd0095095612a80cc80970db40f280872afa012c35080690126124c31a843b29a6479403c84eb01363e34a4f88350fee1f0442790eb049e3e0c7c9872b11320c540de83e10dce1bb467e436d810e4dfc043804b03ca16841378069012643d413e91dd034a026c21d91e500f213ac0de82fb047a56041fc846d06da55222d0c5a103ca024c3f88f8a8b43021c02581e512524bac3dc884d0f6e42b42a2809321ea09f459791dd034a026c2d0924708da55242668ef892531514021809301361a3c2d0803302e214b43de846d2a9243748ff477b80a2267a043c1e50126021a025c1e5026e124c31a809104364dfc02545d7a1ea3e12025c0930b42012c92a88350fee1f0442795690ef63e2a2d0cfa91f0a3eac22ec2cb25d507962d0886b03ca127422e866516711176435937f0b4211747d3886b03ca127404d8e9312523f0222ed1c103c9073e0e788a4843702ac037846d1aa6175c96141e590d616847bb845d1f4e012c7df8e9303ca026c34781850f6e45f49bf8fc083cb21ac03785a108ba3e9c7bb85e51f7e4bbc77a88a5038a039c02686352982086c3df8f990fce063c13b814f03c9086e7bb8fa70bca3efc6aa8d57091601bc055826312e63bd4026819301ce2294a0c935f086a19cc33b84eb043511762d08f771aaa355c435848b0c6a11b4aa4957b110e12bc2ed845d148e010c7cc8047099a3bd24eec43b23c9252e03c894a933f122c21c842d144d252e2758a608baf55ec21c842d26d5168643585a1093a175c4a58983808a3a2404d9255106a1f0487586651d19252e2eb86a112961174747494b8bae21ac2d0849d08de3a3c744809b1d1a5524abd935d0086060c25785db008e)))) (q (q (ReplayFast.packedGroup 6 0x16dc357831d100d0db607380ab05d60b94163937127022e544b086568407080c8ca819f05e20db417bc02709160a4c9d2918523ba0f2c8e78d5527461d4c93581b50b460aeca58858715964f4c92782f7073a3e8a1b6c203004e067c178919509160a4c9d2918523ba0f2c03a80a9037a0bfc099836d081a0d8c203945a881b25843418656880f0d8c3be839d93c62c0a1b6cf9d06da3e6a178c29323ba122c9d283cb004e473c05486352892355417887530d9a2974acd42f180a60f2c0de897f19c207b40f486570f860aea101c02709160a4c9d2918523ba0f2c8e780930c6a51246aa92fb036246940d5823305760f94a588587159617249f581f90bb60bc4203805301ce045c535839d02f612bc735840d08ee080c9798e50840714ac10193770ab110362068e52880f3bbc0d182f7114e10921cec027239e122c31a94491aaa0a4c8ee91a504660aec1f293a5079652c42c381ab159606c42e482f103f2176c97d805301ce045c535817b095e0e7439f8267004e473c24586352892355414991dd234a08cc9d281ab05762b2c0fc85db25f6101c7d4439d873a416c206c267080d0e769bd89f50f8247c2178c29323ba122c9d283cb03624fac0498f9d1f465bec17b82f106da391a178c477092e235417842f79dde068c1b842f180a6039c08b817b23e10a2603d905884ef13dc21a41ef8e6219720f1c70306a907868c2951b06a9073603a92a309fa10d209bc4372969012e03d8fb0804f009c0258f76810f0b1c978404b804e012c70c8263010e04da0d3ceef147504de0138225008602bc3dd87b321ae002c85285db1f4e11b49344087a082012c70c80278122021c24e8027009618d409b8dff039a38940f181e11c5207bc6e981a72c0238ba0d3c1a7050221520f7c1e319a611bc35080a912e2259c29a85331c5e4d9c2c191ef1c6613546f641e388ee11ec71786011ba50786022941b12c609c42ed96cb1c4d073624e804b1bfe334c350866503c6389c6e98183039a38a41ce96cd1c5e2df405841cd80961a840f18dd3093a37fc3328e270306502c97987b70bb645f40f08e2e826f009c043849d09161a840258635026e08fc0f781cd01b209dc144881112ce233411394650f690a2635084770932213442587b9215e47c40bd82890da25b2c1788227298a233452a8ea319ce1032178cf55291e3a7a144c27103063d5213bc0390d425a149da8ce708ee1c8c75541cd807211bc4b885330a6a02a44b3957d0d4217649b38fdd04ba07347fb41ef8096021c0138137047e12740f780d904ee0a2437089828513099c3684277807218a49da8e9f08ee089c75588cd12cd07be35080a912ce55f4245846f0c6a196c5258609232104de245846f0d4218d43329449026e09dcab593ed24d21cbc38e8cf9073a17a49b385a123461304014801903de12b4213885713b109de245863528921a840f191390f6e1ee4857884d04ee0e741448da704fa19dc30485a100324d8a144c6a11d56093cb3b8eac84ef04dc35081e3093a3a8c7ac8da7291e09f413b8ff6826f1a840f18665093a122c237863507fe4fb4934872f0bb617f450c92f30b9a20ac33b90af04fa369c74181831d41009e02580d5004e0bdc0218cdb010e1a8409b8e3725d643d43dd87b9222e1fdc426896724aa524c726849b2cee397209bc04b004e035417b80870cca1f8c350804319b6177ca4981371bb624d4b898e5d2cee393209bc6651c8a04dc1448e0505e239322efc96701525a146ed45a1891611bc31a92f1254a17bc8d1439d8cca18d44b3853103c209dc01485ef0bd253fc303425581be095217bc2f70086021c24e80270d42012c332839d0bbe5b342d08477091618d4a248665093a1a8405789350f6e16ec34287af135a45f498b8de88f5f59dc70646859bb2380c1d78e428bbf122c31a9449093a259c29881e104ee00a413e94ff0bbe17bc2f4860793ca1c74b0145df8faa380a2d0c6650f5e37821cec66500865c4c92a8dcf1bae20d43e090ea85ef021c24e802708de1a8402580a92afa25c40f189670a5214d429982f7073a11dc35088831c6a4d9c2c191ef1f2637bc26ac5bb13d50e76043804b0d42078c013849d0152259c23789710a5214d429985a105ef55f43508e3d1c1243d496f827d1ca647749b381a523de264c6fb4027804e02420a0d4a12271009e30380870282012c01380d9047e0e7411288cd12ce098c11285df05ee11ec2ed84d71d810e76025823f007a0e7426a92df1d650e764b3839d119a08844a940278c0e009a2efc03d276917662379268804f098c04381410152259c013904105ee176c26b8faa8283181c35081e3028207842ed91ae85ef4aa4959427792ce00a42458635289211bc9d286770ea6182418c89e483c3259c0158029091618d4a24846f0caa1cbc38e85d913c9050624e82f70cca3e7448b87bb0f661efc3f38277093a00f411290d7288e002c760814103c2224c73e42f7ae26260a0f1c48b0c6a512423780a92a8218248c8865a810f012c0f18e0f010e078c7bc4087812200e40f1804b010e0bdc2ef80d90d0a08fc51588110d4235ec3da48119fca531475545df85ee021c01c81e30d0a012c2ef94e904fa55f4350955f0f6b1b0c7ee45df9fca0d4eb7c94e885ef021c245803903c61a8402582f70bbe2cbc426884b109e) (q (ReplayFast.packedGroup 6 0xf7210bc6c5225d04f607284eb028e338409e413b804e014c05380df14764654a9a80e7022e485c880412d83fa00bc0e48328824f41fc79892ef20b1043e32b85751635029e24586352892355401397110372029c0cf81a30156039c0299217024e045408782eb05ca0b1c5ca89770cae06841148dad25721a9438b83471215049e01380a7025a049c0bd85db25f61592096c027014e067c05581a300a6039c90b817b0372049c7cc848b0c6a51246aa92fb2e22195cacd81f903420c5411a8425025a469453580d72c7612fc28484af0d4a103438b87cf0511029e0dc813b014d06e6245829109aa1e7c8ee413b83723bbc013825900de024c10b802704b208d409d82be84b3009c17686570be207c41df88c504b10bb634188fb04660b7e161825985760a4c06b40a783723bbc0938f99091618d4a248d55004e09642f882df014e4d4417642f7858e05ca176c02701260bb216fc1b91dde049c7cc8d55004e122c1bf829305ee47749d2918506c60b7c20383ea85bf0bfc1f281bd231a03ac0bb42599aaa009c245865705be07e4884823506c60dfc15c94da8373122c31a94491aaa06e418482fb052213548ee91a505e106e601381271f32122c31a94491aaa5c442fe81b904b20db4172919d173a2e544b089f9122a24341b0891910da1df44e4891f0939096601380531aaa122c31a94490bfa045c1818079262506e60138d55091618d4a2485fd00a6049c7cc926904b2566c22a919d05e22e5426f9217006a06e4096842510e6338428781e9057d0c6e25f945c860f32d4658876d18e50afe57a8b5b16c109165928b0106c22cb2101c0532bfe0dea093c24526fe049c0cf91950406035c51d4245804e0afc2f88245024e122c10184d50c6a51241838d55014e4d441764217ad2a085a183c1bb033e465401380d7077e168215fc2450916080c26a8127033e465431a94491aaa009c9e685990636141411a8233048e035c27883070b6619c43a783eb057d1416013926908aa4f3432b86351dc207e447d86c726960aec16180d7261e13843a7850489c3122c33984270b650c6e2c280270cae122c26a80d5136a06e4341812309e204b40fc823501ae15bc1bf8a35144228e451684e106361ad4430898b2a6116660138657033e465424581bb0b3208d411980d70d061686512837f2a71166677081f911f61b1c9a582c3042e035a122c127004e122c10184d5173a067c8ca8635289235542cc85fd0bbe09142ec806f046a205432884df093a0a3401591da848b009c6aa848b0c6a512426a85fd00a626d41228b95061e13c40968ce1084a0ecc0f681f112c22ca42d089f88bbf06ec2ef45fd80a6008c01780e5048e07dc1728315051a476a2efd6c70bb3355406b88c709be060417282c3066a510a2ccc02700a6122c10184d5024e067c31a94491aaa49a4acd8657279a11545ca8599242e00d426f8315037610946d6812d19c20ecc0f485a1a6fe035c1618509249221b22ccc0e5216d137e02992170939135601384d502ae08d406b449d862a2e54275931302790dee029944327f2047c27d8303085d06ce27385b2824f049c0d981a31dde080cb158a3a85bf096426f80ea8367009c09381b30156122c31a94491aaa014c07392170452144c0138d55091618d4a2480ab024e06cc0738053242e08a40c0820303ee00949bf82de86cf12745e5837b188e0d9c62c42df81ce14f46aa848b01ae0b0c15e82df29620474b2b85878a12310a16fc53d09161d3c44282df035a49722c1c0ab01ce014c90b836d06534c4c08b422981ce566c19441b3852206cc1144329adea0682084c1090f6d07fe979906320be301c790418184662e543c540eb8c6a512400d802f01d603bc0fb81ff28ba08cc123828d0301049e10180270652068c09384df2d2a0efc17680d689bf195c12c868304664ada1dfc5f103e22314161425984b2195a093c32903463bbc0938203091618d4a248d55004e5c441bf804f046a0efa1bfc0d70ade1354516837f06ce28fc42c8a2e8653009cb63832882af0a440ab44c1865e11dc39f8497109a20b42008fa8893b0f3cb528bca865f4bcc7d54329804e02ac02980e7242e049c101848b0c6a51246aa971101ae1354194817b065e122c013820301ae135431a94491aaa4becb88804a865f0bac17289d7022a2e5418a8a7b12c207a432b81a1058604e4436895f0f121482025d313065e009c029811d2c7612bc284850f097e1a9420685990f9e012a206ca8514de0dfc1b38ac510b22a32197ca6915060dfc1b38aab10b22a22194c0e700a635541b6811f022e0c0c27d842f004a01dc12381f6824f02ac1018027024e384c03782350652068c24e82ed2d2a0cbc95b840c893b009c0278235091618d4a248d552e220efea4b81f903ee17c401782c702e6219c21d84248653009c09396c71c25055e9d283bf0575049e7ce849d0406035403e80d702ae3bbc0d18a31146e172427e85090a2a145c3b18a35146628f45d18a21093e0ca4093889d2222137a0abc48b004e080c03e80d71f3a18d4a248d552e22055c0bd84c08a275a2c4b044d585224e941df82be8983127423b8497109a1ee48f8449d8b6e3e6a212c48b0c6a51241ce82910f3d0e766d68b9523c9055e073805301e63e740ab836d023e045c2868513060628c45508a831552) (ReplayFast.packedGroup 6 0x263a178c079004e122c31a944908aa06e46aa85fd030252cc012842f05be0f7c04b83150262495a101c02700960b9c10183a108aa114418180532e22122c31a865705e217c448f921701d2263a101c04b004e0b9c245865304050bc624586352892012c01382e71a260e8c17884d505550bc6025802705ce0e8c1d083b91a2617f41ef82f103761272181c2e700a6122cad980e703265b0c1669371060633ec27d842d012e52d4433413b914e3f1a087c43b085d012e025813b0191029e245806f05aa013c91880350f0e4bc2025c48b021e01bc16a80270096029c31a80db0152256c1e5836700f20b469a882d086cf10ec08742d1891601bc16a804f014647940f5812b2bc104ee09d848b021e009c05386350fae0f9c11b9580827704ec0878027009607c4ac0413b804e043c09d806f0096067c45281eb2b0104ee08780a7123a009ca4b881502760b44350836386c63e6209dc0270276122c03782d50c6a0c541e580da85cb122c03782d5015648c404342ab834e04b6029811f0606510c03c910103ee0094438410f825a068c053810f0c6a122c3eb915b0096009c0298ccf09aa0aac26f81f70056056a155c027025a18d424580a7021e014c66784d503fe1f5ca24804b27da11542898027025a18d424580a7021e014c66784d503fe4fb422a92172b22037c3eb915b2892012c0fb811d004a0c6c0cf87d707da1d2c33c870502d244b20ffc10b034d043e096810f034507a60ff812683c30b144f9410f825a009c0538053199e043c0f480a70916009c6678635289204b4b88804b0be207820f4c10b004e0b9424586352892012c2f8971127da11544b081e91729043e08780a7004e014c667812d004e5c4402585f1091618d4a2481e18ca613c2087c10f06ce4fb422a9591014e009c029837b025a18d40f0819e821f4fb422a9591014e0dec096804b091618d4155810f077e4fb422a9591004e014c31a81e181ce05a489281e0821f009c029817b014e56540cf8167242e043c6dd89491225056e0138053091618d4a2485f12e22194c431815b12822a2c18d811c89e3021c0cf41a78036573a096c37b025a069a26fc2e50c6a122c3eb83e689ab1f4c199814c825b009c02580a700a6333c26a837b02590e76074811f0606128c46e886285573e0c1ce94b7153629cc1558a5e89ab122c31a94490be25c4416393710b05128628491e4884b1d9465a40878156021a206c40d15350dce1b98a8686db2b345118a8706da2ac2206cacd0eda2b42203c9db183a140c03c439d9f4602665678acd0ee62a6a04acf83044e384a025c0950096032204bc0790739025604c804b06f601bc04b91e50a0e02540d18eef13fd0f763c987970ea245421bfc01b2bfd045e46586a129c2342c94c8db281330dfc053837b01b601bc04c91e50916534c01382370c6a256c1e5942e821f045c0874351aa1200d20f0c48b242e05e48c281e10cf20d4414c437f804e0dec027806f06fd0f2e24583c7857e572a1dfd1852a362e721bfc43b01450dee05380de86db03f43c843618a76580a198caa90eca2ab2194ca3f157a28da176c1af16ed0b5636e8ce88513122cabe86f683ab172406f888715320aac537404b80962474025806f014e18d424581d5057e2ddc06d427787a631ca0eac04b123a009c029848b0c6a5124025806f03aa08bc11b809923ca13ac18a89cf24610756ac0804a822f09747c1410f9f323e7423b88188097045c2458635014e009cb88810f00960754175810b03d3067c15f94492cf60d440f041d5804e014c053804b0fa607f40179315021e045cb88848b03d204740ea851b0a0e47920f4c19f0c6a0afca2481e90cf20f04b3d95950d8a514a0f4c6350ea246143aa95950aea514a0eac0a7009618d424582bf2b96045606c87d303a9012e01380a7021e045c245863528925c4408a804b021607a40cf4229a25a19e20f4c2eb2dc659ea0eac1d514bd05ae03a82772545045605381170096067c013810f091618d4a2482e5022a042c1758053015605ac90b91a50cae0a643d086f32749043e182810e828f247c14c8678827b122c3388217094210d2025c02700a6045c24586352892029c06f819f0156039c90b810f0096449409e9313023904f60cf80e700a602ac90b971109160a649d291850fd6565436294548097009c0538117033e039c02980ab242e043c245863528924c4c025410f85f2090c6a6404b8916009c08b819f014e039c02980ab242e012c14c93a5027a253c0e087530e9e043a09ec1f9004d012e24586352892009c08b819f01ce014c055921702d64b0c0b480a701be5c44671881d004e29ac0cf80e701be05ecb1d84bf0d4a195c38b833100965c245604117891618d40538117057e572c4bd813c822f009c08b848b0c6a512409e958105ca0b3c5ca805303d257840a3865908aa03944bf9256827b029c06f813c829b253c1148242827b009c08b848b0c6a5124b8882cf06da04b68ca8a3a822f045c31a848b0511045e013848b0c6a51240968053022e08bc11b813b062a0b54b6c413b80de04f208bc0532bde07f401781c9022e0534986412d891618d4a2480270276014caf7812c85130afc17d8309004e029c144806f16ee25ea15fc3cb078e19e2144c05304864c540fe802f2d1a045c181887084b314242174229a13a))) (q (ReplayFast.packedGroup 6 0x1c0c114835a8513036410182e707460e6c0bd8703127606ec2a184a70b160cba0f7c02700960074af985f30bb603547c981e90c6a47544b8802b01b2080c46d88cf29661bf447b41e9804e012cb88863501564bc4144853f0a82045c163945d03dd045e16982f9060a045c12194b282b7007431a865901aa009c025801d2be6122c31a81e90e3e02246679449151e517497884ab2dae485c1538075079625841ad8399033a4c4c0ad42a78c6a0a9c48382fb1b2a051a153c0d9081a4fac33887d30476049c56041e9803a4fb206ac04b003a57cc2e480d482a34dec2ae40d5804e5c4424586352892355400e92690be2021c9f6804b112a57cc06a81e902f60a9c33c829106b605441cc82e704c1054631a848b004e49a4a248d5502a10a9e9f5893b1286055a0f4c027091618d4a248d55003a49a42ed804b112a5174af992fb054e07a4074848b0c6a51246aa802703720b7c08a824708ca13bc0ac42a781aa009c6aa848b0c6a512400e92690096054644a945d10124bc42558115891618d4a248d55004e06e40c082de81ab0074934804b2be652dc16f401d804e012c2458635003a1c7c329872b01aa0e4c12081f9123e19e419982b304850356013804b003a1cc4329872b024618d406a93eb079606e408a40d5891618d400e94490096194c38f873102a211440139711123e035408b86a5054e1394167894f0fa62c549fc842f0a120dfc25642cf88a24adc770825984b212b2153c0d5004e012c00e87310ca61cac09180df081a04ec5604123868e1ba40fc40d58c6a00742458679123e5124025872b0ca61c7c3988451004e5c4406a86611ae60a441498d55120e2e5418a86a5024613bc076842f095a142406b840d02762a645618ac715720c8c1d6867e82fb05f4440859d1e5505f613085bd124a05f428c41d582760752130ca4d11023ba2114c3c32b9507863e9894f04864274105867c824f0bc42dc85bd205100760a8845108aa009c0259711091618d4a2486570be2078416782e103da07d409383870fae00745ca80350452098415383ee85e340bc2dd902684c3122ca2483e3096e1724120869b081e148409a943b2de108a631a9449123e1c141308314824f009c025865703c207d40f681f105c20b3c2ed848b0c6a51240a8846d08a211541148127054e24ec1a3839f02f617240f483e7117d0a9e3a5875128ba2e5401a80ed0952197a11dca5f054e29ca093c2cf0916512448f867908ce049c3c9878f0a2a13fc0ff842f0782008c11d839e824f0d1c8838f93024e229c0ea4229804e195c0f081f105bd080e0f483d5149a24949778ee883c3009c02586570bb6122c31a944902a211b422a835d0406045c0f084d50fa605341d1839b05fa0cec0bd82290dfe216c06f819d224a03e453b878b085229145558a9707562aa2154ca7315360aa453f42298f1e0bc20f0c02702a2080c08b804b0cae176c2458635289211b4228835d034e037c0f087d704521d1c18d876307c21d2ca2e833f09ca24bc2568671095e14441b38565098229cc0b88a5f054f0a9c53f436781be2b3454387df14450cfe24594f08637176c2e4893b074205ec1bd83e703d108a631a848b03c21f5c10180df004e012c0d38151022e195ca248451123e08a41f08315067e07fc275850906350cfe08b83e1062a2e5406f81a70cae1e34a1584eb063712b4a2e8705069e0e24181c87f147508a606f85c90451078610180df004e012c0d38151022e195c2458635289211441d1839b033a0d2c0b4834f224a51740a3893b06062e540f084e5094212b20f0c1e125790c0e506877f067e139428684ac85ef2b345688765159d0bc688381e8858b32d4659876918e5080e013804b0cae122c31a944902a211546aa8203046606e40c08247172a03ac0768133033a517485183a107461bfc49b42038096195c245863502a211b4101923d0d360b7c1f185c9048219e415b8229958204ec5688767159d080e013804b034e122c0ab8d550cae17c42ed863528920544236971104060b7c1ef83e3096e1724162822905ee21fc1b881e8858b122ca248d55058a3074aee8520858b122ca248139084e5bc2114c19d071259ea101c0790916012c0ab8d550c6a51240ff83df05bd07fe5ca938906290546025802700a61144b88848b0c6a51240a887310e3e194cad7959d005e1a942728159897e12b20a8c48b0c6a5124025820302f6009c173805308da114422a86570bb60bc40ac8ccf02a20e243eb84d503fe52cc90b93131662142418d87050e9612720a8c04b0406056406f802700a6333c23682f10cae17c42ed817b08a20c0c1739711091618d41cd83b9129e1f4c0a681bd05fa054419d822906ce0b141df8ac08453122c31a944905ce014c08e87a100461bfc11443b98096009c173839b040605640298ccf08da0bc432b85f10bb6122c31a944902f6114422a971103fe52cc90b8025077250ac1b382c5093b0efc1bd43b985ce2cc43d0834d2625056623682f1004e012c32b85db091618d4a24820302f6115422882e700a606e46aa85fd242e060498994b305be2cc41c483df07c6143c18d84f70a121c144978671077205641dfc3bf07cf4bcc03d43bf914e4bcc82c43b981e607446078c1f18422f1c3b8899485e3012c32b82f101be2a9a1bdc0df15810d9e2e4878f097e) (q (ReplayFast.packedGroup 6 0x46448d1945d11e200a495e401d8916012c010801d00de043c013804f09165674b8884e50131008600e937f004e0074010804b2be6122c31a808901aa08d411b87d707dd0356245808901aa0ef41dd804b07b2009c00e804f00de10ec14f80a081d704ec0a8816c81ab009c00e804f2d7a029e245806f05aa10ec03c956c8113009c02580212be6172400e806f009e035411a81f103d652dc04480eb014e02a401480db11c2236c4748777027503ae38f834d073502260138d55045e08dc245808881ab009c02580212e2200742f8804f05ca009c02796bd091601bc16a843b2b0201e48f280a101461394a84935128ba055c38f8755069a4454094839a811301bc16a843b03fd01ee0d886b0805732c42128cb28043009c00e804b0042013c0378edf0ca6114424582d50c6a10ec03c81ff23ca1394a2e875513cd008600e8027003f0bec17e804f00de3b7c22a848b05aa10ec168401d803e49a4013804b0042045c00f802b003a5c44245807b0112026631a94490cae1cc42bb4089891613b460e8243059d01ee00f802700960b849fc802105fa36fc8808301022e00ac00e97110916195c398871f0d4a13b4217850918aa2aec43f819d01be28ea00fc04b003a008403d801f004d01ee0158021003a122c31a845100f61f5c04483ef0f060b22044c6350916009c0258021022e13543eb802b003a0b840d380df0112035435885a30362051a044c2e1034e52cc8aa80250b0d01ee24580270ca611442f8801d00f6139c17480270096008408b848b0c6a00740758c1d01be090c0eb80991f26022411d40eb857e1d5c2d94089983a122ca248315125e2e44338814680f7008406f804b0ca6009c17083a307360bec17e848b0c6a512408b85f100560074b8881d109ce01eca2e898f069e051c0ce8075296a4c4c2c3851501322b3456786a906d901ee06f9613033a31542848aa6805718d40158659003a00ac013804b0042007e08b80272e22122c31a9449003e03642f8863511c60482015c021003a012c01384510056310403d808907de0ef44454089866636fa03dc02101be009c025802b022e007489484512e22122c31a86570e621c7c35284ed183a16ac15f807b029a0c5469781ad01a901ee00e8451091644a4013804b0042045c01586570e625c4438f86a509da16a460e80df188202246df82e122024fe4290813d00f60aa47c94089868e101c0fc407b95822b343bb8a9a8057009c0258021022e0074894846d08a2115424586350bb602243eb84d501d630742d592490b5200ac3a981a728ba12b425780df2c26035430b829904763e4c560807b08021fdc4278f8928be3a2a075c4e7003902260108653004e012c08b801d2252114422a848b0c6a139c60e85ab0b520afc3a98d9900570b840f681f50285008600e804b004e5c4424586351aaa51240158089112a49a4a2e85f109da14e4090802900420962044c027003a3554015848b0c6a5124025971108a2022432b8d730e621c7c35284ed183a06e45ca83150b0e03b4256408988aa009c00e8d550056122c31a94490096194c0dc80eb07be2e54044968109ce161c28b8c1d062a03e43a985a328ba03b492b40f987be122c31a9449183a0c54329845109c204cc0d684ad28ba0d841c48873060503ae0dc848b0c6a51246aa802705be04540f885fd074603ac0ce402b8096007407c848b0c6a51246aa80272e2200ac4b5889524d24fb4308945d0be213b429c8121005205643d58261124d03e61f1872b240d00ae013804b003a35540dc8451091618d4a2497110056195c6b987310e3e1a942768c1d0b560c5499f8133035a035c0ac80d48057009c025801d1aaa06e422a848b0c6a5124b8885f100560f7c0448127025a1d4c35280f909da06044978671057904b6a24891f2dea164a093c027003a122c31a94490096355401583df011206e4228845501aa17f40c084e7057a594449740d590fe067451d40899aaa0adc06b96ad23b900ae0138d550372114422a848b0c6a512416f811503e607ac1238133025616aa00ec04b003a57cc2e4802a810f122c03c842d03fd00ae04380d5004e012c00e95f3091618d408b802b0cba1c7c1c9824103aa07e2015c0270096021c08b80d5003a57ccb88848b0c6a17c425b81270e3e02241c9824128921f5c26a81f70ce61a940a3802b07ee25c425190c10a41049e0258087003a07a406a95f30916049c03a85f904a9049e013804b003a57cc06a85f1096e021c08b81e9091618d406c81bb024e05f497884a5025a056c43f82e70556075619981e082b70ca42c688a7210904b625284b706ba198451b81d510fe0e1c3818a8b0259049e04380d9004e012c00e95f301aa17c425b85f30bb607a41ae81d10cc20e241c8819d01e6056c97884a503aa04ec093825700f507565638ac314de2a3456281050d5222f47c9415b91d2056c4ca88d682fb036401488df118e05f4173812c82b71eb4475408781aa009c025801d2be65c442458635112a49a49f68d55289209042f88089072a0e4c04386a50cf20adc1ce830281ab012c00e95f30b92007431a865901aa009c025801d2be607a40ad848b0c6a176c2f981ef05121c7c04485432dae12ac251860f1f26080c173811d22020752144c0270096007406a81e902b607bcaf985f30bb60a2410182e70736) (ReplayFast.packedGroup 6 0x31d496d408988da55ecb9291188057031c00e87630056167c04482410b921cd44e891c107da08fc06f840d14be0d1c0dc8094818f00742dd82550e862b043b1802b0b3e022412080df048601a406383ed04b23e42063c763018e078c1c98c4f181e03d47bf81d317620ccc088823c81eb17cc533913c818f217c483833d1265022609485bb04820ffc3b1801d01121d0c12a85c90a8a27448e084c501fa167c38e85630ae61eac6518b65018e330435680f529fa314c18e80ff096a21743d482dd06d209da07ac01d0ec6167c120846d042a31ec1bc8ad10f56470423680d702b603d40e6415b89ae123443140fd84821d8c236801d08b609043b1846d003a056c5689107056e30dc32d81ed0c722b941248c68811304a423b85bb04821d8c00e802b0b3e02244e8955903ed031e236885f12be098412780d710c6031c15d4089915616ec560808901fa078c15c8c0f1762131493d94fd189e074c8008437190903f63b18347120e313c19e84c515be326c07e8091262e3bf2044c5bb15821c1c35087630112078c15c8c0f03d22ec4a7e8c4f03a63fc4807837d11a5022604486250dae0d1c35d895f0d4a313c63986f918c20d7c7d0402b803a09042dd846d0ec600ac2e4845b0b7611dc01582bd02f907b63b181ec857f30843b28c1e82fb024421b817c857b1314350846d0dae093c28a85e90bde104c8d180370b0206b60bd94ae80571d8c12a81ad0e8200ac19b82be856724b425b85ef25b5098642f895f058509563b1825482b7056c28a8c96849f142c28a8410835b1d8c0d641ed983e07b410a41f79156126c42687b9015e4ebc0218f09262e40020d6c24f058904a62dd86410d42090423683ff0ec600741ae845b035a1d0c0fb85c90a8a1cd43ce948d098a564466185ef06920af465186b30332441c4b7838918a631a4377871511662014410812909662b8424f8501195106b6120846d0ec6007422d85bb0d4222ac0d687350f3a5234159959122f217bc8e084c511760af488382f707b20f7c15b80d704c24b5c4918799194d0af636b84ff0a2a4b5c256801b122106b6120846d0ec6007422d85c90b762b046078763057a0f7c15b8c33057e00ac1c581ac857f12dc48385ef0cad0af62dd8763058a0c1c025885f068e2ec462781d31efd0a9e141825d125639e2137c47928350906120826f1f810a2613386b884df09bc1538241003a3f4c7d58d63008a11e41448f9d0556062477c85532de50a266aa828884df0a9c6aa8241003a09ba159c73500561b5c154426f9fa63eac6b1809b08f209bc2da82a91f3a060c155c61928150aa623787350f3a564423a426f808a09bc4dd94ae854f1d8c2e480eb048200747e98fc11f923eac0228479093652bc42682a7012210ec64242a7905a0fcc7e0801d1fa611e470e917f0533152c960428988de1cd445d81970f3a195c4d986c925ad05a65f38b09192215cc0b48bcd18520dac5ee40f9899203e213bcae518d1095e059972d0f6d07de3b181f7196a0f3c2cf951d117e251415d424184823e9c3b1801d1f8a1d0c12b827703ab3e64237801d03a909de23783f3003a3f142418d571aaa1cd43ce948d042a18ac31c85db04c63ddca2e89b3032e026c8e3882b1431095e3b185c901d6007412b8fc484c355f46d7412790a6212c4488843024d096613b8fa08483090413082990b7600741448258842f123403a874308ee16ec10b425988ee25b413782588533098400e8faf05131d0c23b85bb012201d4246849b042f212c10b93ef108609f430191dd0b3610d2130c24104c202443a1846f0ec6007422d8ad101ae10ec64b426f808a126ca57884d02f620b41374261803a3ebc23b85bb003a0982137d48d2a160d22130c0451d36236424d884d105a5c1439a825984ce3e82120c5bb0ec600742e4824104af1d0c12accb52c36167c127c15b117d090623b85bb003a3ebc02282412ade52ba121c0db1581090602285bb003a093c3e4884d10d220b450c913f0bb612bc32b87071f9a3dfc2278e5f1dfa0b3404d423b84e219ba10bc48d00ea16ec241874310a6212c9f788911086180c67b8435089224a210ac45b1845075622d81d484070e041bc8778828309bc0a041f7996a586c63941f58c660a1c90f87f50cd107ce143862683df307c61181ed8eca30820f4d27b12361bd492741e3860e27bc3bb876f1981078602294de82471aec09141d584ce308a0e6cc6d19261db464b41b994e60dcc54d41ad849231820bac17302ea0e340d34181a0fa16e4841417d9926325c3b28c9482db078c5ce80ab08d1056e3af875905f61a240eb404b809644f20acc5c52c1d055e249829711f9054624786d4829b171c2a641158d460452013c01b004d051e36c8216828b053c50041438a6a274a09ec491101903b618280ec827712340e6413388de0c62096c0ab08bd04ae21e814482531adc4a34127890619aa045c0390115048602983b2822f1b0c94841158d2a0852087c641116903e6abe917281db0c3c56a40bf890e02fa074cb31023622940cf40d58a3e524450a811c813303a425f89610239022634586990e75007600e886a80d7013c11b81eb00d65782013c4a9004d012e287927a80530cc45554027825613ca010c43b1209007600e846f091618d49349449004e17c42379711091618d49f68d550e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x595421d802104ea3bc47d781f1008218b43df87b7140e1ffc44880631d1e4a8c30185ca83e309d49d741d5837203fc0168027003e2c1c0ea84771f2a026c0f4852f12ea112a0eac47703aa186a0f6d5e1014d07ae016801f1ee64bac3df97292b8d07a65528f9483ab3e54ac789c48373007c0168fa683030ebc3db914e805b2f4c0dc8e99030200b40dc81e883a700fca644181805a179c0c080908373074c016cfc317a63a4c0dc80fe804f007c0138fad17a6009c01681d51d3207a6a628e1e83ab00b4048843b04ba2fba016cfc3004f007c0ea8fa9004e00b407f41d5804e074e07f84771145058e98995b2804f007c7d38fbf17a603fc74984850a56489200fc163004e470400f802701be4b3c0ea40e98b6e3f2a013c01f1f96009c0e9801f01fe16dc028856b03d2036c12180e9249907a62db8477116e3df407281dfa8463bea0eac23f28ae297a0e9c0df028d059e01c964882c70244013411984e60dda089c007237d02560748242803f009c0488275012a04640289363023210e4951860301fe009c00f802d02261ee49758f7882271fec43e8f7925d61efc3f389e904ea088c87a85e306ee0ac4327806d8f8e188a016c4770b6e14ac59788ad109a001c914401f804e024413a8095023210e401380ff005a1364089827508ee01b4456849b008221343dc87ef0d424704072801f0b5a3cd2036c6a10b6a4704072801f01d63bdc7e693af008218b43df8a0713d21c1c9a9806d1345044e951860304ea11dc2db852b165e22b442688531096001c3dc942d0ffe210c0ea94f90c5e16548698113076e09f44cd87448233009c06f81470121044ea5a963723b9009e0138fc281d314345d3844d2a91039621c92a300de446c00f84cd212a278206ac52b0c62271c006969681471c6c4f940a1a96a4cc4272871a8133063ca4386c080d7097c5f7402781fe009c03580df04ea02640dc8e928133123403a90fb04fa284c70c406ba38201ac2578275004e03fc2668fc71aaa3efc77a852b03164ebca1987bd0b6a4374aa58707012a01b621c806f091a00b4951942b09f613acae48797199a5c82035c02704ea29cc06d806f087255242268051082e43f4217842d1dbe114c2758fbf00d63bd4ac0814f212a083c1e5801f162a3ddc08e90f52c2a4862035c43900a2105c2ed8930804f009c42082751569009e01384cd238203fc12f8fbf10823bd40e993ae804f10f402880ff13c2104c226845508a6009c06d806b14ae51240368677284e25540509425045e3c0a036c7d108ae01b2035c5db238220a4472806b03960352035c27503d214ac9138fc4804f10f4028841308a6114422a844d13c247040898069023217d42f6809901aa295ca2482db01ca19dc14a9351014608dc3c581eb00d6009c35285230e96075a072c7d104322c7c1878cfd037a03bc352874b1f8d03562ed81628133446c0a7898d045e1e2c0f881eb0132009c07280d501d2148c2e486d70f0a1dfc35289e70629058e7df8fc504be07b47ab411980d2044c21e80510826114c22a844d13c22e7c08c8a5728920b6c3ae816719fa19dc90787d1043248244bf82fd004e569c0de851d02c61e0c0ef8abf2255077e1cc836282cf01a414a93512e56028c01a9401004e148a0b1c219163e059c67e411980d210f40288413089a27842ed91c103be058c874911b029e27ec08c832d047a0c241059615053d058e0f48fc502c607b60c58ef483bf278413a8069087a176c0bd81df223608747ab89d5201107a680186cf20f9077e0bd816323923cba0b1c27526a622243e08163016507562418843108a165cae8971883a757ac3db41d181d62b02023c189008d07360289549082e113490490fc8373121412840ff9f1a03fc7e8418188762a9a07fc0ff2aba3eaa010c43b0e5a00840bec3e107b6021a0adc4d721f24a8a0a3c437154d03fe07f812981be09d4539411195b6479a07fcfc1012203fc08880db2406087474b82051fa504460888f7b238204a40758fc9087a4a8c0948fd30c5a16d413a802d09ca55f43508ee31f3a051c4f085db0bda43e47ab871b05061c4a0a3c02d09d655f426684fb09f23be4b9080410316578450f87072b9104a613a91c1087a04a4a72908d115a2c6402085db14123cca094c2750252126c456884d000e3f4c3dc89cb2e2e230a094c4791fa504463678fd281ff3f0402891c1012201bc21e86a100f2122c8f2842d09ca03fc06d8569249a3c0c5d3850709f6090caa489e101d6114c906874b0fae1e5207fcfc101221a8400f80ff1ef5007e037843d23ca13ac272848b085a007c26584fb220a5c841e595e0803f10f4245842d00f255244f08453003e0f2c0ff40ff9f8210f402891c10122122ca69806f23ca13ac272842d117201e435081d10bba0f2c053808726a20cec19980ff0d4243d445b827d0b6a03ac33c943b028e1e5a07fc443277503f6b1787e903bd03d62e39476818f18b414284870e12081430e8666812b036c539402b8ec6025401580f50e6a031c3a181d481eb00743b180fd0e8603d207ec02b018f00747e240958482355400e80c70e8603f412a80ff0db2025207fc76319861dd43b88c7b0566330207ec0c70e861d8c00e80f581d60952063c2411aaa00ac00e8dbd018e02540c040c78482007432b8c0f0be604ba04ac4c508da) (q (ReplayFast.packedGroup 6 0x324710960b046211e4a118dea846301d4abe87d9025a086e9af823083e738840f982c52aaa086a162ce132ac637aa10dce1f2c1615140f981a31dde1234abe846d086e52d427281e5082213d459a41f3aaaa0b147098e1d031e4a040039196819303240ea80d71c3e09ac53941b9965e21343dc81b883ab007471040c99aaa03243408dd0819303ccb0585450192545447f82bd03aa4c5c0f941d5aa2a378c10d8e6c8193582c06481d503e710dc0f941d5ac1610dc98c84cd059a07520f9c47905ca07cc89e942303ce37e20f9c2df03e60b9623c94231b990b7e23c94231bd9075616f8de303aa374a16fc47903ce0b7671882db8c660c7a10dc4790b6e2cbc10d884b000e0ed4a1c8e0a8437086c24d42d380b23112168cb2f049f212c857828720ea44da064c24f01ae1514064424f849e0b1698b8e1e857b11e44618007295d093e81c81e71bad077e21681e480ef05ac03b82bd0122093c16285492aaa19842a281df10fe0b2416880e91fa10b4601c82cf88f252ba164c437296a13ac9519555091a02a416484372546477414582c683bf355421b94b509ca5554246957d0a8a077c2de85b7114e3f440f28c4083bf355423c80a92afa123421b94b509ca0b3c23c81de859f11b40f28411095e498c24d92c30cba21342948556858b133421b92a30cc2015420b94b509d6555416882cf05890b4698b95550cc24d047e8803905961a3a167c2cf037a0c2493942cf886e123403a866129aa04b2162c60323ba09f4b4c9638849f15141628eef049d0b260de83090c2626a4b4e92c283cb11b42f781e4858f11b493989a90cb10b1621b94b509d64a8caaa866100aa133420b85cd058a4d040de83090c250b1621b92a30cc2015426684170b9a500c8ee416d86aa1c040b6424988f2092475042bd8a92024423c93651d32126498b884d088a39da079c46d086e03ca0f2d2d714e101de0b5807703ca024415e955501163f4a15ecfd72aaa4c5c7e98c071df907960b5807703ca02446aa955500720a4c8ee81a5057a1a3c04d87b9059614b44c9884d1df210c49b042bd886e01e4aaa803905264774abe91a5057a4e647bd863104d63b8c5038f9d0e0e0f7cad642bd886e52d426c829323ba069408bc711022d0796048801d2afa079416595551fa1079601c854523e2504c3478efb03ca1f64b8541e585e644e208bc4770b6e434a03bc07702d503ce244842d022d026613d8098811711dc6ad40779aaa035c15e82b300b601dc7eb8091086e4c5c89e8efd1efe3324a094077803a00e46b58d651ad2024402d88ab0a8a10dc0798efb011601dc1fd8b2f03ca026c4268f7d0fb21ee4b8591f080ef10dc02a84cd082e2a7403c8d6b1fa231142739613004601dc54f849f05e6136c8aa920d10ca1374375875311820e943a48aac81e700e4048805b08f61514079818b2846301c8588a310b6a3f440d28c1303390af6048826b01ae10dc53442b98e7e3a5a159ce99053f007474d416b82d6385212cc043299e52fa124c2631a8105ae0b582490c3244e41318f72849309247b993991f5905ae0b58e1504b209de23c8f9504d3099c6a042599f5e007436f91390f7e27a400e8f951f5a1c3c889416b84b235540b5416385da058a0b5c16b1c2a3a3c1348273a6ca3eba134ce8f08f6385400e8d5b1f5905ae70a82690122123403a86610072014c9ef884d0f721a3c1668a7b0bf605aa134c03901223ebc00e82931f5a09ac8dc87b9109a1a747d883e305764e8c7d584771a81096612c826904e611e42a283d51f5a3bc404d819d04d64ebc296890f139909ce1398ef101223ebc04d8075052614b4a51899284e709642a283d51f5a0674135856e84d3096413484791f5a356c70a426984b23eb470a8faf1de209ac9d787b9109a1a747d8945f165e3a3c8a68faa84c309ac31442598a8a09245218e15049f18648f84249803a3eba121d16d020507462e481d0846f14f4b12422f8c9e192c2ed844922a6105a10ad1ed0f6e46d2105c18f04e202c43df87bd13d243740c7962f28122662023c041008d081623c8eb4814311dc05041278b76049a0ffcd471e5103f613982d90446178c07e41f784e2462405841f184e201040c490f0824f049c24d41eb8e7a4ef439b41cd830a057c0018900828f10bca6a835081ff11ac91f94a4804f009c3df40e588c6056488240a188f63b6a010c01f00423e3a008c2690021025603789dc805b163c8f6402181fe00b4010801f1f26025406f809101421cb407a85c703d611ac262843726c6135c99391ab002e1d8422c90ff085e4824275943b0f2e0f840aa40a1828e3e147c580450251025607f801f1f2600840168d55012a02440f891c102e202847c5847728463bb2050c43b296a13ac951957d2466133413f958101ca114c4f0820f039a42540508899047a06f41f086ed23b907c65e98f848227234c3218112812b036c04881eb00a247049268171012907ae23b96531f09075698588d527c506e63188113237104a62f08d80805b007c7c44021803e03fc7c18021005a1fc406f826914e5031e36d8432805b3e247c1802d1f15008600f80ff00423e22016c26b0a5616dc04c402188ee594a00fc01f005a3eb40108128804f2244063402183d606e407f802d004e007c01081d480c755f46cd40218d4211dc7d88d450122) (ReplayFast.packedGroup 6 0x3464a058053017904362c48f7e81e703eca81407788f2006401f83f327be2134a0787b928160a649b28e94806f20bc00cc019006e38d403b8e3b115638dc079801d1c7e18c49dd811281e7006401b810d115638dc71a807701e638ea086c019006e38d403b8e3b115638dc086810f02274b3c712410f806e006400e91471c7d043600c8037115638dc71a80771c7639049678019006e375423d82db1c4900de00c80371f09022e0ef8146806f00dc00c808b021a044c502810f092600740548d551156362c81191cb0bda468c13582771a81044e00c803701160434087801d11563f7c9cc9022821f4b3c00e810f1fce08fc8c782250ef5043e967810f22721efc4f495551a82110c23b832b0c9104360458019021a04e445590250a92044a09cc08b259e04360458037003203cc45590250c3e3f7a079c13929d1022e00c807701e60074818810d011640ba079c01900ee22ac81080f3035a5bac81841ad803201dc2a49032821b006403b88ab2042555401b40f3803201dc8198479007204349da4037803200dc0798e8b003a22ac1309023259e0074aa38fe682274a4c8114037803201dc758847b006e00746ad9030806f01dc00c8eb126ca40ca00cc1131c2a024408980771c360064967801d1c3e451c70740199aaa01dc0898e1b003200dc6e880a9091a55f40e0403788d610dc26284d72c0246ac6e892a3296a4254275813924e617348ee82fd06124d3c0de85372aea4c9c1f582ba8033355408980771c3611ec124843726c6131426b91ab002e006401b8761018e0aa417885ef0bd24d9c2da89590e3a06b452742a985ba39ca124c11303ce388211cc28710a905a6acc80ba82b700747e54113822605a46aa80770492024400e8fad02b6022c7d5415b8526477403a88ab00c602a427395cd0362307499f84e728d630747d4815b26e61d4c11c892123e21ee4426843084731704b099313233d05a6089824900ee35540488293092602a400e80752afa10dc8ee90ff266208e417682a91f9611ac26284d7235614dc9a7920927ea021499385812aea19b40bd8fd91f3e3d8452082bf02d10aa600e84372662124c05482bd08d6131426b91ab0a6e176c9a793f50b0218ac0bd826b13da47c211cc437296a13ac26c829323ba0694249807521fe555400e81bd05f60aa47e584c509ae474c8d581552412149c2da8fd101363bec23b823885530af426b85db05510af6aaa808b1f9109de01c826b2372450c3dc8707109a2a0404242498226092400e8fad04c23a3a124c11300ee024413b801d086e135c8d585db04923a64154c26b22721efc4f493e11a810926130824884ef3a5400e86ab0c51092602d801d0afe0bcc959411380ee355408982491f5202447d788ab00c60af41398277055211e47d58fb1042e1262154c5c7055109ce237848d04e50af601c91f71f5909ce0548531109211a431b85c109ce23c461e894c8493044c1398e8e82b717045bd4113812203cc05480771aaa1234abe811302b655540e0803908d609248e99363086e135c262813900ae4a8ca5a92090b9a477493984eb269e0bf4184969f037a149caba85b5295a52ba124c479212507069b1843709ae13143b085ef2e45056e08992cf02b6190417984d70bb607020add3991efd04e621b815a82273554089957d1f9612340548437254652d4272816b25860b244a5860d058d044eaaa94e51ab503ce03b811301e604e417282bd1156092215ec2e5007222ac15e42e58a62170489d817b2e1e47c2079c11300ee355417282e92c0203cc76a42e980ee044cb0082e51aaa4d94079908e85cb0b94b00803923ee3b5a172d60103ce3f32089c11301210af68fb8ecc84933b3476592930c3e3a9209cc8ab1d924d94839411380ee355409c81128383429c89c41398142356a063c6dd018d044e050811304920af423584c523a64d8c21b84d70036005c3b0813905ca16d40e0817b236107061d8873323a259ca09cc537032e55d40b993c507860704189813929ea173421942bda11e4d9476a4249814211b41248735098a4d8c21b84d7002e00dc3b085ef0bd20bc417485b5035909260508039086e44f49da824926ca3f32124c2631d51044e05081131f3e0924050936300ae3d846a04249a11e3b5401c8aa28227028401c8113098a474c9b1843709ae49ec3b082f10b6a52bc6a08f01057a55640c482488227028421b913d007215c408942f18bd217bc262846d07624f949b342e98b02293c16a91a285cb00e4a57849b1102212c8578ee71e72523c73f42df930a539a162c4d32bbd0af601c88d926ca5562089ceb92a8e3fb203bc077022638420f9c5db1005044e048811300ee3e12089c0770a8a044c1029555003a037c0f94231a41a203a10dd63f0869081606f84372c8107ce010876303a105ae236863924c626fa089c07702263a2c00e82611f1d044e74593651f21032623d820480ef01dc048409980aa105a03bc16b00ee07cc0649555013200742a288ff2c16387c04d8e1d08ee0b2ca578113244102660648075052642640d880991c3a301c6f5409980ea0a4c84c81b1003a55f409680990fb2086a04cc54501321124724852b1dc639b204cd60b1c26026470f41f382d601dc0f980c91c4255542a282c90a8a23fca8a960b057a387a0f9cd5502d601dc06481f32aaa))) (q (ReplayFast.packedGroup 6 0x7c70f4037803e075400f803f002a006415280d9003a37441428036807f007c70f801d002a0064084801d002a006449f8e56803f037400f803f002a006415280d901e64b3c08940f3802a006400f80dd007e531476a803925561eec3dc87b3109a2cbc74282d31db1037601f96eb003e00fc21b801500320a9411f822701b9007e07c803f002a006415280df0226015c9b18015003203e415280df01e607443b1801e82270a948c782270d4d0426152820481f3005400c82a5007e0074102408b886e52d4272931708da01d424680a901161052079d555007f005400c80c9007e47cc7618281021244e201fc0150032032400e82a501b20fa401bc29d04ba2992013c5b71f55005600a80370ba2009a00ac01501f1009e01b80f3002a0a945e98dd0802b00fc00a86cb002a557400a82a501e62f4c01382b281f303cc70f402781e600dc1528bd301f201140898c7d004e3742089c0f3006e0a945e980f91a8e378a07cc4792c960052079c0f3003a03e4710410f84b618cc0ad40fb87a607c207cc93f006d03ce0488015019224fc12e803f2d0a0a7a064c015054a0d4a01bc0f9002a006407d8036813b027480940378032005401b80f307e6007470d8e211c3a58c4064403781f2005400c803701f703cc39a801d013a21349ef8e20806f03e400a801901e600dc70d80fb0a7a5264b6181a5003a388411c8dd0806f007401b40fba53237aa01bc8ff006d03e607c80150032007470f96af115103e600a80191c425abc13740f3a376387a064d60b165e39bc24b40378556388200ac019006e00545e98f8f24b63a2a00ac015003200dc06483ff04823e4a00ac019006e0074064808d002a1fe42ed803f281e12bcb7f40c9803a00dc7c8803701924d9474540c98122005400e8d5501e5005601b801500323e2c01f80c9003a3e3c0948f8c819305c404684971f2216bc7c64015806e037c00c80151f1502de019940a802b00545e98f8f04c23a2a00ad299007e007400a80b70b6a03247c88091059e01d4b5d8032816f4a6407c80b70193032424b8d3b1d16212c427805b2e660dd205bc03f1f2202dc04840f9a53200fc0488f911a7611e405b8e8b1372502c2a8940e816f139c30b8138811b11e423b903480931ca48c385c70cb6564459985790b9e292201bc08d006e00646aa8049012203e400e803f016e3f4c23b93b50ff2099c2ed948d1f4102de07c80fb2afa00fc23c810f27be213410b93b504ce02dc04e410f807e043c43c809b0bb61254a65410f88f23f54297811281f70074087872907fa16d443a849681f3024400e80f3aafa09ca024c08d006e00646aa80fb012200fcabe8075091a20bc07980f91fa23bec23b80491fae0a4c8e791dd034a5cec04d81ab083e05742a98d7282bb3f4423b82691f3d012623b803f27be503c10b884d095e3f643dc804928163e7cadd888081f320bc079803f1fa211dc26480f9013614bc0898fd7052647740d2815d2d6a58640ca8835027e31c20aec09b194a4c243ed816082270fcc85593de81f7023401b80191aaa03ec04888ab016a1a7c0b183ff02ba06b44178efb1fae044c04d86192ce906b603a84910526473cadf91dd0d9a58240d88d7305c20f7c44b85cd290a1a24b5f415d812220bc7cf94ad2816099c3df87b70fe642b42e084e71422185c0d2809b194a05720b1c0912746058c264819482c759bc04893a3115602d434f809b00a600fc4178f9f261232bc979827d0bb64774acd86d3267d044e0d88a1081f70064079c82f20823df2046c0370032044c07b801d0142023474d80f71d2e0074050803f10f24f7c2ed884d10a6506c3dc88472816461c04e87350aaa3a747468743040502de39a8f9c811b005400e803f28e647a405b81a5080610142ed918702c60b7c8a2808d1fb63bf40798374811b51cc9ef884d03a606fc3dc940b01f602320b1c01d26ca3f4a0adc52f283d044e01b801901ee00740898e9b08de14c49ef884d0b82223a089c47b28e647a40d28a110121043e23c84771fa5043600e8e98817b265c7444077845a1b4a01bc0191aaa00dc03b80bd003a03dc417809100ea55f494c803f07fe3bec7e88d8105965ca4a05868f239e058cb8540bd8122355400c803700ee007407b8493052620bc01f83ff2afa4774b0481a50362183cb72868f267e4bcc3db90ad0bb6026cb9492151ae6329203bc82f02b500de03b8037003200fc6aa810d2532043c0898efd012202f40d6817b2ade3f4c8208b2f1efe4e2c42641ada8161ee44268b2f1fa502f624892991dfa58242fd81ad293202f20d6d2991dfa00fc34787bb0fee10142ed81ad2b5e527c7bf41ad807e1a3c3db90ad0f7e1fccab781ad01363e841a28267228106b6a38868e827318643474113807e11e41f993df109a1ee4416940b0532100a05ed56f00ca02f2087cfd7021a4a6401f84791df64f7c4cb884d1efa503c3dc84af28161a3c166970a821b3f2c7e68091021e11e401f8fc927be21e410b941b0bb63f3c133810c821f1234b0485fb0226043c9d181f9256e07ec029813910fe0aaa09cc1b10e9a195c1cb80bc822700fc6d5410f8c3e3de2086cc411f3502f60d8823723ba4a7c32b4077806e006403b8fcd05664a646b6847b28e6043423d803f0932258ca0781d3037e21342ed84af043a04fc19287b9256e) (q (ReplayFast.packedGroup 6 0x10ec06d80a6804f020c01f806d002a08d405a809100de10ec987814f004e011400e88790556176c777952103f2310404ec5fb068e2e82041c06d002a08d405a809100de10ec987814f004e011443c809d286d009e00a809100de01b423d80b5007e1a840038d49050e4dfc21d8fab261e020c0a78fb11de224247d48007004e508a04ec03f013a1cbc39a934a8193176cb3240a7850e0a7453e40a188de0122036c0a12e2601b2050c03f003a3dfc036804508f6001c00a940f055612bc0bd80a1156e26248db8eea814300fc00e8f7f0556011443c85db002a52347b881890306239c775406d88f600fc00e80071f5e0b6c7b94063ac663e2a01fc01500da018c01f8cd904ba17ac74c406d802a018c66c80f700d9020e093801480db00fc7c74063807e001c7d6403fa376001c04180a1002a01b40278007010602449bf8fab08ee00fc04680690876123421784eb09b222ac03186a104ea07b45bb822905da06e40d2809b1f5214bc8f580cb1de23ec407a8f9503d232dc4b2844a80db020c00380151ee64bac3df87a50fce1ffc4f48091087600fc0468069091a43fc30182752e52193c87a8223023201b415840a1927e3eba046c0071d1d020e00380150106024c7c24083800e00fc747405f800e00547c280931d1d00fe2e8847b2ca6022492d8015007e08d4027809100de355423d80b5000e028402f808b09160b547d5843b014e5604135930f00f20c2c7788041275e26443df87b91f6227a442688850105022e0038fae80bf198402f4089800e3e1201fc47b2ca600fc00383f12e52305a02fc00703ce3eba01fc00723e5006607287270f25001e0488019007e005421c933100d2031c0458545003a0284003805f0d4209747e8847701d22cbc22e9423109a3df477d87b929f248847cf89f70135001e003805f0112006201fc05f007e043400c408b811a017e00a86a100320144048843900de479406384d901160284064827500be036410580dd022e069427595cb03d90376054806f0872031c8f280511f3a13ac0f68b7705da069404d852d02be22c40708ef9006a0b9c17a40d98032005404580a10122017c06482750d42470424590fd0c1201bc21c91e509b2031c0288fc909d613940f68b7704520bb41de81a5013647ac2978ef70196053c26681451f9e04840cf810b2cc5032600380a10192005400391c11f1503260dc8f8c814300549bf80908117005404891c1007e022c74a403f800e00540488019007e11ec05a801d01b647047e5937f123a3f4477d80e92845022600e8f8e807f11ec05a8015000e1a8400c8051012210e4037848b23ca031c87e8609007e028406d930f240604c4af080890a8a4dfc2728ba70a0e07443a883db2a1d02268e08088814302d400a8007012209ac06d806f087247044a88eef034628a2044c2511f1500fe00c8015000e036c2b440078032007400a8093007e3a6400a8093012210e403780c9261e08d400c80c700f211ec050803f1aaa007406c80891fb216f4a11849b1df621343ec87b901361a3c003824c81b3006400e803f002a024405085451f3e5c2c13380b10f7221349bf8b2f1fa1032600a8091003202842a2803f003a3df49bf8fd101d2175a050c03f011b006400e801523823f2a044c01504965a8a01fc0150126024401f8089011706e49bf8e96811300fc00a8093011500fe00a8093012201bc21c801923ca017c9878089046a11ec0638d5500a218c4135803709ca00fc14883d90462176c3aa834d0c920f344f4941680bf0054048805f0c6206e49dd83f8811302240488015291206e4b8f40838936444c2da80828117470474a4089802a024421c805f046a4704ac082a081071c1c1ee405f802a47048a38f78806f13ac89380a6803f04ac3744019802a470404880370d42005402880190112022c06d4019806e006400f8fd11f1e3f5c074805e80d7088c230405f92724c2a02ed5af212a52ca01bc01501260064050801f00ba3f2c74a8fcd251600da02ec019002a024c00f805f05663f5c7e9928b0b6e017202fc01501260064050805f00d6005488c84af0d4210e403780c71d2e0ae441281852cda39dc041809a80d7005494582d100d5020e9de84c280d70b6c7bd405f802a024c00c80a1003e3a647e880e9049e126a02ec5d71efd00de16d8f78803f007c7e6801f006e079c74a401f8032007c01b801900ba16dc0f38e9680bb09ac00a806f08722c642ed91d727aa113425795a5085d00fe0378439245d00de01b8015012600640468f91002a024c0b8849b0c82008410b8f8c806f24fc00c8fcd127e007e0dc8fd280334dfc00ac015003e006470a401f803222ac0358e168033007c00a8019054a22ac01f805d04ea089c6a094c514264acc23980371d75017601f80150032007c13a803923ce1efc3dd87f30f660324113918b1a8253140888a131d0a020c190913519da33ac1d4800b00ba017c18b877510460d941eb403f802a0064455801f0c8201ac01f82750072479c3dd87b90f66089c8c58d41298a044474280d9010644d46788cef00ba0d74190877501b900fe00a8019003e0a9411382751a82284c01f92b281e714e40ac40dd803e005400c825f044e1ec43fd8e85055a1064158406b803e005400c843700d503660b28166807f11cc01bc27d00b2070a00fc091006e) (ReplayFast.packedGroup 6 0xe4154408d8a8a067c0f381bf04f615ba00cc5c50e9e0f8c00c803784021b8a016c43d00a202ac41c84130cc64da2006c0b7006e026c006818501ea470414c808a801b00dc1148127001a026c242801d0399003601b8229016a06ec093800d016e03d48e080d7005900de00e81591aaa05c405b800d099a015405a80e7029203d4046808b006e05ec0e18f15023e06fc09f82e700c609e43484037816a02dc006801d02b205c46aa8055099a052407a808d011600e4093852b090a255c05681a50f7e1edc3de89e921ba00dc0df870f04f602544208437045d025605a80b7001a00740ac81711aaa0154266814901ea02340458127090a14ac01c80f6806f5b0c01b845126c22102046c0e7029e3c540bd84cd13c2176c9198453089a470421e814f00aa039c13f811d037e0ad432695810b6a03ac1d386e714ae5102016c485144a00b400e8199037e02340b180e90072099c148408d890a06044ab80dc805b255c046400d803a02dc006810d0116049c0ac80411872026c01681d3031603d423584c52aea07a438388c8805b049c0868041016a003401680f501ae00740ac852b090a07a44688214806f00740ac83f523d900b6093800d011600740ac810d008202d405687b7106e016c24290b11872026c06b80b7006e025421b884128220fd40164095837e1314235810d2356104403192cd05b22a0a01bc01d032e07a42b7400d803a0434093800d0452026c0f491ea801b043405b91c101ea062c00e81590082049c21e805128261efc3db87bd13d24374b9b80f904be210400681bf04f61c3c117400d812a13ac05b843d00f242bc8e080f50a5600740ac84851aaa05c402881e90c62035410a90ef002a003413e8037110a02e41a5875102d1097e093801d02b214ac24280f787ea085205bc117016e097c00e8163016a03dc14f814484bf02dc0e7d32f011502de08b80b7024105f60be825e824300740ac40b7856602dc090891d016a036a090c641016e10ec03c88b900de0accac0937f046a0fc42f081cf016a06ec114826b16e502de08b8841003a0ae405b82bd051102de159801d057202dc00e82b3058e04820a4d31102921bc2144cf8f253a0a2205bc159016e06fc0e192f4816f053c16495b310a202da163d58f008a120403382c92caa079c163940b091e14c42e096c88593226caae8082840313a4100403384ba00ca05bc04518fa02da090c12102890b1e11481e721610b161f9921a84130cb410442b3803a0aca146c275113d08063a7848f0cf2247c14688850dce080215fc63104d626aa15ed55d00290ae605a80f68567043408b815900824cd2158c70f04f6085c50f87bd0892437436042ab940a1dac35242a98c6209ac50342a58c6209ac3858a068543273489c429faad2016c11392b0853b47b490e41cd83d2073214cc09b007200740ac81270302121461c8985037e04345ed924109a6089409f948300c50a461d7927c8513385470f955d1c210a16055853708d10a061ab846884ef1fec156412182424b440af42658bc60994b134169834a0f32000c487050e2d341358005000205a2139c1bf03a6522a137c97d037d09a629f854128ba4f32130c5e3007a089433d425fad0e028a12dc493130107d624381f48307060c144402b8b0a00aa128c47f2b51045634d8114849f11ac16240ed85fa03b2126c53f1891092e268886e849311b4538423989221b32116c0570acd08a64c28126843f351c08b421784f602ca102c3c5046d080e18786132889009e01385aa800f001c53641f1800e087a0f4c007134d079e0038b38825f001c09741d5800e1e6a0e9c0072b41070e00395968383001c84341bf800e3e620dcc0071f8906b60038dc0832b001c6de4189800e36da0b8c0071aad059e00385be82c7001c7314161800e401a0afc00720d50576003908082b7001c8444159800e3f0a0a2c007205504e6003902c8257001c83d4129800e41e2093c0071f81048600390548233001c8224117800e3e9a089c0071e5904460038f2e821b001c77a410b800e415a084c007211503e60038fc681eb001c7df40e9800e3daa072c0071eb503760038e0681b3001c83640cb800e41a2063c0071e4502f60038ffc814f001c833409d800e407a048c00720dd02360038e608117001c70c4089800e4012041c0071fc101b6003900a80c7001c7bb405f800e400a024c007201100fe0038e92804f15b42d440159f12001e0138015000e024c0248015007e00740488f9104ba506c23b937f1fa50126013808a800f009c003829f007d009e49f8015004e024c01f801d00920fcc022809126fe10ec951805f10f2176c40089a925a6018c7c6405f802a01240138093132e3dba024c015004e024c044402788f20124b2580268093001c745801500da017c024809108760114003803f10f20aac2ed966d1882020a036c0070092017c0488e8b002a01bc21d80c7008a00fc35089091b56020a024c04900bf001c02f4049800e02f2013c08d000f0124013847b007e0074003825d28363eba024c02700da00fc00e801501224dfc21d809d014e08d402495811dfa4a647e640a7807e00747c84049807e11bc022802700da11ec350801d0092020c7ed936c813b009c045c03f003a022a041c03f002a08d400e9521013a07e2013c03f003a02d401380150122)))) (q (q (ReplayFast.packedGroup 6 0x49a002c01f007e010c0018059003e00fc02180030b8e11bc61e8c3b136e050c0bd800500b606e2002c0030a66118c12e801f007e256c00281bf022e06e404d812707e60a0c241810e800b5b2ca2e86dd06260c3436c8189037a2dba001c003003e03d400281c7001e4a241c1810a801f22840e180bb2b7a06fa002c03f01260052001c03f0126005407a801f000606fc0dc8081000a045c022800f0f6e5cb4093400f84ba02cc04a80ba800b097400f803f03624dfca4c853d017607c449587bf0f7622343f987cd27ee0d040bc800504a20462002c25d218e0714007800526fe006c12880bc8037006c12e80a50962090c4b940818372007c07a825d1142020408b8127008a095a040c8a104ba007c9bf8117013621040228080814b094406340038372029400180f4814b0d7407a803f012601a405a8127092206c440b853d046e0f04ae9918502da45bc10889a50b66029445284fd0346061c7f940b5822e0fcc0f0408f803a010e66c8116803f10f400f40318d1a270417580f0803f02dc01f80b50926010c93d801f23823584028809300d2104c20b84530bea17b4a2492cb14ae00c4af090991266054c05f81d7011e076c28e40bf8ec61e0401040319ac201a414b82952bc200c205bc0b50086007caa48453016d02ee0c5810c816f00fcabe84931ac201441e381ec816b010c93d91c1007e0144049806913c210f4209844d037202d4aaa90ff004249cc84a8763061224cca0285c90ebe43040f140b5807e024c8e0843d008601444f085db01ea005493d80b502be020e4958082816b09d41058f57037e22840c582cd0219010e02889e1087a2444031803f0126463c2ed803f0126010c05787bf13d207cc9718144814b114422689c30b25007e00f830f05fe00fc0498069029608f4499401f807e35840348093015249ec21e814b1266029428f8523003e1d8c2e28020814b04c409a831306160bfc02884170f16510204ec881021900fe000803e81072234128406f819e0a4c84f94db0bfe359a033c31306020554177404d878a4ffa006c53b0df611a2004c62d19ed0006004810d001a00040454033891206ca000c00101aa08340319325040e045a006c00d0372040c0268033046a0024ac0810c809b2104033806f009a121c004810d0136053c14395b3037e070c1339283017501be019823501ee5604037852d10824e5c9e8406f81ea013607b806f2caa09bc026406fa382037408b404da382045a019c0a50066013405a80db123a0ffc05b808300ce01ba041c0bd01b25b3c04e406f87fe02dc03780bf25be0122037c13924a2020a019c0b5006601bc21d925f014b013400480a51dd900ce019804d07fe02dc00480d725a207fa06bc3ff016e002478789691e1900ce02680331a8e4b4406b4033806601341ff80b71f223e0c4be804c8067053c02695b305ce586401984af15765bb408d4033a89a00cc3e740a59a8e0ffc05b80f2809b045c05a80db001204340a7804d039648cc874843d099a115401180a50412047207bc009021903ce0048efc81af00347dd40bf84ba2872055c13325ad016629b8c3a8013035400480d7043d002600681b9002a03dc05f80590012019c420810301ae045c1f980f301164dfc093863316a2026c21d80b5046a4c3cac18159023e03d40c580aa817f03dc06b811707e603cc0458487016a25a4420806f08764dfc09382870c662d4404d80bf00c64c3cac180bb02b21f2c16280f5023f3ffc28688ba817f0a1c1f9848704c634ac0e380bf0b2207d2081c25900c503de0df80d712fa045a079c0f301ae045a079c00d040e06e206ec32700c5035e06b800101ba08ac04540dd81aa035c04580632382533407a40d781ae1f143dc941301ea035c3e287ef00020034262927b0372487c03140d7801a478c0dc40d5801a06e2064c437108100060008158817312f43234001801a00040dc40aba8161eec3e6804109624bbc06481028147070404f815e812b0b34031408d8372027c42040818a5a02cc3e0836e80ff1244b0b405ba512018a001c1b90006026a01ec0a912f100b6113802d000a2a42016c283044e0ab454887fd0017002c405400385062bec0018cae8033088401e87b30fca4524040401384ba00e4241852b258e4aac0099286801b003400c801d02b20054146808a801b00349bf8841003200740ac88270029006600c809b016e003401680f50a5a06140b8801d02b2355405a805b0116023401c807f108210dc9168609054a03e42e280f307c6028a03fc3f50902085202dc0190136003401680f50a5a061400e937f10820fd4240803782b207a414e402d816e003400e8159091e47042e085312c02022c42080392d9246e200cc0b7001a025407a801d02b200b404580390032210427386e3006d006605b800d005a022c01c805b016a025407a853d003a056400c81bf031e09ec387821712ba15bc3df87bb034a068caca881f0f66015426680e706820e1416b811d027e01fa00cc0b7001a00b404580391aaa025407a801d02b205c400c8037854a03e2016c0b7001a355404a80f5003a05640b88051087a00b4229803701f21c2c05581bf031e09ec05887bf0f7a27a486e822e815702dc0068d5502e200b4229803701f2025407a801d02b209fc15f810c812b00740ac91c108d613149ac808b0e0e) (q (ReplayFast.packedGroup 6 0x13409d860929ea00a42c0846b009100a601f85092da100260198009026a14dc0248023807e02a4246936309ae4fd402b863e801300fc00480a50066065c01e800b28d214dc6aa846f1ffe1cd445d89b3246a142428584c7296a4b5c07f8285018a00a2004c03f024a00fc01981972216008c06680d3056e002c01e85372b5624ec0048079220e04a203cc0a9007e01340cb910b0046029485180ef0a6e35542a7873529ea02f431f85d315cd002601f8033009a065c885802301a609f485180e1001600f429b95ab12760d04049808b068e13fc2858515034e22eca5a800904d6028a026c537032e44ec7ff804980ca045a01ec03f001612440d885c1009a452a019c03f1aaa012403c8491036214f405280330466428c011801700e205e41a5803c806700fc29e81b1001600cc1e280b702f2008c0d388172a560b8414591312d8100ce01f80910a7a06c424889a5006616cc07f84ff013e01ec883409f807e06c404f8109034e0e1c8834109807e14f40d8800b27fe05e40d38c91220d024601f80a50a7a06c4248800b1aaa02442d984e9013e091c05ec175071e0e5c0d38178813f00fc14783d906960f32048c03f0a7a06c41e2810b221d022601f84912c1200cc1e491dc80f3002c2e480eb00f2002c07c812703721d0c65a4079807e002ca8e946923ba0232024c0f5007e002c02481b10a7a01e4044828f051604d403a803329764de2044c03f0a7a06c4248800b23ba205c07f802302f205cc03d83c5071e20fc4d284ff0b6501e601f812f013e023a024c04904c6018a024c127001614ac09a85c901d601e4024806280f300fc00580eb2afa12346aa8093011601e408b8437026e11b498c84e50176077c0b5939d0239012601f8093011604a412a874327660702004c03901220fd40308049017a042400488af01110426457806c817b058431981c70f46094a004c74300122e14654888d0b1e20c2048c0d90122032c0af80bd00121fd4aeb40498382012409788ae81ff00fc00580ff021104a600580f8824322fc09087750ee231da090cc790eee32fa052c0a5007d03fe04f809080cf00fc249874b0c7a19e2021c28f02d9002e01f800b0b8e024c09c8117098a093c033803f0272045c00581290e4a1c646aa8043086e125426b93912545010e01f808d007e02a4049808b0072002c29b8139022e171c89d817b098a04a4392872d0e0e04846aa8493229a4fd40ea862b220a36c426c80b30f7e1edc4f488370086057c07f826100ae02f2021c7070086444c0ae4129801614dc094811702730484032c03f012601940454129898a11ac9934121801602866aa80a0823f07a415040d7807e0bfc18581ab124501969978158801700fc00581b10b8a4534609808c8017002c08b806500f102be0449137009101e601f809301ae022a032c03f00f2056400e808d007e002c03c81591aaa04c41348117015e47740d581af048e0aecb5183e5110a06fc0e481c3023e1a240328358823f0d544fe80a9242e05dc02981a2815f00fc6aa8269003a0a3c14580af0c2643e434c8c4106aa02dc123888505864adc06181a0816f00fc0d595b8815f00fc145828f00ea123409d843509d6047a03cc00b007e045c03bc093039d002e005807900ed029e132805e80f300fc1358093011600e405787bf0fce0994031400b807e002c09c8293026235540538075026e01e417684eb110a091c15d40a7807e04e403b914d0126022c01c80b70252029c318826b23721efc8628d6e816f00fc049808b0072453400e8841024e07a41fa847d0a5627340574077824204e2005c03f0272453400e843700ee0564135803f0126022c00591390f6e20dc112808900be02f4aa7806108fa10843158720801700fc049808b04d644e43dd87b3234e02f42f1800a80ef00fc09c8437016e0a4c24981311aaa01dc09e83e504660aea09ec03f234a248a03bc03f0152015c14984931aaa0bf403980770392248c01a84090bea05bc8d040b7807e0c2444c80b72ab504e601f81390126022c09e8039026a123403a843729aa04b40ac81b901ea049c241852b017607a44ba8214827b00fc098846d1aaa04d42468437026e13940b581e50cb104e601f9555026b023401f4133a766018a098c03f0d26027c0c881948147028c01f4125891a023208fc315110a1b9c93b411d8072156a03fc07f007d02a6054803e801709e401c93e3214a002c3dd411988da17cc93d92630cb9043e0da953a821705e4011952a820706c44d29185046d03de5f08bbf077626f4b1440f384ba095a06eca530481036e4a090d881ab097414180d4811f00fc248884100ea4dfc2739555011610d408b85fb011e035e8208062811f124403a8435011e4a64086408f837204f402e808f01350006092800081ab24ac13b40b588a602d2067d57d0bd243e410186130d2e477418482490379031e020823a817f06dcabf40b78c76185205ac74f04b50296349809f0329025600e808c811f23d40df4081892200fa02dc48d2afa587a02cc4911091011603a821a808711f4a08402d849611ac31d8284803f1334001401b8152151a007c25d0059000600081a88007007c01f808f007e024c0018014800b32bc9998182800706e400280f9050618cc0028003003e00fc049811719b211bc49582a7111a001c67b873526b2) (ReplayFast.packedGroup 6 0xe4132800500c606fc02b91ab01ea0614b9b80f9004a535402e8146804b00fc09b84e5086e3554149933102fa019c014920d0b61008e01f80a9086e4a8c004813709ca555424680a51aaa11b40b592c3019e135c1409454802f00fc2488117002e5824032841b00460094016c5e500c5009601f800b0126022c01c8405106a1f0404780ad007e02a4248817b22be03d2011c03f001617ec00493a30046176c979809d00ba079a011c03f0cae4f340fd81f900a623ec16182bb018623e42e28088802f00fc046800b803a012401f80170c7618f42318453008604c46aa82930012498401680230b82002c0124023807e5554420803f001200b404e8093011600e400e80ad0f6e20dc14980230cea180c00b846300c2108c26c96ab00e100b601f80a9002e18ec14980230cea555430a80730c7a04c46aa926108a60074248961324da015435280db241a086435e935901c2350c02d815f007e024c045806107ea00240b096e52335008e00e802302b1009689d802d0335008e01285db002e18f40988d550c76008c93084530c560074004802f1786584c04e810d03d227c2017c025002e18f40988d550c76008c930874f08a600749a7935900b5009601f80170c7a04c46aa863b00464984229801d0126022c57e803c802f00fc149801d092247140198031004a005c2ed87d10b9a4774aaa85f7009a168c08b910308e251d49794025807e0a4c0988d5502ae00c411c849100661d4c8e28d670086007401780250baa483c84c8c4509ce01342d1811708e246ec08a815b0d4a1b9450b826d066a048200bc03f052604c46aa8157006208e400e8093011600e40048079046635cc0fd81bf03ce075400b80570166426408b87bf0f6e06943f990ad00da060c074406d80ee00fa02dc03f04d6024c04591390f7e1f9c01f8093011600e4132806d054a017a018c03f015212440198753238a0a4c6b381570262355400e8093011600e4004830f05fa01cc3078213041e182c49181a50b4a01342d185a700b61a940188347120e1af435f806f087e102c28d93f5006a07f407080f1023605ec05687bf0f6e1f9c856807b286a029c095407b807e0024049808b01ca0994074406f807e02a4049851f2d3e041c2be809908e100c601f81311aaa4714305849100661d4c04982931ace0bf430781571246016c35285a70b4600c428e8525099e5a7a018c0a9007e04c46aa91c50c161244019875301260a4c6b382fd0c1e055c491805b0d4a0134107821300e60c3c00e8009011610fc2058409006a00c401e405b8b4e168c346961303ae5a7c9e98525097a10fa021c03f052604c46aa849101da02fc11c806f01a2536c04981510086013431d807b0c2a0b04aa68675066e0f7ca58805a80f700fc2488339067623ccaa6867500b7169c9e9852524c210fa026c03f0152124423485a50065010e01f9407004a005c248829329b603b40498453238a1f44694823310360b02019c03f052619e2016c03f0b8214c42bd93590922043c00490b9072a0664a8482bb10be2f3c290400b815200fc2e0806f016a0d0a004c0090016008e00e8048801700fc0468009022e01940048129001600b4120400b807e04a400481b10481002601f800900163554019846b0046010c0268a05239617b409a8493050a18f439c807b00b606b203dc03f015211ac24982850c7a14dc11682ab09fa021202dc03f006611ac01180430012282c09a8493050a18ac0df81590e1a0432026c04d007d010e01f8095004702a401f80330a6e00240df8d550126022c8e9802300b649ec08680630072075411281c705b207743f387bf04e5008e00580f9007e002c03a80230526205c019846b091a0a1431e82ed0eba355400480a9007e11ac24682850c7a01d4176957d0a6e06fc26b8495086e46b49c3808704ce1b940f74023806614dc0114033807e02a402181af001635540048033003a029404f85c900f611b40df81c3014612349b08437026e05b40d1913d09ca077c0b5841108d2204c26585410e765162021c03f001635540048033003a029404f85c900f611b40df81c30146010c8ee912526c20adc0d18244808700fc019846d0012028c246804323b9028e01f80950065027e054803f08da12440d8853d017208dc23483c502061fb40b5407b807e16d407589a503620812019c03f0012002c01985b5020603aa019c03f001206fc049808b02b2070c07a8039056100b601f91dd091a002c29e9609011243e432b4009801200cc0cb803f015214dc00e84931aaa024c045817102b201940998117140a08b401693f5220a44ec27e824c8067002400e800b006601c607c80f5021a0afc0ac4033807e0024149801d00163554a4c85c901d600cc00b807300e201ec060803f29324ef40d7875d0326039c17191a50d0e1b5c0d681eb020901ee0c980e72d8654fca33834b05c60c52019c03f277a526401980090526007400582ed0eba01ec04bc117012346ec0ac407b825a483c33a4033807e0024149801d0016024c0458075102e00cc03d803902f602b43de90dd02b203e4093973701e901ee004801d009200fc004829300ea47746aa84932afa035c1768437026e025c27283df00f2091c02b82e107320d3c1184079807e0074026c093011600f60998158806700fc0048197092a14dcabe801d1aaa))) (q (ReplayFast.packedGroup 6 0x82a002c1b90036004c07a400180360024006800f007606fc07a818d000e000c1e881270b8a004402d8039034648440028a370f6e1eec04d8167215a1f3429680e3248e05fc43b835f0fc200040804011803603d40df801d00ce056404b809b00da0124008400d837e003412e8159012e006c02880f50e1e003c0c692110f7e1ef44f490dd00ee08ba006c01b01ea003c02d8017001a01dca318116802f006c07a805b001e01440278017022d003600d80f500b6003c90887bf0fe6000c0d1801d037e003408b83f30036003c02081b901ea0094a6f842b024e0d0401e4017805a25ca006c00f08da44f4488841500c612bc2ed80468013005c00e8009001a007c02d8c170c42307a006c01b004e176c2f9811701ea4bbc00740098ec6009c0068123009652dc1a3890704823adc0198081001200d2013c015003e088c031401f80360054001801f004e00e407a80bb00b602040148009010e1f72006c01b001a00bc0148003004e020400480f51aaa003c0b88031006a02eca09827d0f7e1ef444890dd006e1da43ba870b02b200740dc8043022e1e9c22086448087014403b891108da105425e805926cd00de00d80f5001e504c3de90dd0f7e224401480270102002401a827d0062010400180bb00b605c46aa8c250eda1ddc62b855f0882112425886691356045c0dc815900a201dc0374031803600a400a8027010203d4007805b006a504c13e9188802f00dc01340098036069407a800f0012016c223400d803600340d28015004e005c07a825d0136111c007400d804e006c018801f0ec6020401b801d007200a407a8055001e0034236803fa532045a01bc01b012e01b400a800302b209d407a800f10821c2c4d580bb00820fd489a8449006d00c6013801b01020054001801f007200a407a80bb04ba00d400780b104fa1efc3db80fb0ffe42b40df82af079e00c40ce809b23fa0d041cf40318a7a01c427f803e804f009c017c039003d009e00d800301ea016c05d8026801b01d4006875a803f016c5394019803e004c00c402b803603d2013c01b0ec6009c093800f01ea484429587bd21c250c486e870b022e15640ac805100ee2682013c0eb0037009c00d803903d229ca013c01b02b2003c02091b90f7e27a400d81590c62024408b805108d607a432485db00ee1052012c015037206fc04d80c7001d006e05080f9003a06e400a825d05060094050801d00361cd423780dd00f62efc02c83cf2d825a82012c063003a06e403580148037009400d801d002a06fc00781270372014c0638283013607dc03c83cf187a170c3cb84f900d100960138585004a09042e380f8804b000c00d802b227a195c96681bf006244f4237801b005e009401480510086104c9df865a805f0c04188802f054500ae0158003037e00742f992cd001e06e4031803105b2009484a806118a218144204031802a003c0318223172d00ae00d8656804f009c001801b08de24f426296f6804f00ac001801b004e176c07c8045002a06fc13884af022e014c4774027805611bc32a92db0c7218dc25d84c71aaa1a940a681ac80371ca407c803100560074394846f1aaa05c4093801b0a62009c27180aa80631c74394801d0b821d640184079802a03e400781b9050603ea018c031000e049c0dc95b501f100ce17e82fb006500e603e8038804b01f40124077887a022a030c43901150146028808a809f013c04540298052022a02fc8cb0231009e040802680b7097400a40538006074a026d551002901260b28014807f02042d9400d8102003201ec01727fd007e00181128033000c088400f80060432004c0170135000e03f88410012000c048806d022d002e50980148013000c0488117003e000c024803903a21d8c0104003802a01fc4208003003a0024ac0821d01aa06e2004c0090016014c00e8039007a018403c805b00ee58540264003801e045c024801d00fe210400180190282017a001c00f022e022c001825d005a240a00cc00b07e601f401c9569007e09743db87bb09ce02bc0168018801f007403f931d262e022c00780d88093005404284c90006022c12e80392cd60122043c27d00690216420807f80fe022c041d29d002901fe03f801f022d01fe048801d0372020c00a404589721ca48644005800a01fa01fc005008a00fa03dc00501ed006e00d803e80b302a402c803e801b02a40064079800a58fc01f4021800a008203bd609007d001e002800680eb02a40ec4073883a00fa038c9a5007d01be0548a2680db555401f40698c2e00fa033d14d007d019601f800519f90186abb803e80bb0014b20803e80b70014a14803e80ab54ac01f404d8152485a024cc8d007d010e0548954807b449401f4039800a037a01ac0d3007d005600280148067001414d4031800a0fb2017c005047900a6034803e804b001411f4023815200d200bc1b1007d002e246803e801301d401f4005807e002404d8005011a210400e800b07ea049c297847d007e0564049811f0115001601f81711aaa00140939555002d00160028159003a008c08b803f0126022c1f9801d0372002404d80390c664104b1e80630f6e20ac0568a19227e05ec04e81e70bb623b2002c03f0126022c32081e9227200fc05487bd21ba1edc85687bf0fe61f9c049808b265e045c21b92a300ea1234004809b02e2) (q (ReplayFast.packedGroup 3 0x2400e802b002a006401f802a80130024010400b886e0172003c01501b2004c06540018012006c1e78001002a03d400780f9000e045c00681590022049c02d92110f7e27a4448800b03721714036862d22d62104383847f0c0a47e43c9400b8012006c00681590022049c07a800f000e045c02d92110f6e42b403987bf0fe603e4001806700ca09f4005802900a24e0c0e280232a1241da008c0090b0a0084006c0090036001c08b817101f2003c07a801d0e56016c0dc921100be1efc2b08062800f006c007929901e900160798126800300540df800d0002001400e8159012e006c00780f501fa018c02b804d0192) (ReplayFast.packedGroup 2 0x3600040028081002a000c017802901ea003c02d80bb008202cc3df87b70ffe42b4039803504fa0aba002c009003a00ac00a8007001e06e402d92110f7e1fcc002811700ee44f4a7b8062800b000c004801d0056003c00a81b9008202ec0024007807200ac0068009003a020c0058006801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40226 : (runProg 6 (evenMask 217) (s40226,get4 s40226 0) p40226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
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
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h36 h38 h52 h56 h70 h80 h85 h86 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s40226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7537,(R u1 Z3 1)⟩,⟨(R Z935 u86 86),(R (R Z4680 u56 56) u120 120),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5480 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2593 u116 116),Z6768,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3810,(R Z7809 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1151 21),(R Z4826 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1971 37),(R (R (R Z5757 u36 36) u56 56) u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2917 57),(R (R Z7053 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z480,(R (R Z4108 u56 56) u120 120),Z480,Z480⟩,⟨(R u91 Z1382 91),(R Z5095 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2256 108),(R (R Z6176 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3149 121),Z7204,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z678,Z4424,Z678,Z678⟩,⟨Z1520,(R (R Z5307 u56 56) u120 120),Z1520,Z1520⟩,⟨Z2380,(R Z6369 u104 104),Z2380,Z2380⟩,⟨Z3297,(R (R Z7410 u16 16) u80 80),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,Z7654,(R u65 Z24 65)⟩,⟨Z1001,(R Z4733 u8 8),Z1001,Z1001⟩,⟨(R Z1788 u36 36),(R (R (R Z5504 u56 56) u86 86) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u52 Z2662 52),(R (R Z6791 u16 16) u80 80),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z190,Z3860,Z190,Z190⟩,⟨Z1199,(R (R Z4861 u8 8) u36 36),Z1199,Z1199⟩,⟨(R u121 Z2093 121),(R (R Z5812 u56 56) u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),Z7084,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z511,Z4156,Z511,Z511⟩,⟨(R u27 Z1400 27),Z5127,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2272 108),(R (R Z6236 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3194,Z7256,Z3194,Z3194⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4498 u56 56) u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1551 u86 86),(R Z5376 u36 36),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2417,Z6548,Z2417,Z2417⟩,⟨Z3323,(R (R Z7442 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3663,Z7703,(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1039 u116 116),(R Z4767 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1879 37),Z5601,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,Z6827,Z2753,Z2753⟩⟩,⟨⟨Z331,Z3885,Z331,Z331⟩,⟨(R Z1252 u120 120),(R (R (R Z4885 u8 8) u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2148,(R (R Z5870 u56 56) u120 120),Z2148,Z2148⟩,⟨(R u121 Z2976 121),Z7132,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4236,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1447,Z5158,Z1447,Z1447⟩,⟨(R u101 Z2322 101),(R (R Z6306 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3211,(R (R Z7295 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z775 u80 80),Z4546,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1590 91),(R Z5431 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2462 108),(R Z6628 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3380,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,Z7761,(R u1 Z92 1)⟩,⟨(R u21 Z1100 21),(R Z4797 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1899 101),(R (R Z5689 u56 56) u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,(R Z6857 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z406,(R Z4024 u8 8),Z406,Z406⟩,⟨Z1344,(R (R Z5053 u56 56) u120 120),Z1344,Z1344⟩,⟨(R Z2195 u44 44),(R (R Z6109 u16 16) u80 80),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3075 u44 44),Z7177,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4320 u86 86),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1502,(R (R Z5187 u56 56) u120 120),Z1502,Z1502⟩,⟨Z2356,(R (R Z6330 u16 16) u80 80),Z2356,Z2356⟩,⟨Z3263,Z7350,Z3263,Z3263⟩⟩,⟨⟨Z906,Z4618,Z906,Z906⟩,⟨Z1645,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1645,Z1645⟩,⟨(R u52 Z2553 52),Z6743,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3460,(R Z7504 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R Z7544 u104 104),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),(R (R Z4696 u56 56) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1750,(R Z5487 u86 86),Z1750,Z1750⟩,⟨Z2632,Z6774,Z2632,Z2632⟩⟩,⟨⟨Z175,Z3817,(R Z7816 u104 104),Z175⟩,⟨Z1173,(R (R Z4839 u8 8) u36 36),Z1173,Z1173⟩,⟨(R u101 Z1995 101),(R Z5774 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2931 121),(R (R Z7068 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z488,Z4126,Z488,Z488⟩,⟨(R u91 Z1387 91),(R Z5101 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2260 108),(R Z6201 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3161,Z7213,Z3161,Z3161⟩⟩,⟨⟨(R u6 Z688 6),Z4434,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1529,(R Z5316 u86 86),Z1529,Z1529⟩,⟨Z2388,Z6449,Z2388,Z2388⟩,⟨Z3306,(R (R (R Z7426 u16 16) u80 80) u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7662 u104 104),(R u65 Z28 65)⟩,⟨(R u52 Z1009 52),(R (R Z4753 u8 8) u86 86),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1801,(R Z5508 u86 86),Z1801,Z1801⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z6796,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3866,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1203,(R (R Z4865 u8 8) u36 36),Z1203,Z1203⟩,⟨(R u121 Z2106 121),(R (R Z5834 u56 56) u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),Z7089,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4174 u56 56) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z5135,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,(R Z6261 u104 104),Z2276,Z2276⟩,⟨Z3198,Z7263,Z3198,Z3198⟩⟩,⟨⟨(R Z749 u16 16),(R Z4514 u36 36),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1558 27),Z5383,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2429,Z6564,Z2429,Z2429⟩,⟨Z3337,(R (R Z7447 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,Z7736,(R u1 Z44 1)⟩,⟨(R u21 Z1044 21),(R Z4777 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1885 37),Z5607,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6834,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z346,(R Z3980 u8 8),Z346,Z346⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2156 108),Z5962,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2980 121),Z7139,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4254 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,Z5165,Z1470,Z1470⟩,⟨Z2333,(R (R Z6312 u16 16) u80 80),Z2333,Z2333⟩,⟨Z3237,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z859 65),(R Z4562 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),(R Z5440 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6665,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3388,(R (R Z7474 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,(R Z7771 u104 104),(R u65 Z115 65)⟩,⟨(R u21 Z1104 21),(R (R (R Z4803 u8 8) u36 36) u86 86),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1904 101),(R (R Z5704 u56 56) u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2830 u56 56),Z6872,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4038 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,(R Z5073 u86 86),Z1351,Z1351⟩,⟨(R u108 Z2203 108),Z6125,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3100 u116 116),Z7187,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z647,(R Z4326 u86 86),Z647,Z647⟩,⟨Z1506,Z5191,Z1506,Z1506⟩,⟨Z2365,(R (R Z6339 u16 16) u80 80),Z2365,Z2365⟩,⟨Z3268,Z7368,Z3268,Z3268⟩⟩,⟨⟨Z911,(R (R Z4634 u56 56) u120 120),Z911,Z911⟩,⟨Z1654,(R (R Z5465 u36 36) u86 86),Z1654,Z1654⟩,⟨Z2573,Z6748,Z2573,Z2573⟩,⟨Z3496,Z7512,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,Z7556,(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z4708,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1759,(R Z5492 u86 86),Z1759,Z1759⟩,⟨(R Z2641 u116 116),(R (R Z6781 u16 16) u80 80),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z182,Z3824,Z7841,Z182⟩,⟨Z1183,(R (R (R Z4845 u8 8) u56 56) u120 120),Z1183,Z1183⟩,⟨(R u101 Z1999 101),(R Z5780 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2935 121),(R (R Z7073 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,⟨(R u91 Z1391 91),Z5113,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2264 108),Z6212,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3180,Z7238,Z3180,Z3180⟩⟩,⟨⟨(R Z694 u16 16),Z4448,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1538,(R Z5321 u86 86),Z1538,Z1538⟩,⟨Z2398,Z6496,Z2398,Z2398⟩,⟨Z3313,(R (R Z7432 u16 16) u80 80),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,Z7675,(R u65 Z32 65)⟩,⟨Z1021,(R (R Z4758 u8 8) u36 36),Z1021,Z1021⟩,⟨Z1814,Z5557,Z1814,Z1814⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6803,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3875,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z4872 u8 8) u56 56) u120 120),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2135,(R (R Z5847 u56 56) u120 120),Z2135,Z2135⟩,⟨(R u57 Z2951 57),Z7112,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4182,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z5145,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),(R (R Z6293 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3202,(R Z7271 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z765,Z4522,Z765,Z765⟩,⟨(R u27 Z1565 27),(R (R Z5399 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2433,(R Z6605 u104 104),Z2433,Z2433⟩,⟨Z3352,(R (R Z7452 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,(R Z7742 u104 104),(R u65 Z65 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4784 u8 8) u86 86),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1891 101),(R (R Z5643 u56 56) u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,Z6842,Z2784,Z2784⟩⟩,⟨⟨Z350,(R (R Z3991 u8 8) u86 86),Z350,Z350⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4900 u8 8) u56 56) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2160,(R (R Z5972 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7147 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4270,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1489,Z5172,Z1489,Z1489⟩,⟨Z2342,(R (R Z6316 u16 16) u80 80),Z2342,Z2342⟩,⟨Z3246,(R (R Z7305 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z883,(R (R (R Z4576 u36 36) u56 56) u120 120),Z883,Z883⟩,⟨Z1608,(R Z5445 u86 86),Z1608,Z1608⟩,⟨(R u121 Z2523 121),(R (R Z6733 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3432,(R (R Z7480 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3752,Z7782,(R u65 Z125 65)⟩,⟨(R u6 Z1109 6),(R (R Z4807 u8 8) u86 86),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R (R Z1957 u70 70) u104 104),Z5725,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2850,Z6877,Z2850,Z2850⟩⟩,⟨⟨Z455,(R Z4062 u86 86),Z455,Z455⟩,⟨Z1356,Z5079,Z1356,Z1356⟩,⟨Z2214,Z6135,Z2214,Z2214⟩,⟨(R u57 Z3118 57),(R (R Z7192 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z665,(R Z4348 u86 86),Z665,Z665⟩,⟨Z1510,(R Z5215 u86 86),Z1510,Z1510⟩,⟨Z2369,(R (R Z6344 u16 16) u80 80),Z2369,Z2369⟩,⟨Z3276,(R (R Z7400 u16 16) u80 80),Z3276,Z3276⟩⟩,⟨⟨Z924,Z4650,Z924,Z924⟩,⟨(R Z1658 u80 80),(R (R Z5471 u36 36) u86 86),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2585,Z6753,Z2585,Z2585⟩,⟨Z3521,Z7520,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7647,(R u65 Z20 65)⟩,⟨(R u91 Z982 91),(R (R Z4716 u56 56) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1763,(R Z5496 u86 86),Z1763,Z1763⟩,⟨Z2646,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2646,Z2646⟩⟩,⟨⟨Z186,Z3843,Z186,Z186⟩,⟨(R Z1195 u85 85),(R Z4852 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5796,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),(R (R Z7079 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z507,Z4146,Z507,Z507⟩,⟨(R u27 Z1396 27),(R Z5117 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2268 108),Z6227,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3187,(R Z7249 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z716,Z4472,Z716,Z716⟩,⟨(R Z1547 u86 86),(R (R Z5359 u56 56) u120 120),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2406,Z6525,Z2406,Z2406⟩,⟨Z3317,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3644,Z7694,(R u6 (R u1 Z36 1) 6)⟩,⟨Z1032,(R Z4762 u8 8),Z1032,Z1032⟩,⟨Z1848,Z5587,Z1848,Z1848⟩,⟨(R u101 Z2734 101),(R Z6821 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3880,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1244,(R Z4876 u8 8),Z1244,Z1244⟩,⟨(R Z2143 u44 44),(R (R Z5857 u56 56) u120 120),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2972,Z7122,Z2972,Z2972⟩⟩,⟨⟨(R u91 Z557 91),Z4210,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),(R Z5152 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),(R (R Z6302 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3206,Z7284,Z3206,Z3206⟩⟩,⟨⟨(R Z771 u80 80),Z4532,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1580 91),(R (R Z5412 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,(R Z6618 u104 104),Z2438,Z2438⟩,⟨Z3373,(R (R Z7458 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7747 u104 104),Z88⟩,⟨(R u21 Z1096 21),(R Z4791 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1895 101),Z5661,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2802 u86 86) u120 120),Z6847,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4002 u8 8),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1324,Z4915,Z1324,Z1324⟩,⟨Z2170,Z5990,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7164,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z621,(R (R Z4300 u56 56) u120 120),Z621,Z621⟩,⟨(R Z1498 u85 85),Z5177,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2351 u38 38),(R (R Z6325 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3258,Z7310,Z3258,Z3258⟩⟩,⟨⟨Z898,Z4594,Z898,Z898⟩,⟨Z1634,(R Z5451 u86 86),Z1634,Z1634⟩,⟨Z2537,Z6738,Z2537,Z2537⟩,⟨Z3443,(R (R Z7487 u16 16) u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R Z7803 u104 104),(R u65 Z130 65)⟩,⟨(R u6 Z1114 6),(R (R Z4812 u8 8) u86 86),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u37 Z1961 37),(R (R Z5748 u56 56) u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2856 u120 120),Z7044,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z471,Z4094,Z471,Z471⟩,⟨(R u91 Z1378 91),(R Z5089 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2252 108),Z6169,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3138 121),(R (R Z7197 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z670,(R Z4358 u86 86),Z670,Z670⟩,⟨Z1514,Z5236,Z1514,Z1514⟩,⟨Z2376,Z6355,Z2376,Z2376⟩,⟨(R Z3288 u56 56),(R (R Z7405 u16 16) u80 80),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z931 u86 86),Z4666,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5475 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2589 u116 116),Z6761,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3545,Z7528,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R Z7540 u104 104),(R u1 Z5 1)⟩,⟨Z936,Z4684,Z936,Z936⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5481 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2594,Z6769,Z2594,Z2594⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3811,(R Z7810 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1152 21),(R (R Z4828 u8 8) u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1972 37),(R Z5759 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2924 57),Z7054,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z484,Z4114,Z484,Z484⟩,⟨(R u91 Z1383 91),(R (R (R Z5098 u56 56) u86 86) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2257 108),Z6179,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3150 121),Z7205,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4426,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1521,(R (R Z5308 u56 56) u120 120),Z1521,Z1521⟩,⟨Z2381,(R Z6371 u104 104),Z2381,Z2381⟩,⟨Z3300,(R (R Z7423 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,Z7657,(R u65 Z25 65)⟩,⟨(R u52 Z1002 52),(R (R (R Z4747 u8 8) u56 56) u120 120),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1789 u36 36),(R (R (R Z5505 u56 56) u86 86) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z6792 u16 16) u80 80),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨Z191,Z3861,Z191,Z191⟩,⟨(R Z1200 u85 85),(R (R Z4862 u8 8) u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z5813 u56 56) u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),Z7085,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,⟨(R u27 Z1401 27),(R Z5128 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2273 108),Z6237,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3195,(R Z7257 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R (R Z4500 u56 56) u120 120),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R Z1552 u86 86),(R Z5377 u36 36),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2418,Z6552,Z2418,Z2418⟩,⟨Z3325,(R (R Z7443 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3665,(R Z7709 u104 104),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1040 u116 116),(R (R Z4769 u8 8) u86 86),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1880 37),Z5602,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2762,Z6829,Z2762,Z2762⟩⟩,⟨⟨Z334,Z3891,Z334,Z334⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z4886 u8 8),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2152,(R (R Z5871 u56 56) u120 120),Z2152,Z2152⟩,⟨(R u121 Z2977 121),Z7134,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4238 u56 56) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1449 21),Z5159,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2325,(R (R Z6308 u16 16) u80 80),Z2325,Z2325⟩,⟨Z3219,(R (R Z7296 u16 16) u80 80),Z3219,Z3219⟩⟩,⟨⟨Z776,Z4550,Z776,Z776⟩,⟨(R u91 Z1591 91),(R Z5432 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2464,Z6653,Z2464,Z2464⟩,⟨Z3382,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,Z7762,(R u1 Z99 1)⟩,⟨(R u21 (R u6 Z1101 6) 21),(R Z4798 u8 8),(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u101 Z1901 101),(R (R Z5698 u56 56) u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R Z6860 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4034 u8 8) u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1345,Z5065,Z1345,Z1345⟩,⟨(R u108 Z2197 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3090 108),Z7178,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4322 u86 86),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1503,(R (R Z5188 u56 56) u120 120),Z1503,Z1503⟩,⟨Z2358,(R (R Z6332 u16 16) u80 80),Z2358,Z2358⟩,⟨Z3264,Z7353,Z3264,Z3264⟩⟩,⟨⟨Z907,Z4622,Z907,Z907⟩,⟨Z1647,(R Z5461 u86 86),Z1647,Z1647⟩,⟨(R u52 Z2554 52),Z6745,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3489,Z7506,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R Z7545 u104 104),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),Z4700,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1751,(R Z5488 u86 86),Z1751,Z1751⟩,⟨Z2633,Z6776,Z2633,Z2633⟩⟩,⟨⟨Z176,Z3818,(R Z7817 u104 104),Z176⟩,⟨Z1180,(R Z4840 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1996 101),(R (R (R Z5775 u36 36) u56 56) u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2932 121),(R (R Z7070 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,⟨(R u91 Z1388 91),Z5110,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2261 108),(R Z6202 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3172,Z7228,Z3172,Z3172⟩⟩,⟨⟨(R u6 Z689 6),Z4438,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1530,(R (R Z5317 u36 36) u86 86),Z1530,Z1530⟩,⟨Z2389,Z6460,Z2389,Z2389⟩,⟨Z3309,(R (R Z7428 u16 16) u80 80),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7664 u104 104),(R u65 Z29 65)⟩,⟨Z1010,(R Z4754 u8 8),Z1010,Z1010⟩,⟨Z1811,(R (R Z5528 u56 56) u120 120),Z1811,Z1811⟩,⟨Z2700,(R Z6798 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3868,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1212,(R (R Z4866 u8 8) u36 36),Z1212,Z1212⟩,⟨(R u121 Z2109 121),Z5840,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2948 57),Z7090,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4176 u56 56) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z5136,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z6273,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3199,(R Z7266 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z761,(R Z4516 u36 36),Z761,Z761⟩,⟨(R u27 Z1559 27),(R (R Z5386 u56 56) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2430,(R Z6569 u104 104),Z2430,Z2430⟩,⟨Z3339,(R (R Z7448 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z7738,(R u1 Z45 1)⟩,⟨(R u21 Z1049 21),(R Z4781 u8 8),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5610 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6836,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z347,(R Z3982 u8 8),Z347,Z347⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4894 u8 8) u56 56) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2157 108),Z5963,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2981 121),Z7142,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4256 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1476,(R (R Z5168 u56 56) u120 120),Z1476,Z1476⟩,⟨Z2336,(R (R Z6313 u16 16) u80 80),Z2336,Z2336⟩,⟨Z3239,(R (R Z7301 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨(R u65 Z866 65),(R Z4566 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),(R Z5441 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2488,Z6688,Z2488,Z2488⟩,⟨Z3390,(R (R Z7476 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R Z7773 u104 104),(R u65 Z116 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R Z4804 u8 8) u86 86),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1936 101),(R Z5710 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2831 u56 56),Z6873,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4042 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1353,Z5074,Z1353,Z1353⟩,⟨(R u108 Z2205 108),Z6129,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3105,(R (R Z7188 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z648,(R Z4328 u86 86),Z648,Z648⟩,⟨Z1507,(R (R Z5204 u56 56) u120 120),Z1507,Z1507⟩,⟨Z2366,(R (R Z6340 u16 16) u80 80),Z2366,Z2366⟩,⟨Z3270,(R Z7374 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z913,(R (R Z4636 u56 56) u120 120),Z913,Z913⟩,⟨(R Z1655 u80 80),(R (R Z5466 u36 36) u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,(R (R Z6749 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3512,Z7513,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,Z7564,(R u1 Z17 1)⟩,⟨(R u91 Z977 91),(R (R Z4710 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,(R Z5493 u86 86),Z1760,Z1760⟩,⟨(R Z2642 u116 116),(R (R Z6782 u16 16) u80 80),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z183,Z3825,Z7846,Z183⟩,⟨Z1184,(R Z4846 u8 8),Z1184,Z1184⟩,⟨(R u101 Z2000 101),(R (R (R Z5783 u36 36) u56 56) u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2936 121),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z501,Z4138,Z501,Z501⟩,⟨(R u91 Z1392 91),Z5114,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2265 108),Z6213,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3181,Z7239,Z3181,Z3181⟩⟩,⟨⟨Z703,(R (R Z4454 u56 56) u120 120),Z703,Z703⟩,⟨Z1539,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1539,Z1539⟩,⟨Z2401,Z6497,Z2401,Z2401⟩,⟨(R Z3314 u120 120),(R (R Z7433 u16 16) u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,Z7676,(R u65 Z33 65)⟩,⟨Z1026,(R Z4759 u8 8),Z1026,Z1026⟩,⟨Z1815,(R (R Z5568 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6805,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3876,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1232,(R Z4873 u8 8),Z1232,Z1232⟩,⟨(R Z2138 u44 44),(R (R Z5848 u56 56) u120 120),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2952 57),Z7113,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4184,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),(R Z5148 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),(R (R Z6294 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3203,Z7278,Z3203,Z3203⟩⟩,⟨⟨Z766,Z4524,Z766,Z766⟩,⟨(R u27 Z1566 27),Z5401,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2434,(R Z6606 u104 104),Z2434,Z2434⟩,⟨Z3353,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R Z7743 u104 104),(R u65 Z69 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4787 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1892 101),(R (R Z5649 u56 56) u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2796,Z6843,Z2796,Z2796⟩⟩,⟨⟨Z352,(R (R Z3992 u8 8) u86 86),Z352,Z352⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2161,Z5976,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7151 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4286,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1494 u85 85),(R (R Z5174 u56 56) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2345,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2345,Z2345⟩,⟨Z3251,(R (R Z7306 u16 16) u80 80),Z3251,Z3251⟩⟩,⟨⟨Z894,(R Z4582 u36 36),Z894,Z894⟩,⟨Z1621,(R Z5447 u86 86),Z1621,Z1621⟩,⟨(R u121 Z2525 121),Z6734,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3433,(R (R Z7481 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3754,Z7785,(R u65 Z126 65)⟩,⟨Z1110,(R (R (R (R Z4809 u8 8) u56 56) u86 86) u120 120),Z1110,Z1110⟩,⟨Z1958,(R (R Z5734 u56 56) u120 120),Z1958,Z1958⟩,⟨(R Z2853 u120 120),Z6881,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,⟨Z1357,Z5081,Z1357,Z1357⟩,⟨Z2222,(R Z6137 u104 104),Z2222,Z2222⟩,⟨(R u121 Z3132 121),(R (R Z7193 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z666,(R (R (R Z4354 u56 56) u86 86) u120 120),Z666,Z666⟩,⟨Z1511,(R Z5216 u86 86),Z1511,Z1511⟩,⟨Z2371,(R (R Z6345 u16 16) u80 80),Z2371,Z2371⟩,⟨Z3277,(R (R Z7401 u16 16) u80 80),Z3277,Z3277⟩⟩,⟨⟨Z925,Z4654,Z925,Z925⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5472 u36 36) u86 86),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2586,Z6754,Z2586,Z2586⟩,⟨Z3524,Z7522,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7649,(R u65 Z21 65)⟩,⟨Z985,(R (R Z4718 u56 56) u120 120),Z985,Z985⟩,⟨Z1765,(R Z5497 u86 86),Z1765,Z1765⟩,⟨(R u52 Z2649 52),(R (R Z6787 u16 16) u80 80),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z187,Z3854,Z187,Z187⟩,⟨(R Z1196 u85 85),(R (R (R Z4855 u8 8) u56 56) u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5798 u56 56) u120 120),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),(R (R Z7080 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z508,(R Z4150 u36 36),Z508,Z508⟩,⟨(R u27 Z1397 27),Z5120,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2269 108),(R (R Z6233 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3188,Z7251,Z3188,Z3188⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z4474 u36 36),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R Z1548 u86 86),Z5366,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2407,Z6536,Z2407,Z2407⟩,⟨Z3319,(R (R Z7438 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z7695,(R u1 Z37 1)⟩,⟨Z1036,(R (R (R Z4764 u8 8) u56 56) u120 120),Z1036,Z1036⟩,⟨(R u108 Z1853 108),Z5591,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2738 101),Z6823,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3881,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z4880 u8 8),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u108 Z2144 108),(R (R Z5863 u56 56) u120 120),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2973 121),Z7128,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4214 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),(R (R (R Z5153 u36 36) u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),(R (R Z6303 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3207,Z7285,Z3207,Z3207⟩⟩,⟨⟨(R Z772 u80 80),Z4536,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1584 91),(R (R Z5413 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,(R Z6621 u104 104),Z2443,Z2443⟩,⟨Z3375,(R (R Z7459 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,Z7754,(R u1 Z89 1)⟩,⟨(R u21 Z1097 21),(R Z4792 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1896 101),(R Z5665 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6850,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R Z4006 u8 8),(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨Z1329,Z4918,Z1329,Z1329⟩,⟨(R Z2191 u44 44),Z5996,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7165,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z628,Z4304,Z628,Z628⟩,⟨(R Z1499 u85 85),(R (R Z5179 u56 56) u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2353 u38 38),(R (R Z6326 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3259,(R Z7312 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z901,(R (R Z4606 u56 56) u120 120),Z901,Z901⟩,⟨Z1636,(R Z5452 u86 86),Z1636,Z1636⟩,⟨Z2541,Z6739,Z2541,Z2541⟩,⟨Z3446,(R (R Z7488 u16 16) u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z139,Z3792,(R Z7805 u104 104),Z139⟩,⟨(R u6 Z1115 6),(R Z4814 u8 8),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u37 Z1962 37),(R (R Z5749 u56 56) u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2857 u120 120),(R Z7045 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z472,Z4098,Z472,Z472⟩,⟨(R u91 Z1379 91),(R Z5090 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),(R (R Z6173 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3142 121),(R (R Z7199 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z671,(R Z4362 u86 86),Z671,Z671⟩,⟨Z1515,Z5261,Z1515,Z1515⟩,⟨Z2377,Z6356,Z2377,Z2377⟩,⟨Z3291,(R (R Z7406 u16 16) u80 80),Z3291,Z3291⟩⟩,⟨⟨(R Z932 u86 86),Z4670,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2590 u116 116),Z6762,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3546,Z7530,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R Z7541 u104 104),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),Z4686,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5482 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u52 Z2600 52),Z6770,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3813,(R Z7811 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1158,(R Z4831 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1973 37),(R (R (R Z5770 u36 36) u56 56) u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2929 57),Z7059,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z485,Z4118,Z485,Z485⟩,⟨(R u91 Z1384 91),(R Z5099 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2258 108),Z6196,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3155,(R Z7207 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u6 Z680 6),Z4428,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1525,(R (R Z5309 u56 56) u120 120),Z1525,Z1525⟩,⟨Z2382,Z6393,Z2382,Z2382⟩,⟨Z3302,(R (R Z7424 u16 16) u80 80),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,Z7658,(R u65 Z26 65)⟩,⟨(R u52 Z1005 52),(R Z4751 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1797,(R Z5506 u86 86),Z1797,Z1797⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6794,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩⟩,⟨⟨Z192,Z3862,Z192,Z192⟩,⟨Z1201,(R (R Z4863 u8 8) u36 36),Z1201,Z1201⟩,⟨(R u121 Z2100 121),(R (R Z5828 u56 56) u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),Z7086,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4164,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z5131,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2274 108),Z6249,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3196,Z7259,Z3196,Z3196⟩⟩,⟨⟨Z724,Z4506,Z724,Z724⟩,⟨Z1553,(R (R (R Z5378 u36 36) u56 56) u120 120),Z1553,Z1553⟩,⟨Z2424,Z6558,Z2424,Z2424⟩,⟨Z3326,(R (R Z7444 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3666,(R Z7733 u104 104),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1041 u116 116),(R (R Z4774 u8 8) u36 36),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1882 37),Z5605,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2771,Z6830,Z2771,Z2771⟩⟩,⟨⟨Z335,(R Z3915 u86 86),Z335,Z335⟩,⟨Z1254,(R Z4887 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2154 108),Z5946,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2978 121),Z7135,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4246,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u21 Z1455 21),(R (R Z5161 u56 56) u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2329,(R (R Z6309 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3233,(R (R Z7297 u16 16) u80 80),Z3233,Z3233⟩⟩,⟨⟨Z830,(R Z4554 u36 36),Z830,Z830⟩,⟨(R u91 Z1592 91),(R Z5436 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2467 108),Z6655,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3384,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,Z7766,(R u1 Z100 1)⟩,⟨(R u21 Z1102 21),(R (R Z4799 u8 8) u86 86),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1902 101),(R (R Z5702 u56 56) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2827 u56 56),(R Z6862 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4035 u8 8) u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5066,Z1347,Z1347⟩,⟨(R u108 Z2198 108),(R (R Z6112 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u108 Z3094 108),Z7182,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4323 u86 86),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1504,(R (R Z5189 u56 56) u120 120),Z1504,Z1504⟩,⟨Z2361,(R (R Z6337 u16 16) u80 80),Z2361,Z2361⟩,⟨Z3265,(R Z7354 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z908,Z4630,Z908,Z908⟩,⟨Z1650,(R Z5462 u86 86),Z1650,Z1650⟩,⟨(R u52 Z2557 52),Z6746,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3491,Z7507,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,Z7554,(R u1 Z11 1)⟩,⟨(R u91 Z970 91),Z4702,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1752,(R Z5489 u86 86),Z1752,Z1752⟩,⟨Z2636,Z6778,Z2636,Z2636⟩⟩,⟨⟨Z178,Z3820,Z7835,Z178⟩,⟨Z1181,(R Z4842 u8 8),Z1181,Z1181⟩,⟨(R u101 Z1997 101),(R Z5776 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2933 121),(R (R Z7071 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z496,(R Z4130 u86 86),Z496,Z496⟩,⟨(R u91 Z1389 91),(R (R Z5111 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2262 108),(R Z6203 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3173,Z7229,Z3173,Z3173⟩⟩,⟨⟨Z690,Z4442,Z690,Z690⟩,⟨Z1533,(R Z5318 u86 86),Z1533,Z1533⟩,⟨Z2392,Z6472,Z2392,Z2392⟩,⟨(R Z3311 u120 120),(R (R Z7429 u16 16) u80 80),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7665 u104 104),(R u65 Z30 65)⟩,⟨Z1016,(R Z4755 u8 8),Z1016,Z1016⟩,⟨Z1812,(R (R (R Z5547 u36 36) u56 56) u120 120),Z1812,Z1812⟩,⟨(R u37 Z2703 37),Z6800,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3873,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4867 u8 8) u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2112,Z5841,Z2112,Z2112⟩,⟨(R u57 Z2949 57),Z7094,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4178,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),Z5141,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),Z6276,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3200,(R Z7267 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z763,Z4518,Z763,Z763⟩,⟨(R u27 Z1560 27),Z5388,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2431,Z6593,Z2431,Z2431⟩,⟨Z3341,(R (R Z7450 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7739,(R u65 Z63 65)⟩,⟨(R u21 Z1051 21),(R Z4782 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1889 101),(R (R (R Z5613 u36 36) u56 56) u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2778 u38 38),Z6839,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z348,(R Z3986 u8 8),Z348,Z348⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4898 u8 8) u56 56) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2158 108),(R (R Z5969 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2982 121),Z7143,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z605,Z4262,Z605,Z605⟩,⟨Z1477,Z5169,Z1477,Z1477⟩,⟨Z2339,(R (R Z6314 u16 16) u80 80),Z2339,Z2339⟩,⟨Z3240,(R (R Z7302 u16 16) u80 80),Z3240,Z3240⟩⟩,⟨⟨(R u65 Z872 65),(R Z4570 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1603,(R Z5442 u86 86),Z1603,Z1603⟩,⟨(R u121 Z2516 121),Z6731,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3415,(R (R Z7477 u16 16) u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R Z7774 u104 104),(R u65 Z117 65)⟩,⟨Z1106,(R (R Z4805 u8 8) u86 86),Z1106,Z1106⟩,⟨(R u101 Z1937 101),(R (R (R Z5713 u36 36) u56 56) u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2843,Z6875,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5076,Z1354,Z1354⟩,⟨Z2207,Z6131,Z2207,Z2207⟩,⟨(R u57 Z3106 57),(R (R Z7190 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z656,(R Z4342 u86 86),Z656,Z656⟩,⟨Z1508,(R Z5213 u86 86),Z1508,Z1508⟩,⟨Z2367,(R (R Z6341 u16 16) u80 80),Z2367,Z2367⟩,⟨Z3271,Z7383,Z3271,Z3271⟩⟩,⟨⟨Z918,Z4642,Z918,Z918⟩,⟨(R Z1656 u80 80),(R (R Z5468 u36 36) u86 86),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2577,Z6750,Z2577,Z2577⟩,⟨Z3517,Z7516,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,Z7640,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z979 91),(R (R Z4712 u56 56) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1761,(R Z5494 u86 86),Z1761,Z1761⟩,⟨(R Z2644 u116 116),(R (R Z6783 u16 16) u80 80),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z184,Z3830,Z184,Z184⟩,⟨Z1193,(R Z4847 u8 8),Z1193,Z1193⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z5784 u36 36) u56 56) u120 120),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2937 121),(R (R Z7076 u16 16) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z504,Z4142,Z504,Z504⟩,⟨(R u91 Z1393 91),Z5115,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2266 108),Z6216,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3183,Z7242,Z3183,Z3183⟩⟩,⟨⟨Z704,(R (R Z4456 u56 56) u120 120),Z704,Z704⟩,⟨Z1542,Z5341,Z1542,Z1542⟩,⟨Z2403,Z6509,Z2403,Z2403⟩,⟨(R Z3315 u120 120),(R (R Z7434 u16 16) u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7680,(R u65 Z34 65)⟩,⟨Z1027,(R Z4760 u8 8),Z1027,Z1027⟩,⟨Z1817,Z5570,Z1817,Z1817⟩,⟨(R u101 Z2729 101),Z6819,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨Z1233,(R Z4874 u8 8),Z1233,Z1233⟩,⟨(R Z2139 u44 44),(R (R Z5849 u56 56) u120 120),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2955 57),Z7116,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4186,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),(R Z5150 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),(R (R Z6296 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3204,Z7281,Z3204,Z3204⟩⟩,⟨⟨Z768,Z4526,Z768,Z768⟩,⟨(R u27 Z1570 27),(R (R Z5404 u56 56) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2435,(R Z6609 u104 104),Z2435,Z2435⟩,⟨Z3359,(R (R Z7455 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R Z7745 u104 104),(R u65 Z70 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4789 u8 8) u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1893 101),Z5656,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2800 u120 120),Z6845,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z385,(R Z3994 u8 8),Z385,Z385⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2163,Z5986,Z2163,Z2163⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7160,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4292,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1495 u85 85),Z5175,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2348,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2348,Z2348⟩,⟨Z3252,Z7308,Z3252,Z3252⟩⟩,⟨⟨Z896,(R Z4586 u36 36),Z896,Z896⟩,⟨Z1628,(R Z5448 u86 86),Z1628,Z1628⟩,⟨(R u121 Z2529 121),Z6736,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3437,(R (R Z7482 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7789,(R u65 Z127 65)⟩,⟨(R u6 Z1111 6),(R (R Z4810 u8 8) u86 86),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u37 Z1959 37),Z5737,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2854 u120 120),Z6883,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,⟨Z1358,(R (R Z5084 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u108 Z2250 108),(R Z6140 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3136 121),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z668,(R (R (R Z4355 u56 56) u86 86) u120 120),Z668,Z668⟩,⟨Z1512,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1512,Z1512⟩,⟨Z2374,(R (R Z6346 u16 16) u80 80),Z2374,Z2374⟩,⟨Z3280,(R (R Z7402 u16 16) u80 80),Z3280,Z3280⟩⟩,⟨⟨Z929,(R (R Z4658 u56 56) u120 120),Z929,Z929⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5473 u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2587,(R Z6756 u104 104),Z2587,Z2587⟩,⟨Z3525,(R Z7523 u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,Z7650,(R u65 Z22 65)⟩,⟨Z989,(R (R Z4720 u56 56) u120 120),Z989,Z989⟩,⟨(R Z1786 u36 36),(R (R (R Z5499 u56 56) u86 86) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u52 Z2651 52),(R (R Z6788 u16 16) u80 80),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z188,Z3858,Z188,Z188⟩,⟨(R Z1197 u85 85),(R (R Z4859 u8 8) u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5805,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2941 121),(R (R Z7081 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z509,(R Z4152 u36 36),Z509,Z509⟩,⟨(R u27 Z1398 27),(R (R Z5123 u56 56) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2270 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3192,Z7252,Z3192,Z3192⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4482,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1549,Z5370,Z1549,Z1549⟩,⟨Z2409,(R Z6538 u104 104),Z2409,Z2409⟩,⟨Z3321,(R (R Z7439 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7699,(R u1 Z38 1)⟩,⟨(R Z1037 u116 116),(R Z4765 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z1859 108),Z5595,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2740 101),Z6824,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3882,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z4882 u8 8),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u108 Z2145 108),(R (R Z5865 u56 56) u120 120),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2974 121),(R Z7129 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z560,Z4222,Z560,Z560⟩,⟨(R u91 Z1430 91),(R Z5154 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2317 101),(R (R Z6304 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3208,Z7286,Z3208,Z3208⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4538 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1585 91),(R (R Z5414 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2449,(R Z6624 u104 104),Z2449,Z2449⟩,⟨Z3376,(R (R Z7460 u16 16) u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,Z7757,(R u1 Z90 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R Z4793 u8 8),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1897 101),(R (R (R Z5668 u36 36) u56 56) u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2804 u86 86),Z6851,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4010 u8 8) u36 36),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1330,(R Z4981 u36 36),Z1330,Z1330⟩,⟨(R Z2193 u44 44),(R Z5997 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7173 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4306,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1500,Z5181,Z1500,Z1500⟩,⟨(R Z2354 u38 38),(R (R Z6328 u16 16) u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3260,Z7333,Z3260,Z3260⟩⟩,⟨⟨Z904,(R (R Z4608 u56 56) u120 120),Z904,Z904⟩,⟨Z1641,(R Z5453 u86 86),Z1641,Z1641⟩,⟨(R u52 Z2544 52),(R Z6740 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3447,Z7502,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R Z7806 u104 104),Z141⟩,⟨Z1148,(R (R Z4816 u8 8) u36 36),Z1148,Z1148⟩,⟨(R u37 Z1969 37),Z5751,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2858,Z7048,Z2858,Z2858⟩⟩,⟨⟨Z475,Z4104,Z475,Z475⟩,⟨(R u91 Z1380 91),(R Z5091 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2254 108),(R (R Z6174 u16 16) u80 80),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3143 121),(R (R Z7200 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u6 Z676 6),(R (R Z4406 u56 56) u120 120),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1517,Z5265,Z1517,Z1517⟩,⟨Z2378,Z6362,Z2378,Z2378⟩,⟨Z3294,(R (R Z7408 u16 16) u80 80),Z3294,Z3294⟩⟩,⟨⟨Z933,Z4676,Z933,Z933⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5478 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2591 u116 116),(R (R Z6764 u16 16) u80 80),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3547,(R Z7531 u104 104),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R Z7543 u104 104),(R u1 Z7 1)⟩,⟨(R u27 Z945 27),Z4690,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1737 u38 38),(R Z5483 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2620,(R Z6771 u104 104),Z2620,Z2620⟩⟩,⟨⟨Z172,Z3816,(R Z7815 u104 104),Z172⟩,⟨(R u21 Z1164 21),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1974 37),(R Z5772 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2930 121),Z7063,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,⟨(R u91 Z1385 91),(R Z5100 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2259 108),Z6197,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,Z7209,Z3158,Z3158⟩⟩,⟨⟨Z681,(R Z4430 u36 36),Z681,Z681⟩,⟨Z1527,(R Z5314 u86 86),Z1527,Z1527⟩,⟨Z2383,Z6394,Z2383,Z2383⟩,⟨Z3303,(R (R Z7425 u16 16) u80 80),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7661 u104 104),(R u65 Z27 65)⟩,⟨(R u52 Z1008 52),(R Z4752 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1799,(R Z5507 u86 86),Z1799,Z1799⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6795,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩⟩,⟨⟨Z193,Z3863,Z193,Z193⟩,⟨Z1202,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u120 120),Z1202,Z1202⟩,⟨(R u121 Z2102 121),(R (R Z5832 u56 56) u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,(R Z7087 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u27 Z522 27),Z4166,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),(R (R Z5134 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2275 108),Z6257,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3197,Z7260,Z3197,Z3197⟩⟩,⟨⟨Z739,Z4510,Z739,Z739⟩,⟨(R u27 Z1554 27),(R Z5379 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,Z6562,Z2427,Z2427⟩,⟨Z3331,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,Z7735,(R u1 Z43 1)⟩,⟨(R u21 Z1043 21),(R Z4776 u8 8),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u37 Z1883 37),Z5606,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6833,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z336,(R Z3978 u8 8),Z336,Z336⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4888 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2155 108),Z5960,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2979 121),Z7136,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z593,Z4250,Z593,Z593⟩,⟨(R u21 Z1461 21),Z5163,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2332,(R (R Z6310 u16 16) u80 80),Z2332,Z2332⟩,⟨Z3234,(R (R Z7298 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4558 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),(R (R (R Z5439 u56 56) u86 86) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2473 108),Z6664,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3385,(R (R (R Z7467 u16 16) u80 80) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R Z7770 u104 104),(R u1 Z101 1)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R (R Z4801 u8 8) u86 86),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1903 101),(R (R Z5703 u56 56) u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2829 u56 56),Z6869,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4036 u8 8) u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,Z5072,Z1350,Z1350⟩,⟨(R u108 Z2201 108),Z6116,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u108 Z3097 108),Z7185,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z645,(R Z4324 u86 86),Z645,Z645⟩,⟨Z1505,Z5190,Z1505,Z1505⟩,⟨Z2362,(R (R Z6338 u16 16) u80 80),Z2362,Z2362⟩,⟨Z3267,Z7361,Z3267,Z3267⟩⟩,⟨⟨Z909,Z4632,Z909,Z909⟩,⟨(R Z1653 u80 80),(R Z5463 u86 86),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2560,Z6747,Z2560,Z2560⟩,⟨Z3495,Z7509,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7555,(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z4704,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1755,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1755,Z1755⟩,⟨Z2639,(R (R Z6779 u16 16) u80 80),Z2639,Z2639⟩⟩,⟨⟨Z181,Z3823,Z7840,Z181⟩,⟨Z1182,(R Z4844 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1998 101),(R (R (R Z5779 u36 36) u56 56) u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2934 121),(R (R Z7072 u16 16) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z497,(R Z4131 u86 86),Z497,Z497⟩,⟨(R u91 Z1390 91),Z5112,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2263 108),Z6210,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3178,Z7236,Z3178,Z3178⟩⟩,⟨⟨(R u6 Z691 6),Z4446,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1536,(R Z5319 u86 86),Z1536,Z1536⟩,⟨Z2395,Z6494,Z2395,Z2395⟩,⟨(R Z3312 u120 120),(R (R Z7431 u16 16) u80 80),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7673,(R u65 Z31 65)⟩,⟨Z1018,(R Z4756 u8 8),Z1018,Z1018⟩,⟨Z1813,Z5552,Z1813,Z1813⟩,⟨(R u37 Z2708 37),Z6801,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3874,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4869 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2117,(R (R Z5843 u56 56) u120 120),Z2117,Z2117⟩,⟨(R u57 Z2950 57),Z7108,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4180,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),(R (R Z5144 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),Z6285,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3201,(R Z7270 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z764,Z4520,Z764,Z764⟩,⟨(R u27 Z1564 27),(R (R Z5393 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2432,Z6596,Z2432,Z2432⟩,⟨Z3351,(R (R Z7451 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,Z7740,(R u65 Z64 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4783 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R (R Z5634 u56 56) u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6840 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z349,(R (R Z3990 u8 8) u86 86),Z349,Z349⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2159 108),(R (R Z5970 u16 16) u80 80),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7146 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4264,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1483,Z5171,Z1483,Z1483⟩,⟨Z2341,(R (R Z6315 u16 16) u80 80),Z2341,Z2341⟩,⟨Z3245,(R (R Z7304 u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4574 u36 36) u56 56) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,(R Z5443 u86 86),Z1606,Z1606⟩,⟨(R u121 Z2519 121),Z6732,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3417,(R (R Z7478 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3750,(R Z7775 u104 104),(R u65 Z118 65)⟩,⟨(R u6 Z1107 6),(R (R Z4806 u8 8) u86 86),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z1939 101),Z5718,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2849,Z6876,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z450 65),Z4058,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R Z5078 u36 36),Z1355,Z1355⟩,⟨Z2211,Z6133,Z2211,Z2211⟩,⟨(R u57 Z3112 57),(R (R Z7191 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z657,(R Z4346 u86 86),Z657,Z657⟩,⟨Z1509,(R Z5214 u86 86),Z1509,Z1509⟩,⟨Z2368,(R (R Z6342 u16 16) u80 80),Z2368,Z2368⟩,⟨Z3274,(R (R Z7399 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z923,Z4646,Z923,Z923⟩,⟨(R Z1657 u80 80),(R (R (R (R Z5469 u36 36) u56 56) u86 86) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2584,Z6752,Z2584,Z2584⟩,⟨Z3519,Z7519,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7646,(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R (R Z4714 u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1762,Z1762⟩,⟨(R Z2645 u116 116),(R (R Z6784 u16 16) u80 80),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z185,Z3833,Z185,Z185⟩,⟨Z1194,(R (R Z4849 u8 8) u36 36),Z1194,Z1194⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z5785 u36 36) u56 56) u120 120),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2938 121),(R (R Z7077 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z506,Z4144,Z506,Z506⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨(R u108 Z2267 108),Z6225,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3186,Z7248,Z3186,Z3186⟩⟩,⟨⟨Z707,Z4470,Z707,Z707⟩,⟨Z1545,(R (R Z5348 u56 56) u120 120),Z1545,Z1545⟩,⟨Z2404,Z6512,Z2404,Z2404⟩,⟨(R Z3316 u120 120),(R (R Z7435 u16 16) u80 80),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7688,Z35⟩,⟨Z1029,(R Z4761 u8 8),Z1029,Z1029⟩,⟨(R u108 Z1846 108),(R (R Z5583 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2732 101),Z6820,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z317,Z3879,Z317,Z317⟩,⟨Z1235,(R Z4875 u8 8),Z1235,Z1235⟩,⟨(R Z2140 u44 44),(R (R Z5853 u56 56) u120 120),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2956 57),Z7119,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4202,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),(R Z5151 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),(R (R Z6301 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3205,Z7282,Z3205,Z3205⟩⟩,⟨⟨Z770,Z4530,Z770,Z770⟩,⟨(R u27 Z1572 27),(R (R Z5408 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2437,(R Z6612 u104 104),Z2437,Z2437⟩,⟨Z3372,(R (R Z7456 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R Z7746 u104 104),(R u65 Z71 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4790 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z5660,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6846,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R Z3998 u8 8),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨Z1307,(R Z4911 u36 36),Z1307,Z1307⟩,⟨Z2168,Z5988,Z2168,Z2168⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7161,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,(R (R Z4298 u56 56) u120 120),Z618,Z618⟩,⟨Z1496,Z5176,Z1496,Z1496⟩,⟨(R Z2350 u38 38),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3257,Z7309,Z3257,Z3257⟩⟩,⟨⟨Z897,Z4590,Z897,Z897⟩,⟨(R Z1629 u16 16),(R (R (R Z5450 u56 56) u86 86) u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2532 121),Z6737,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3441,(R (R Z7486 u16 16) u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,Z7794,(R u65 Z129 65)⟩,⟨(R u6 Z1112 6),(R (R Z4811 u8 8) u86 86),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u37 Z1960 37),(R (R Z5747 u56 56) u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2855 u120 120),(R (R Z7038 u16 16) u80 80),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z466,(R Z4082 u36 36),Z466,Z466⟩,⟨(R u27 Z1377 27),Z5086,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2251 108),Z6145,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3137 121),(R (R Z7196 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z669,(R (R (R Z4356 u56 56) u86 86) u120 120),Z669,Z669⟩,⟨Z1513,(R Z5221 u86 86),Z1513,Z1513⟩,⟨Z2375,(R (R Z6348 u16 16) u80 80),Z2375,Z2375⟩,⟨Z3283,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3283,Z3283⟩⟩,⟨⟨(R Z930 u86 86),(R (R Z4660 u56 56) u120 120),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5474 u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2588 u116 116),Z6759,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3539,Z7526,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R Z7652 u104 104),(R u65 Z23 65)⟩,⟨(R u52 Z999 52),Z4730,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1787 u36 36),(R (R (R Z5503 u56 56) u86 86) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u52 Z2656 52),(R (R Z6790 u16 16) u80 80),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z189,Z3859,Z189,Z189⟩,⟨(R Z1198 u85 85),(R (R Z4860 u8 8) u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z5811 u56 56) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),Z7083,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z510,Z4154,Z510,Z510⟩,⟨(R u27 Z1399 27),Z5125,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2271 108),(R (R Z6235 u16 16) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3193,Z7255,Z3193,Z3193⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4486,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R Z1550 u86 86),Z5372,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2414,(R Z6540 u104 104),Z2414,Z2414⟩,⟨Z3322,(R (R Z7441 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7702,(R u1 Z39 1)⟩,⟨(R Z1038 u116 116),(R Z4766 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5596,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2748 u85 85),Z6826,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z326 u5 5),Z3883,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z4883 u8 8),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u108 Z2147 108),(R (R Z5869 u56 56) u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2975 121),Z7131,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z565,Z4226,Z565,Z565⟩,⟨Z1446,(R Z5155 u36 36),Z1446,Z1446⟩,⟨(R u101 Z2320 101),(R (R Z6305 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3210,(R (R Z7293 u16 16) u80 80),Z3210,Z3210⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4540 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1586 91),(R (R (R Z5427 u56 56) u86 86) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6625 u104 104),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3378,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7758,(R u1 Z91 1)⟩,⟨(R u21 Z1099 21),(R (R (R Z4795 u8 8) u56 56) u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),(R (R Z5676 u56 56) u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6855,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R Z4022 u8 8),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨Z1331,(R (R Z5038 u56 56) u120 120),Z1331,Z1331⟩,⟨(R Z2194 u44 44),Z6022,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3052,Z7174,Z3052,Z3052⟩⟩,⟨⟨(R Z640 u5 5),(R Z4318 u86 86),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1501,(R (R Z5183 u56 56) u120 120),Z1501,Z1501⟩,⟨(R Z2355 u38 38),(R (R Z6329 u16 16) u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3262,Z7347,Z3262,Z3262⟩⟩,⟨⟨Z905,Z4614,Z905,Z905⟩,⟨Z1643,(R (R Z5454 u36 36) u86 86),Z1643,Z1643⟩,⟨(R u52 Z2545 52),Z6742,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3456,Z7503,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3799,(R Z7807 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1150 21),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1970 37),(R Z5754 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2915 57),Z7050,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z478,(R (R Z4106 u56 56) u120 120),Z478,Z478⟩,⟨(R u91 Z1381 91),(R Z5093 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2255 108),(R (R Z6175 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3144 121),(R (R Z7201 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z677,(R (R Z4408 u56 56) u120 120),Z677,Z677⟩,⟨Z1518,(R (R Z5303 u56 56) u120 120),Z1518,Z1518⟩,⟨Z2379,Z6365,Z2379,Z2379⟩,⟨Z3296,(R (R Z7409 u16 16) u80 80),Z3296,Z3296⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4678 u56 56) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1712,(R Z5479 u86 86),Z1712,Z1712⟩,⟨Z2592,Z6765,Z2592,Z2592⟩,⟨Z3550,Z7536,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40226 ok40226)
