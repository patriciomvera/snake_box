import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s41224 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 70926889525345) (lf 6936696425724523053070) (lf 155655)) (node (lf 35736342732825) (lf 1116978478823964700) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298010295745849426076) (lf 1035913683719208988) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161194654) (lf 1071944679626792992) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7379454317793297612932) (lf 3227941) (lf 7231970434992514236436) (lf 7379454317793297612932)) (node (lf 11745419399) (lf 810743599766863918) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768226848834) (lf 105564659908672) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711999717) (lf 1112518864292118608) (lf 16711999717) (lf 16711999717))) (node (node (lf 117108525670533) (lf 3342673) (lf 8191093047033168429088) (lf 117108525670533)) (node (lf 12953428137) (lf 1144021520621748288) (lf 12953428137) (lf 12953428137)) (node (lf 6376005711) (lf 1117002666804641864) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712428351662) (lf 7231844327605877866504) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 8043618171440365453450) (lf 3219847) (lf 114361826410556) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 1144050654123114616) (lf 12953526453) (lf 12953526453)) (node (lf 14967038103) (lf 999876089398845452) (lf 14967038103) (lf 14967038103)) (node (lf 1693419988264583224) (lf 7231817308207136849932) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1335435) (lf 3416479) (lf 103363622961166) (lf 1335435)) (node (lf 123708011454623) (lf 1008913529518686238) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 1144008873956327454) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 999889283538378788) (lf 6913040483) (lf 6913040483))) (node (node (lf 9961593105864873598982) (lf 3440943) (lf 8707800032884510294036) (lf 9961593105864873598982)) (node (lf 12416524453) (lf 954862086377865268) (lf 12416524453) (lf 12416524453)) (node (lf 1477224663142154248) (lf 1117010366875762774) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1925227) (lf 15972884590) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3277151) (lf 108862389141536) (lf 10268893331)) (node (lf 33538661720085) (lf 116557561593940) (lf 33538661720085) (lf 33538661720085)) (node (lf 14966972559) (lf 1144052852273938544) (lf 14966972559) (lf 14966972559)) (node (lf 2056437) (lf 7674692286165279014920) (lf 2056437) (lf 2056437))) (node (node (lf 103914386186389) (lf 94568201674776) (lf 8781587035567761784900) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 7895918118056491204636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14295834777) (lf 9530433550) (lf 14295834777) (lf 14295834777)) (node (lf 17114816747) (lf 7231862344203410636812) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 8191291195521168441358) (lf 7231862348606289805445)) (node (lf 319523) (lf 954855489308098600) (lf 319523) (lf 319523)) (node (lf 11806492703664705568800) (lf 1135001675372658728) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13134604257418382426148) (lf 13154312260) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1712265) (lf 3506491) (lf 90170288537626) (lf 1712265)) (node (lf 15906218149) (lf 878307492936286266) (lf 15906218149) (lf 15906218149)) (node (lf 13490495625) (lf 1144050656337707128) (lf 13490495625) (lf 13490495625)) (node (lf 1639371844329750628) (lf 7231754255613330292744) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 31337759285257) (lf 3539303) (lf 8781713116566119088160) (lf 31337759285257)) (node (lf 9002839869819446395028) (lf 1144031962425442390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107619411) (lf 1112496869227397128) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 114358336749576) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165839) (lf 83572212760600) (lf 129755660517446) (lf 52229017165839)) (node (lf 68723570860061) (lf 1008900885000749084) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107586587) (lf 1062930883168067604) (lf 6107586587) (lf 6107586587)) (node (lf 139104664527037) (lf 882782501369053196) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355835527) (lf 3424537) (lf 7231817312605183361044) (lf 13355835527)) (node (lf 125906229469349) (lf 107215270019136) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 837768498280611892) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 999907976914124870) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 46730922074131) (lf 3342661) (lf 891797397205205018) (lf 46730922074131)) (node (lf 61027123585039) (lf 963875882702389312) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925327) (lf 9371846814931498893376) (lf 1925327) (lf 1925327)) (node (lf 69826572574767) (lf 5682263782215928414216) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416458905) (lf 3539313) (lf 8191291207615796346916) (lf 12416458905)) (node (lf 1564839) (lf 1135032463510175844) (lf 1564839) (lf 1564839)) (node (lf 14295916741) (lf 74775381598216) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 7674485122781442850828) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592731) (lf 878300893853155356) (lf 1062963869859545168) (lf 122608365592731)) (node (lf 139100906021037) (lf 864776897878818844) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909938719) (lf 738678303241830432) (lf 52232909938719) (lf 52232909938719)) (node (lf 1148555360443547838) (lf 999876091680899084) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 548883) (lf 70926621089857) (lf 87970459942926) (lf 548883)) (node (lf 10625612834976808796184) (lf 1144000076588236828) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 9298275991627431346204) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 135800424497184) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3375401) (lf 107762072190996) (lf 1155085)) (node (lf 1384489) (lf 900827139535339566) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 1026930677746794568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999657) (lf 114361222824016) (lf 16711999657) (lf 16711999657))) (node (node (lf 7822122132367603810436) (lf 3473749) (lf 7231970441589584003104) (lf 7822122132367603810436)) (node (lf 105564794618024) (lf 1026930675532202056) (lf 105564794618024) (lf 105564794618024)) (node (lf 7449731143) (lf 1144030862041284692) (lf 7449731143) (lf 7449731143)) (node (lf 70926084186193) (lf 8191075019440519381000) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 18143888236557) (lf 3441021) (lf 12617515068) (lf 18143888236557)) (node (lf 12953526441) (lf 774704908015468568) (lf 12953526441) (lf 12953526441)) (node (lf 16711868629) (lf 1071955127001006092) (lf 16711868629) (lf 16711868629)) (node (lf 2039993) (lf 8781343810401557757964) (lf 2039993) (lf 2039993)))) (node (node (node (lf 1597603) (lf 3547567) (lf 7674728318260832927758) (lf 1597603)) (node (lf 12953329821) (lf 1116979578335592478) (lf 12953329821) (lf 12953329821)) (node (lf 17114325167) (lf 1008893185466564638) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 1071955128611618852) (lf 15772459235) (lf 15772459235))) (node (node (lf 1171597) (lf 3473717) (lf 129752305074196) (lf 1171597)) (node (lf 12416524453) (lf 1026919680415924276) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 123156845953120) (lf 13490512069) (lf 13490512069)) (node (lf 8255299691) (lf 2023552) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671546515) (lf 3514795) (lf 114359947362336) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 1135023663659057236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396716473473078771784) (lf 98417297514532) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056439) (lf 7674728314962298044424) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 878300893584719896) (lf 130855037943876) (lf 6936696433977169445004)) (node (lf 138001528610971) (lf 9371657643955939688476) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711950489) (lf 98415821193230) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 8781388846397831544844) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617319431) (lf 3293455) (lf 122055320911886) (lf 2617319431)) (node (lf 15235080355) (lf 92368305782824) (lf 15235080355) (lf 15235080355)) (node (lf 12953559225) (lf 7379562412976084877352) (lf 12953559225) (lf 12953559225)) (node (lf 130307497681093) (lf 1062957276212330564) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1812111379) (lf 3309885) (lf 103364428267546) (lf 1812111379)) (node (lf 103915460010125) (lf 1026922978950807610) (lf 103915460010125) (lf 103915460010125)) (node (lf 745551) (lf 9371954891426951331886) (lf 745551) (lf 745551)) (node (lf 139104127590573) (lf 8190984947447971807240) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 103365099356196) (lf 10330428896601853558792)) (node (lf 417831) (lf 123158389456992) (lf 417831) (lf 417831)) (node (lf 14698586323) (lf 936823497270362120) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 936823497874341896) (lf 8389566549) (lf 8389566549))) (node (node (lf 52231030431759) (lf 1135014318682636312) (lf 999907977518104646) (lf 52231030431759)) (node (lf 68723570810909) (lf 1144008873822109724) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846151899) (lf 1071955127537877012) (lf 16846151899) (lf 16846151899)) (node (lf 139105000063164) (lf 8707754992490189996044) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1122313) (lf 3162395) (lf 693635715065659412) (lf 1122313)) (node (lf 8412526040113757855906) (lf 123158389948512) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910847266882) (lf 864793394579767354) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 61029808136231) (lf 1112519963132674118) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46731190542357) (lf 3342663) (lf 8781587012478017601562) (lf 46731190542357)) (node (lf 12819226767) (lf 1026926277485690944) (lf 12819226767) (lf 12819226767)) (node (lf 1925339) (lf 9298167925027583557696) (lf 1925339) (lf 1925339)) (node (lf 110620845065368920025317422) (lf 7305577260705321746440) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 32437673631771) (lf 3473779) (lf 129753378816036) (lf 32437673631771)) (node (lf 2023575) (lf 126456924340326) (lf 2023575) (lf 2023575)) (node (lf 16443416725) (lf 806229005090111500) (lf 16443416725) (lf 16443416725)) (node (lf 2023543) (lf 639588121490604044) (lf 2023543) (lf 2023543))) (node (node (lf 8191075032088930599054) (lf 878307490923020316) (lf 14899216478) (lf 8191075032088930599054)) (node (lf 139101174472885) (lf 9298059818845317169180) (lf 139101174472885) (lf 139101174472885)) (node (lf 105784551419033653416149022) (lf 891800691847618592) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841393) (lf 5903624714399380570126) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1204357) (lf 116061638501487749844697152) (lf 720654014295048206) (lf 1204357)) (node (lf 10625756967207516209176) (lf 107213927727134) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 810742501530304542) (lf 4228341791) (lf 4228341791)) (node (lf 70925010214945) (lf 936838887815667748) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 17985404941) (lf 3506473) (lf 7674737328758622568468) (lf 17985404941)) (node (lf 1333088032240467976) (lf 95666840666158) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8486430125394151096454) (lf 963886880033259604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369576617) (lf 14899634270) (lf 15369576617) (lf 15369576617))) (node (node (lf 7822230220957885309060) (lf 3408215) (lf 7305793446681575456800) (lf 7822230220957885309060)) (node (lf 417827) (lf 1117002671837872200) (lf 417827) (lf 417827)) (node (lf 7449731087) (lf 1117015860944175200) (lf 7449731087) (lf 7449731087)) (node (lf 1007733) (lf 7305649318299359805448) (lf 1007733) (lf 1007733))) (node (node (lf 33537051025421) (lf 3383707) (lf 7674737355146901635140) (lf 33537051025421)) (node (lf 16711622825) (lf 94568201453592) (lf 16711622825) (lf 16711622825)) (node (lf 15101255833) (lf 806232303759261710) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 7231844329804901122060) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 882783600880680974) (lf 11074084997)) (node (lf 15100813465) (lf 1144021518340046878) (lf 15100813465) (lf 15100813465)) (node (lf 70922862583869) (lf 1144001175227334686) (lf 70922862583869) (lf 70922862583869)) (node (lf 1876069) (lf 12617932860) (lf 1876069) (lf 1876069))) (node (node (lf 1712271) (lf 3408183) (lf 8781650059574266019860) (lf 1712271)) (node (lf 12416524425) (lf 107214464221236) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614601) (lf 1117018063457157220) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726115) (lf 129750962896947) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429642887) (lf 3391845) (lf 936836692013875232) (lf 14429642887)) (node (lf 134702591025317) (lf 1008923973604081750) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513271053890756680) (lf 806222407751811080) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056403) (lf 8781532959386884407304) (lf 2056403) (lf 2056403))) (node (node (lf 846763051944411276) (lf 900827138058944536) (lf 8781713136357328388164) (lf 846763051944411276)) (node (lf 1126003273486450842) (lf 9297915703657241051164) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117015867253227672) (lf 1112496870032703508) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68727732019261) (lf 8781496932788888633356) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4764852231) (lf 3178773) (lf 8707863079980758712334) (lf 4764852231)) (node (lf 55528088969251) (lf 1135014319756378152) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194305118368) (lf 9371954888128416448552) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 936857586157355078) (lf 15906676933) (lf 15906676933))) (node (node (lf 82814444134824463330082835) (lf 3408193) (lf 8191237158922709663770) (lf 82814444134824463330082835)) (node (lf 1062952877763625100) (lf 1116999922454822970) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1486246157188972610) (lf 1144013269855240244) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1135037413930401964) (lf 5903597689503081414664) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268893333) (lf 3260783) (lf 8707745998485074772004) (lf 10268893333)) (node (lf 1515699) (lf 1135030264486920288) (lf 1515699) (lf 1515699)) (node (lf 8043744303020015894674) (lf 9127780360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 9127854088) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014166282395) (lf 878288799225069596) (lf 122059750096976) (lf 105014166282395)) (node (lf 11658900736126696718364) (lf 810733702350274588) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1126021967331868826) (lf 936833392875012122) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457138711704186634747966) (lf 8191291194421656813580) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1188989885655097350) (lf 3293467) (lf 87970862596116) (lf 1188989885655097350)) (node (lf 8412526040113757855876) (lf 11543863408) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377247941) (lf 1008908582655885370) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911075) (lf 13960110160) (lf 16040911075) (lf 16040911075))) (node (node (lf 10182981046451145187346) (lf 3244363) (lf 130852219371546) (lf 10182981046451145187346)) (node (lf 131404458745999) (lf 105562445316160) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432133) (lf 1135012667536048192) (lf 14027432133) (lf 14027432133)) (node (lf 140203773485231) (lf 8781316786604770230280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10404368998033204142098) (lf 3375481) (lf 8781650068370359042084) (lf 10404368998033204142098)) (node (lf 3825639449) (lf 136348770959472) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 806234502648332300) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 7305577262904345001996) (lf 974935) (lf 974935))) (node (node (lf 8191210140077751713934) (lf 963856091493089308) (lf 8781713150650979549278) (lf 8191210140077751713934)) (node (lf 103915996946589) (lf 8265105201110486532124) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862871) (lf 936836691409895456) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808609) (lf 81373390077966) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 8191093037137563779086) (lf 1204359)) (node (lf 10805829785) (lf 900806796221415454) (lf 10805829785) (lf 10805829785)) (node (lf 12953575611) (lf 1008900885134966814) (lf 12953575611) (lf 12953575611)) (node (lf 123710025113761) (lf 11006271524) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1215997190170861574) (lf 3244331) (lf 8781541973183208931348) (lf 1215997190170861574)) (node (lf 92919941079177) (lf 864790093830291508) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 1135023665873649748) (lf 44535120453701) (lf 44535120453701)) (node (lf 126459139653800) (lf 15838666860) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1677910023) (lf 3539287) (lf 8707745996286051516448) (lf 1677910023)) (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 14966972615) (lf 9372063005305799114848) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 8781388844198808289288) (lf 1007667) (lf 1007667))) (node (node (lf 33537050976269) (lf 125353654517827) (lf 891820486949388356) (lf 33537050976269)) (node (lf 4228358203) (lf 9371954879332323426328) (lf 4228358203) (lf 4228358203)) (node (lf 15101239497) (lf 891811142040076302) (lf 15101239497) (lf 15101239497)) (node (lf 17114833147) (lf 8191075021639542636556) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 8707754993589701623822) (lf 13221601413)) (node (lf 1335331) (lf 837761898996252712) (lf 1335331) (lf 1335331)) (node (lf 70922862534689) (lf 954857690277511208) (lf 70922862534689) (lf 70922862534689)) (node (lf 64328745918533) (lf 936856486645727300) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 14027071629) (lf 3522871) (lf 7231844337501482516506) (lf 14027071629)) (node (lf 163834346553378) (lf 1135014320561684532) (lf 163834346553378) (lf 163834346553378)) (node (lf 14027399365) (lf 136350985551984) (lf 14027399365) (lf 14027399365)) (node (lf 1126030764565946594) (lf 5460866824533992112136) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 13745439023113) (lf 3408231) (lf 10738466848) (lf 13745439023113)) (node (lf 134702322458773) (lf 117660831318102) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 806234502379896840) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 8191246156226359771144) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165851) (lf 1008889885857701912) (lf 8707800060372300988486) (lf 52229017165851)) (node (lf 35738222026781) (lf 864785696924631068) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794139) (lf 1112503467102568468) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619436) (lf 107761535320076) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 11208302727) (lf 3293461) (lf 1062927585975828494) (lf 11208302727)) (node (lf 1315106070263537698) (lf 98967590363188) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 680003) (lf 900815594529030190) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 13289021510) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403111059) (lf 3178821) (lf 7674737332057157451802) (lf 10403111059)) (node (lf 4228243471) (lf 900825487919087680) (lf 4228243471) (lf 4228243471)) (node (lf 1925325) (lf 1144016568390123578) (lf 1925325) (lf 1925325)) (node (lf 62129856929895) (lf 78074452492296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 101715094446217) (lf 3375473) (lf 8191246171619522560036) (lf 101715094446217)) (node (lf 2023609) (lf 125357412712548) (lf 2023609) (lf 2023609)) (node (lf 1531287650685304900) (lf 1071931485487259656) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114357) (lf 5903597691702104670220) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421577519247) (lf 107213927710748) (lf 8707863116264642429008) (lf 87421577519247)) (node (lf 103916399665325) (lf 7379562406379015110684) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034719) (lf 1062947928685772826) (lf 53332690034719) (lf 53332690034719)) (node (lf 140204578824383) (lf 129751768203276) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10268778629) (lf 3211553) (lf 7305649324896429572116) (lf 10268778629)) (node (lf 6912598055) (lf 138550008963196) (lf 6912598055) (lf 6912598055)) (node (lf 8412670170696942895236) (lf 1135009372222488634) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 999913478498795600) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 3178833) (lf 7231862355198526914592) (lf 99516071190675)) (node (lf 1433773) (lf 1116999922857476160) (lf 1433773) (lf 1433773)) (node (lf 13758931085) (lf 9372081002112122585152) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712696983758) (lf 8191047997842755108872) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 120407194820755) (lf 3473785) (lf 7305793462074738245692) (lf 120407194820755)) (node (lf 8120705081) (lf 139647305891952) (lf 8120705081) (lf 8120705081)) (node (lf 12618104422856248573974) (lf 9395658764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023639) (lf 8707529812508821061644) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793629) (lf 1026927927893983260) (lf 53328528793629) (lf 53328528793629)) (node (lf 7084401006900703232156) (lf 1008892085954936860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699579551) (lf 10738393120) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023611969) (lf 7231817309306648477710) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 286727) (lf 70926889525313) (lf 7231844330904412749838) (lf 286727)) (node (lf 53328528777241) (lf 1116999920441557020) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808193998979228) (lf 1116978477548830748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161129118) (lf 1071955128343183392) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1155211) (lf 3260709) (lf 103364025614356) (lf 1155211)) (node (lf 15503581351) (lf 864786795295408174) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 1116998272247857216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023753) (lf 1071971068510322768) (lf 15504023753) (lf 15504023753))) (node (node (lf 117110136348821) (lf 3375445) (lf 8707601881097975398432) (lf 117110136348821)) (node (lf 1417385) (lf 954873081494143048) (lf 1417385) (lf 1417385)) (node (lf 7449747535) (lf 1135017065582559304) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202605) (lf 7305631303900850290696) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 8043618172539877081226) (lf 3375485) (lf 122058407919676) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 1144050657881211000) (lf 12416622761) (lf 12416622761)) (node (lf 14430036119) (lf 999897532962947084) (lf 14430036119) (lf 14430036119)) (node (lf 1693423836756623416) (lf 7674539165976971395084) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1597579) (lf 3449251) (lf 8781496933888400261134) (lf 1597579)) (node (lf 10805813401) (lf 1026907585788018718) (lf 10805813401) (lf 10805813401)) (node (lf 12819325087) (lf 9297942726354516951070) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 999897534573559844) (lf 7181475939) (lf 7181475939))) (node (node (lf 11745353871) (lf 3375413) (lf 8781587009179482718228) (lf 11745353871)) (node (lf 11342749833) (lf 954870335466537012) (lf 11342749833) (lf 11342749833)) (node (lf 1477224663142137864) (lf 1135024765385277526) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7449976939) (lf 16577839214) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3318163) (lf 8707755003485306273824) (lf 10671562903)) (node (lf 64324987297813) (lf 116561319690324) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040714383) (lf 9372081032898448162936) (lf 16040714383) (lf 16040714383)) (node (lf 2007267) (lf 103363220307976) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186381) (lf 107213927677976) (lf 936856483223175236) (lf 103914386186381)) (node (lf 105016045559963) (lf 8264852999531353325596) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711852185) (lf 16577052686) (lf 16711852185) (lf 16711852185)) (node (lf 17114816731) (lf 7305649320498383061004) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1105927) (lf 3211535) (lf 8707800029585975410702) (lf 1105927)) (node (lf 811043) (lf 963862688562855976) (lf 811043) (lf 811043)) (node (lf 12953575613) (lf 1144008874627416104) (lf 12953575613) (lf 12953575613)) (node (lf 15906676963) (lf 16577495108) (lf 15906676963) (lf 15906676963))) (node (node (lf 1712289) (lf 3522875) (lf 8191093043734633545754) (lf 1712289)) (node (lf 12684992653) (lf 900827140340645946) (lf 12684992653) (lf 12684992653)) (node (lf 1712329) (lf 1144052855360962684) (lf 1712329) (lf 1712329)) (node (lf 1639378441600868458) (lf 7305541231908302716936) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 31338296188937) (lf 3178861) (lf 1062937481580478496) (lf 31338296188937)) (node (lf 9002857884217955877012) (lf 1144031966183538774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151123) (lf 891811141637423112) (lf 5839151123) (lf 5839151123)) (node (lf 8121131093) (lf 8191291192222633558024) (lf 8121131093) (lf 8121131093))) (node (node (lf 17044242358287) (lf 107212585173016) (lf 130855172161606) (lf 17044242358287)) (node (lf 35738221977629) (lf 94568469889052) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255135771) (lf 1062947928283119636) (lf 8255135771) (lf 8255135771)) (node (lf 139105000128748) (lf 7674737324360576057356) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 13355901063) (lf 3473689) (lf 7674539170375017906196) (lf 13355901063)) (node (lf 125906229502117) (lf 109964250415176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 864790096044884020) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 1062958375723958342) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 29139004465171) (lf 3162439) (lf 114359544709146) (lf 29139004465171)) (node (lf 11142328850567594819598) (lf 963877535526600768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695883) (lf 9371900858127027437632) (lf 1695883) (lf 1695883)) (node (lf 61030076833839) (lf 5903624711100845686792) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12416393353) (lf 3359091) (lf 8781587017975575740452) (lf 12416393353)) (node (lf 1564823) (lf 1144039659006836836) (lf 1564823) (lf 1564823)) (node (lf 14295916693) (lf 135798813884424) (lf 14295916693) (lf 14295916693)) (node (lf 16443547829) (lf 78074720927756) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218043535) (lf 837755301926486044) (lf 1071971069114302544) (lf 122606218043535)) (node (lf 139100906021021) (lf 7896107269240841109532) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825364451359) (lf 806234503990509600) (lf 69825364451359) (lf 69825364451359)) (node (lf 1148553160883421374) (lf 8781713105571002810380) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1161964990027153414) (lf 70926620958785) (lf 8191075022739054264334) (lf 1161964990027153414)) (node (lf 10625756950164884652056) (lf 1144021518205829148) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 9372062967922403770396) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329681) (lf 846766893926080548) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 17985404941) (lf 3408169) (lf 8191237155624174780436) (lf 17985404941)) (node (lf 22542605918217) (lf 954858787842981934) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 109962706419784) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503794345) (lf 114357800198224) (lf 15503794345) (lf 15503794345))) (node (node (lf 7822230220957885309074) (lf 3490133) (lf 7305757417884556427296) (lf 7822230220957885309074)) (node (lf 1466419) (lf 109960491827272) (lf 1466419) (lf 1466419)) (node (lf 5302181903) (lf 1008923971792142422) (lf 5302181903) (lf 5302181903)) (node (lf 1657395039200723052) (lf 8781370829800298774536) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 33537319477275) (lf 3506557) (lf 8781650081564498575420) (lf 33537319477275)) (node (lf 12953526425) (lf 9297861658262689251352) (lf 12953526425) (lf 12953526425)) (node (lf 14430150809) (lf 1071933685114978316) (lf 14430150809) (lf 14430150809)) (node (lf 2056315) (lf 693631317019148300) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 107761669537806) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 1134993976845107230) (lf 15100813469) (lf 15100813469)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 90168543830052) (lf 15369789603) (lf 15369789603))) (node (node (lf 1171593) (lf 3506485) (lf 130851816718356) (lf 1171593)) (node (lf 11342749833) (lf 1026927929504596020) (lf 11342749833) (lf 11342749833)) (node (lf 110514274869385) (lf 1117015864433901664) (lf 110514274869385) (lf 110514274869385)) (node (lf 909419) (lf 1062971569863491678) (lf 909419) (lf 909419))) (node (node (lf 14429642899) (lf 3309923) (lf 8191291205416773091360) (lf 14429642899)) (node (lf 103916265447589) (lf 1135023667417153620) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513262256791076936) (lf 114361222750288) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023651) (lf 107761266884616) (lf 2023651) (lf 2023651))) (node (node (lf 720662262378037388) (lf 864774700667502616) (lf 13154385988) (lf 720662262378037388)) (node (lf 855787295844221082) (lf 774711505353768988) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711753881) (lf 78073916481550) (lf 16711753881) (lf 16711753881)) (node (lf 9372081034554964132026) (lf 738667313292935180) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4764803079) (lf 3326223) (lf 129751902421006) (lf 4764803079)) (node (lf 1017911383462019235) (lf 107213658914856) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557171361) (lf 8265006128515753967656) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497681061) (lf 1071964475467087940) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5570207763) (lf 3326269) (lf 846761400931418138) (lf 5570207763)) (node (lf 130304812884133) (lf 102263910432826) (lf 130304812884133) (lf 130304812884133)) (node (lf 876623) (lf 7379562419573154644020) (lf 876623) (lf 876623)) (node (lf 1135037413930598604) (lf 8781280757807751200776) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10330428900450345598984) (lf 3342701) (lf 846766898489557028) (lf 10330428900450345598984)) (node (lf 417815) (lf 1117015862219309152) (lf 417815) (lf 417815)) (node (lf 14295916691) (lf 1112503466297262088) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 122054918258696) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550798358) (lf 1143997877564981272) (lf 8781713137456840015942) (lf 86441664369572614550798358)) (node (lf 11658630518499585720348) (lf 7379481341585722294300) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 14967070875) (lf 806234503587856410) (lf 14967070875) (lf 14967070875)) (node (lf 139104597409980) (lf 8781541968785162420236) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 40134925950983) (lf 3195163) (lf 7231844334202947633172) (lf 40134925950983)) (node (lf 8412490009117514285188) (lf 125355869429860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1459212463588810818) (lf 900822191598796858) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 13208400242012121219110) (lf 108860241657907) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 46732801155093) (lf 3490121) (lf 936833393478991898) (lf 46732801155093)) (node (lf 16040583343) (lf 1026927930309902400) (lf 16040583343) (lf 16040583343)) (node (lf 1794187) (lf 9371954901322555981888) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332567638062) (lf 7674512142180183867400) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 50031738740763) (lf 3506547) (lf 130852890460196) (lf 50031738740763)) (node (lf 9076653869361316282518) (lf 1135033563021803622) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1098995421161226388) (lf 720652909616037900) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 991351) (lf 5903624713299868942348) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843104918) (lf 900805696709787676) (lf 130857722298476) (lf 8191210140627843104918)) (node (lf 106115557073053) (lf 9371846795140289593372) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664121374) (lf 891811143248035872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841377) (lf 6051198666989325418510) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 7305649321597894688782) (lf 1335429)) (node (lf 10805829789) (lf 810734803673841694) (lf 10805829789) (lf 10805829789)) (node (lf 8523341883) (lf 837764099294576670) (lf 8523341883) (lf 8523341883)) (node (lf 1585337444088922144) (lf 936847139790258212) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 11611119757) (lf 3522857) (lf 108861583835156) (lf 11611119757)) (node (lf 10920724715757726105608) (lf 107214061568046) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8486466154191170060422) (lf 1008922876307046484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711753897) (lf 16577708126) (lf 16711753897) (lf 16711753897))) (node (node (lf 1237015) (lf 3424599) (lf 7674728328156437577760) (lf 1237015)) (node (lf 417811) (lf 1135017066589290568) (lf 417811) (lf 417811)) (node (lf 14027448519) (lf 1135030259722092640) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 7674584199774221926408) (lf 958547) (lf 958547))) (node (node (lf 18143888187405) (lf 3408255) (lf 108864805060676) (lf 18143888187405)) (node (lf 16711622809) (lf 7379481339386699038744) (lf 16711622809) (lf 16711622809)) (node (lf 16711868617) (lf 806234502782550030) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 7305631306099873546252) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 7674737325460087685134) (lf 13221568645)) (node (lf 123708011454617) (lf 107213927809064) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862583841) (lf 9372080983420424912926) (lf 70922862583841) (lf 70922862583841)) (node (lf 59930162520133) (lf 999902477677985843) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1155209) (lf 3424567) (lf 8781713109969049321492) (lf 1155209)) (node (lf 163831125229602) (lf 1116991672963498036) (lf 163831125229602) (lf 163831125229602)) (node (lf 1646791) (lf 1135032461966671972) (lf 1646791) (lf 1646791)) (node (lf 16846266603) (lf 129750962987116) (lf 16846266603) (lf 16846266603))) (node (node (lf 7895918115861830975622) (lf 3457381) (lf 122056528871456) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 1008923977362178134) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 806225706286743560) (lf 15101206733) (lf 15101206733)) (node (lf 2056371) (lf 882780302345797640) (lf 2056371) (lf 2056371))) (node (node (lf 846764701413179532) (lf 954846693215076376) (lf 1071964472044535876) (lf 846764701413179532)) (node (lf 1126004372998078618) (lf 783720903631814684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117010369560772760) (lf 891811142442729492) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889558125) (lf 846753704350023692) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764917767) (lf 3195157) (lf 8781650056275731136526) (lf 4764917767)) (node (lf 55528894308389) (lf 1144006673658003496) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 1116985074618597416) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 936857582130823238) (lf 15906676901) (lf 15906676901))) (node (node (lf 10134659219) (lf 3440961) (lf 8707745992987516633114) (lf 10134659219)) (node (lf 1433647) (lf 1135009370007896122) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 9372062981116543303732) (lf 1695949) (lf 1695949)) (node (lf 9298226494919463764140) (lf 6051171642093026263048) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780631) (lf 3285391) (lf 8781532974780047196196) (lf 10805780631)) (node (lf 1564857) (lf 1144037459983581280) (lf 1564857) (lf 1564857)) (node (lf 1744981) (lf 16577003528) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 999873892657643528) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326811) (lf 756690508633669660) (lf 129756331606096) (lf 122606352326811)) (node (lf 106115557187765) (lf 9371756723147742019612) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 10335182874) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 8781587004781436207116) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1188989886728839174) (lf 3440927) (lf 8707583860102396117012) (lf 1188989886728839174)) (node (lf 1368103) (lf 13087637616) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1026922981165400122) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007367) (lf 13959618640) (lf 15504007367) (lf 15504007367))) (node (node (lf 10182981059645284720658) (lf 3260747) (lf 10335813658) (lf 10182981059645284720658)) (node (lf 1071961176664227982) (lf 105560633008192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906513101) (lf 1144019866925006912) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452495) (lf 7305604282303086018568) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10404369013426501156891) (lf 3408249) (lf 999889285820432420) (lf 10404369013426501156891)) (node (lf 8120639541) (lf 136352529055856) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856248672326) (lf 1112496869495832588) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2040055) (lf 7674512144379207122956) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 1008892087766876188) (lf 1062971566440939614) (lf 1318945)) (node (lf 139100905971885) (lf 963856089681149980) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862863) (lf 1112503467907874848) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023808577) (lf 8191020979543525720078) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 8781388847497343172622) (lf 1335431)) (node (lf 106113677910169) (lf 963857191004717086) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 1026915283644481566) (lf 12953575599) (lf 12953575599)) (node (lf 15101206689) (lf 12013830180) (lf 15101206689) (lf 15101206689))) (node (node (lf 1216014782356905990) (lf 3309867) (lf 891794098670321684) (lf 1216014782356905990)) (node (lf 11342766245) (lf 878307492533633076) (lf 11342766245) (lf 11342766245)) (node (lf 40136939708425) (lf 1144030865128407124) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117019166727536808) (lf 16577822828) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 5838675991) (lf 3359067) (lf 8781532972581023940640) (lf 5838675991)) (node (lf 1466515) (lf 963886877818667092) (lf 1466515) (lf 1466515)) (node (lf 16040714439) (lf 9372081019704308629600) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 738665114269679624) (lf 811091) (lf 811091))) (node (node (lf 88521223397525) (lf 702645114081869848) (lf 114362363281476) (lf 88521223397525)) (node (lf 4094124059) (lf 1143997876692451352) (lf 4094124059) (lf 4094124059)) (node (lf 16711950549) (lf 891790799531458574) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 8707583855704349605900) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074183301) (lf 3260685) (lf 8781541969884674048014) (lf 11074183301)) (node (lf 2617548835) (lf 864783496760524840) (lf 2617548835) (lf 2617548835)) (node (lf 11806208975238779568160) (lf 1008900885806055464) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 59930162274341) (lf 1112503470323793988) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1712269) (lf 3359035) (lf 7674566195271317061658) (lf 1712269)) (node (lf 1342130966965370914) (lf 1144013270727770164) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027399365) (lf 138550008840304) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 5682227753418909384712) (lf 1941613) (lf 1941613))) (node (node (lf 18143619768329) (lf 3424615) (lf 8707863089876363362336) (lf 18143619768329)) (node (lf 6936804533563976614036) (lf 1117010364661170262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1112479277041090568) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 8707754990291166740488) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022421519) (lf 1008913529116033048) (lf 8781587036667273412678) (lf 18144022421519)) (node (lf 68723839311931) (lf 900814493943660572) (lf 68723839311931) (lf 68723839311931)) (node (lf 6376087635) (lf 9932529684) (lf 6376087635) (lf 6376087635)) (node (lf 14020102025499227619388) (lf 8191237151226128269324) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13355786375) (lf 3326229) (lf 1071934785230585870) (lf 13355786375)) (node (lf 1315106070263562277) (lf 107214464712756) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 811075) (lf 1008901985586118702) (lf 811075) (lf 811075)) (node (lf 134706081079493) (lf 13288529990) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14161240211) (lf 3195205) (lf 108861986488346) (lf 14161240211)) (node (lf 7449600047) (lf 900827140743299136) (lf 7449600047) (lf 7449600047)) (node (lf 1679499) (lf 8265042170506912530496) (lf 1679499) (lf 1679499)) (node (lf 69826572574827) (lf 8190993954647226564616) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268876937) (lf 3441009) (lf 8781541981979301953572) (lf 10268876937)) (node (lf 1564851) (lf 1117018061242564708) (lf 1564851) (lf 1564851)) (node (lf 1531287650685304852) (lf 1071955126732570632) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549861) (lf 6051171644292049518604) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076311) (lf 783712106397941788) (lf 8781650092559614853200) (lf 122606218076311)) (node (lf 103916399665309) (lf 7822284264148849655836) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825498701911) (lf 1071955127940530202) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 130851279847436) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11342520453) (lf 3277089) (lf 7674584206371291693076) (lf 11342520453)) (node (lf 15503532199) (lf 138551552737404) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 1144016571477246010) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 999913474472263760) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 3211601) (lf 7305649331493499338784) (lf 99516339658901)) (node (lf 12953444521) (lf 1135012668542779456) (lf 12953444521) (lf 12953444521)) (node (lf 15906480269) (lf 963880278936961096) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712696983726) (lf 693629117995892744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6862900449933387776138) (lf 3506553) (lf 107764756545596) (lf 6862900449933387776138)) (node (lf 3825541145) (lf 139651063988336) (lf 3825541145) (lf 3825541145)) (node (lf 14967038163) (lf 12013633548) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 8781316788803793485836) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749209) (lf 1035913685531148316) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697964) (lf 9150593952646429409308) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699514015) (lf 16577200160) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889590897) (lf 84671925010446) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 548871) (lf 70926889394241) (lf 7305631307199385174030) (lf 548871)) (node (lf 53330676293661) (lf 1134992877333479452) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 1134992876326748188) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 87969520574496) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1171595) (lf 3309861) (lf 7305793440084505690132) (lf 1171595)) (node (lf 15503515783) (lf 878307492130979886) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 963880282963492936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023721) (lf 1112519963803762768) (lf 15504023721) (lf 15504023721))) (node (node (lf 117110136283269) (lf 3391829) (lf 8781388857392947822624) (lf 117110136283269)) (node (lf 1581229) (lf 954873085252239432) (lf 1581229) (lf 1581229)) (node (lf 5436465167) (lf 1144024264971518024) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946257) (lf 7674566185375712411656) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286173) (lf 3391869) (lf 129754989428796) (lf 1286173)) (node (lf 12416622745) (lf 1144052853146370172) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 1062947927746248716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 84671790792716) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335443) (lf 3482023) (lf 846754803861651470) (lf 1335443)) (node (lf 106113677893785) (lf 86870747643934) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 7379508364282998194206) (lf 17114325179) (lf 17114325179)) (node (lf 106993846205060452603936802) (lf 1062947929356861476) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 13892837519) (lf 3391797) (lf 936830094944108564) (lf 13892837519)) (node (lf 1384613) (lf 963869285632622644) (lf 1384613) (lf 1384613)) (node (lf 114912455614661) (lf 1144031964640034902) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255283307) (lf 1048627) (lf 8255283307) (lf 8255283307))) (node (node (lf 10268893319) (lf 3342687) (lf 8781541979780278698016) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 1117009265149542484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 98415418466312) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 8781496930589865377800) (lf 2007251) (lf 2007251))) (node (node (lf 103914654638229) (lf 783709907374686232) (lf 122058944790596) (lf 103914654638229)) (node (lf 138001528627387) (lf 711654510547943452) (lf 138001528627387) (lf 138001528627387)) (node (lf 16711950537) (lf 1071955127135223822) (lf 16711950537) (lf 16711950537)) (node (lf 17114816699) (lf 7674584201973245181964) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 8781587005880947834894) (lf 1006706695)) (node (lf 11208532131) (lf 1008898684836642856) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 7896044225443127574568) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789637) (lf 999906881429028932) (lf 15369789637) (lf 15369789637))) (node (node (lf 936836692953890952) (lf 3178813) (lf 738675009874329626) (lf 936836692953890952)) (node (lf 15906349229) (lf 963872584167505978) (lf 15906349229) (lf 15906349229)) (node (lf 14027399305) (lf 7379562416274619760686) (lf 14027399305) (lf 14027399305)) (node (lf 1639378441399517284) (lf 7674476113383164837896) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10330320810210796666888) (lf 3195245) (lf 1071944680835235872) (lf 10330320810210796666888)) (node (lf 466967) (lf 1026943873429831776) (lf 466967) (lf 466967)) (node (lf 6107586579) (lf 936823494652878856) (lf 6107586579) (lf 6107586579)) (node (lf 8121131061) (lf 8707800026287440527368) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915343) (lf 1116976279800709144) (lf 13288603718) (lf 52228882915343)) (node (lf 68723839311925) (lf 1116987276057837596) (lf 68723839311925) (lf 68723839311925)) (node (lf 12765696389844703002650) (lf 1062930883906732052) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1139548161054703804) (lf 108861046964236) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 84672327663636) (lf 13356032135)) (node (lf 125906229436549) (lf 116561320181844) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 1008905284121002036) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1071965570347876403) (lf 1892455) (lf 1892455))) (node (node (lf 46732801122323) (lf 3211591) (lf 8191291202118238208026) (lf 46732801122323)) (node (lf 11745419407) (lf 1008911878976176192) (lf 11745419407) (lf 11745419407)) (node (lf 1794243) (lf 1008911877164236864) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 6051198663690790535176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6789122479188201341064) (lf 3391859) (lf 936838891037130788) (lf 6789122479188201341064)) (node (lf 2023615) (lf 1144039662764933220) (lf 2023615) (lf 2023615)) (node (lf 16443416773) (lf 806222408020246540) (lf 16443416773) (lf 16443416773)) (node (lf 16443416757) (lf 8190993956846249820172) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592719) (lf 878304192388087836) (lf 129757271130206) (lf 122608365592719)) (node (lf 106115557138605) (lf 900805694897848348) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364418591) (lf 738678307805233184) (lf 69825364418591) (lf 69825364418591)) (node (lf 9408965512754617893054) (lf 1062926486464200716) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 70926084087873) (lf 8707583856803861233678) (lf 1106053)) (node (lf 10625756967207516225564) (lf 756691608145297438) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 9372080982320913285148) (lf 8523358271) (lf 8523358271)) (node (lf 53332689952801) (lf 846775147242684452) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2195469) (lf 3424553) (lf 8781532965983954173972) (lf 2195469)) (node (lf 31338833158153) (lf 1008901983371526190) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489772093634) (lf 1135017068803883080) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711983305) (lf 135803645722704) (lf 16711983305) (lf 16711983305))) (node (node (lf 7822230218758660702340) (lf 3539285) (lf 103364830920736) (lf 7822230218758660702340)) (node (lf 434227) (lf 109964249923656) (lf 434227) (lf 434227)) (node (lf 7449862223) (lf 9371972933313251541088) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662171728) (lf 720650715760164872) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 15944730714125) (lf 3539325) (lf 999902479959965756) (lf 15944730714125)) (node (lf 16711688377) (lf 711652311524687896) (lf 16711688377) (lf 16711688377)) (node (lf 15101255881) (lf 98415686975500) (lf 15101255881) (lf 15101255881)) (node (lf 8523849851) (lf 6051252709085342334988) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 8191237152325639897102) (lf 9463472261)) (node (lf 123708011454621) (lf 1135014319085289502) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751483038) (lf 9298194927933650157598) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007331) (lf 90168544387108) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026924169) (lf 3522869) (lf 9933160468) (lf 14026924169)) (node (lf 1515689) (lf 1035926879670681652) (lf 1515689) (lf 1515689)) (node (lf 14027399367) (lf 1135030262943416416) (lf 14027399367) (lf 14027399367)) (node (lf 1007723) (lf 1071978769118249054) (lf 1007723) (lf 1007723))) (node (node (lf 10671546503) (lf 3342691) (lf 8707800039481580060704) (lf 10671546503)) (node (lf 103916265447573) (lf 1144030862913814612) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513271052884099144) (lf 2023475) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2023603) (lf 8191237149027105013768) (lf 2023603) (lf 2023603))) (node (node (lf 846764701413228692) (lf 878307490654584856) (lf 8781650085962545086532) (lf 846764701413228692)) (node (lf 1126004373065261234) (lf 6862945485923151052828) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867253227720) (lf 135799216537614) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2072701) (lf 7305757406889440149516) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543626759) (lf 3391763) (lf 130851414065166) (lf 1543626759)) (node (lf 1351717) (lf 1116985075893731368) (lf 1351717) (lf 1351717)) (node (lf 12953559201) (lf 864783494948585512) (lf 12953559201) (lf 12953559201)) (node (lf 125909316706469) (lf 1112519962998456388) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1812127763) (lf 3350935) (lf 7674728324857902694426) (lf 1812127763)) (node (lf 130303739076749) (lf 107214866874426) (lf 130303739076749) (lf 130303739076749)) (node (lf 745539) (lf 1008905280094470196) (lf 745539) (lf 745539)) (node (lf 1135037413930598572) (lf 630578723212591112) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10330428900450345582600) (lf 3162479) (lf 7674728330355460833316) (lf 10330428900450345582600)) (node (lf 974871) (lf 1117015865977405536) (lf 974871) (lf 974871)) (node (lf 14698602707) (lf 9127223304) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 129751499767816) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615255) (lf 1144021517937393688) (lf 1062958372301406278) (lf 88521357615255)) (node (lf 11658900736126696767516) (lf 7379508363183486566428) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 14698569883) (lf 891811142845382682) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 891789700623810572) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 7305631310497920057364) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 125357413204068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1459221259681833026) (lf 954865387127341114) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 13208400238163494748198) (lf 108860242059334) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 46732801187861) (lf 3162443) (lf 122056126218266) (lf 46732801187861)) (node (lf 16040452239) (lf 1035933476740448320) (lf 16040452239) (lf 16040452239)) (node (lf 1925259) (lf 9371972915721065496640) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332299202606) (lf 81372987424776) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 50031738707987) (lf 3539315) (lf 11006902308) (lf 50031738707987)) (node (lf 4362543157) (lf 1144040758518464614) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 806232303625043980) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 6051198665889813790732) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104910) (lf 954848892238331932) (lf 15838740588) (lf 8191210140627843104910)) (node (lf 139101174472877) (lf 954848890426392604) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424395685918) (lf 936836688792412192) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023841345) (lf 7231790287708884205582) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 7674584203072756809742) (lf 1597573)) (node (lf 106113677910173) (lf 864777999202385950) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 954857689606422558) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 936838890433151012) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046286980775231620) (lf 3162411) (lf 8191246162823429537812) (lf 7527046286980775231620)) (node (lf 1333096278779019272) (lf 1116988374428614702) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8486466157489704943750) (lf 1026937274816561236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136354878750920) (lf 15838576691) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1677910035) (lf 3473751) (lf 107762877497376) (lf 1677910035)) (node (lf 1482931) (lf 1135017070347386952) (lf 1482931) (lf 1482931)) (node (lf 14966989007) (lf 1144037459111051360) (lf 14966989007) (lf 14966989007)) (node (lf 958515) (lf 90169080578056) (lf 958515) (lf 958515))) (node (node (lf 33537319477269) (lf 3441023) (lf 8191246189211708604484) (lf 33537319477269)) (node (lf 9150449853405299277976) (lf 8265006119719660945432) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14430052505) (lf 882803942785318926) (lf 14430052505) (lf 14430052505)) (node (lf 8255266875) (lf 7674566187574735667212) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 108861181181966) (lf 10000375941)) (node (lf 15101075617) (lf 783718703467708456) (lf 15101075617) (lf 15101075617)) (node (lf 35738222010401) (lf 837764099965665320) (lf 35738222010401) (lf 35738222010401)) (node (lf 59930162520101) (lf 1071960072789655603) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 14026907785) (lf 3473719) (lf 1062930884510711828) (lf 14026907785)) (node (lf 163834346455074) (lf 1116999922052169780) (lf 163834346455074) (lf 163834346455074)) (node (lf 13490512009) (lf 1117019162968784998) (lf 13490512009) (lf 13490512009)) (node (lf 16040943843) (lf 130850474614894) (lf 16040943843) (lf 16040943843))) (node (node (lf 1253401) (lf 3506533) (lf 129753110380576) (lf 1253401)) (node (lf 134702859460773) (lf 1026938372113596502) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 806229004821676040) (lf 15101206729) (lf 15101206729)) (node (lf 1859795) (lf 7674737322161552801800) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 954870333587488792) (lf 114362497499206) (lf 1302559)) (node (lf 1548349) (lf 810742501396086812) (lf 1548349) (lf 1548349)) (node (lf 1117015867253129368) (lf 936830091722645524) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889492541) (lf 7305793435686459179020) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4765048839) (lf 3227925) (lf 999877191192526862) (lf 4765048839)) (node (lf 1315079681179164706) (lf 1144021519011135528) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 565315) (lf 1134999473396514856) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1112503470458011718) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403094675) (lf 3473729) (lf 8781532969282489057306) (lf 10403094675)) (node (lf 3154436111) (lf 1135014320964337722) (lf 3154436111) (lf 3154436111)) (node (lf 1679555) (lf 1008908578629353530) (lf 1679555) (lf 1679555)) (node (lf 1135037413527748780) (lf 7305550239107557474312) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10268893321) (lf 3309935) (lf 7674737337554715590692) (lf 10268893321)) (node (lf 1515687) (lf 1144037463741677664) (lf 1515687) (lf 1515687)) (node (lf 46734814781461) (lf 999897532694511624) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114405) (lf 1062924287440945160) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326807) (lf 878294296783290396) (lf 130855843250256) (lf 122606352326807)) (node (lf 106115557187741) (lf 8264979100320919928860) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690034775) (lf 12013748250) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711701987074490430) (lf 936825696897597452) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1188989886728962057) (lf 3490079) (lf 720657312829931540) (lf 1188989886728962057)) (node (lf 3154452519) (lf 136350985707640) (lf 3154452519) (lf 3154452519)) (node (lf 7822338331541218279556) (lf 102266125025338) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007335) (lf 16577593424) (lf 15504007335) (lf 15504007335))) (node (node (lf 10182981059645553156114) (lf 3293515) (lf 999883788262293530) (lf 10182981059645553156114)) (node (lf 11745468585) (lf 107215269527616) (lf 11745468585) (lf 11745468585)) (node (lf 14027432077) (lf 9298276011418640646208) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452463) (lf 7674539163777948139528) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404369013426366930962) (lf 3424633) (lf 1062939680603734052) (lf 10404369013426366930962)) (node (lf 4362543145) (lf 138547794247792) (lf 4362543145) (lf 4362543145)) (node (lf 12618104422856248672278) (lf 891811141905858572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 81373255860236) (lf 2089207) (lf 2089207))) (node (node (lf 18144022470681) (lf 1008913529384468508) (lf 1071978765695696990) (lf 18144022470681)) (node (lf 139100905971869) (lf 9298122869240100470812) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862815) (lf 10737836064) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023743073) (lf 8707529813608332689422) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 738668412804562958) (lf 1597575)) (node (lf 12953329823) (lf 963877533244899358) (lf 12953329823) (lf 12953329823)) (node (lf 12953575583) (lf 94568604106782) (lf 12953575583) (lf 12953575583)) (node (lf 123709957996704) (lf 11006828580) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1216014783430647814) (lf 3359023) (lf 114359142055956) (lf 1216014783430647814)) (node (lf 11342766217) (lf 900818890849321012) (lf 11342766217) (lf 11342766217)) (node (lf 44535120453641) (lf 1008923975818674262) (lf 44535120453641) (lf 44535120453641)) (node (lf 136354878521512) (lf 15972810803) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 5838659603) (lf 3162463) (lf 882793496485330976) (lf 5838659603)) (node (lf 1482805) (lf 1008922877850550356) (lf 1482805) (lf 1482805)) (node (lf 13893165199) (lf 1135043453861691504) (lf 13893165199) (lf 13893165199)) (node (lf 111830139851395718072385586) (lf 7231970428395444469768) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638235) (lf 878287699444989976) (lf 8191291225207982391364) (lf 103914654638235)) (node (lf 4228341787) (lf 774706007795548188) (lf 4228341787) (lf 4228341787)) (node (lf 15101239449) (lf 9529876494) (lf 15101239449) (lf 15101239449)) (node (lf 16980599003) (lf 8781370831999322030092) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 891790800135438350) (lf 13221666949)) (node (lf 303139) (lf 878307491728326696) (lf 303139) (lf 303139)) (node (lf 11806492703664705601592) (lf 94569275195432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 64328208785445) (lf 13153894451) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1319049) (lf 3391803) (lf 87971265249306) (lf 1319049)) (node (lf 12684992677) (lf 1144021519816441908) (lf 12684992677) (lf 12684992677)) (node (lf 1646789) (lf 139649520484464) (lf 1646789) (lf 1646789)) (node (lf 62129722712165) (lf 5903588682303826657288) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 18143619751945) (lf 3457383) (lf 8781650066171335786528) (lf 18143619751945)) (node (lf 9002857885867424759972) (lf 1135024763170685014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 846775145363636232) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 8781541966586139164680) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165847) (lf 1026904287253135384) (lf 936857582734803014) (lf 52229017165847)) (node (lf 33539064504349) (lf 954857689472204828) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255168603) (lf 12013699092) (lf 8255168603) (lf 8255168603)) (node (lf 14020088513050675347516) (lf 8707745985290935238668) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134610055) (lf 3375385) (lf 5903651739295679725588) (lf 10134610055)) (node (lf 125906229436579) (lf 107214867365946) (lf 125906229436579) (lf 125906229436579)) (node (lf 1614019) (lf 1116988376643207214) (lf 1614019) (lf 1614019)) (node (lf 134706081079461) (lf 16577511494) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 8191246166121964421146) (lf 7748434236364146507923)) (node (lf 7449468943) (lf 954868683447631936) (lf 7449468943) (lf 7449468943)) (node (lf 1695939) (lf 900825486107148352) (lf 1695939) (lf 1695939)) (node (lf 69826572574823) (lf 8781289765007005958152) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12416393365) (lf 3457393) (lf 891802894763343908) (lf 12416393365)) (node (lf 1466535) (lf 1117018065000661092) (lf 1466535) (lf 1466535)) (node (lf 12544308434414017740820) (lf 74775381041160) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549845) (lf 7231763265011608305676) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014032031887) (lf 878297595318222876) (lf 999913475076243536) (lf 105014032031887)) (node (lf 139100906021045) (lf 8265006121918684200988) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001951) (lf 1112519960179884058) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148555360443678942) (lf 9396289548) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11342651529) (lf 3326241) (lf 90169885884436) (lf 11342651529)) (node (lf 11745419427) (lf 139649520590974) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 900825490133680192) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1112511167710609488) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190661) (lf 3244369) (lf 7674584212968361459744) (lf 99516071190661)) (node (lf 1433769) (lf 1135014321366990912) (lf 1433769) (lf 1433769)) (node (lf 1062963875027648652) (lf 1008916275210747976) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1076488969238724782) (lf 6051252706886319079432) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 8043492070650799079562) (lf 3539321) (lf 108864268189756) (lf 8043492070650799079562)) (node (lf 8120639529) (lf 1135043454868357240) (lf 8120639529) (lf 8120639529)) (node (lf 14430134471) (lf 9396215820) (lf 14430134471) (lf 14430134471)) (node (lf 1693423836756623476) (lf 666609719254876172) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 53328528793625) (lf 85771236016156) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697948) (lf 9298167905236374257692) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194702) (lf 1062937480237834272) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889590881) (lf 693632416530776078) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 286739) (lf 70926621089889) (lf 7674566188674247294990) (lf 286739)) (node (lf 53330676293657) (lf 1135014318951071772) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 1144000075715706908) (lf 4362592315) (lf 4362592315)) (node (lf 9371950412022486253726) (lf 87969521131552) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1269899) (lf 3326245) (lf 7674728321559367811092) (lf 1269899)) (node (lf 8486285992611741450374) (lf 900815592314437678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 1008916279237279816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16711999689) (lf 114357799878707) (lf 16711999689) (lf 16711999689))) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 738678308409212960) (lf 6641530511650192507012)) (node (lf 1581225) (lf 1008916280780783688) (lf 1581225) (lf 1581225)) (node (lf 6375989319) (lf 1008922872280514644) (lf 6375989319) (lf 6375989319)) (node (lf 70926084202577) (lf 87970057289736) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18143888236565) (lf 3416479) (lf 130854501072956) (lf 18143888236565)) (node (lf 16711622837) (lf 1144052856904466556) (lf 16711622837) (lf 16711622837)) (node (lf 15101255893) (lf 1071933684510515212) (lf 15101255893) (lf 15101255893)) (node (lf 16712114361) (lf 8191048000041778364428) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597587) (lf 3514795) (lf 7305793436785970806798) (lf 1597587)) (node (lf 123705863938201) (lf 107212987826206) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 864777997390446622) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 1071946878650048548) (lf 15504023779) (lf 15504023779))) (node (node (lf 7600842271574514024582) (lf 3424565) (lf 122055723565076) (lf 7600842271574514024582)) (node (lf 101716168319113) (lf 1008913530995081268) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 1026943871886327904) (lf 13490512069) (lf 13490512069)) (node (lf 893035) (lf 1466496) (lf 893035) (lf 893035))) (node (node (lf 14429659287) (lf 3440993) (lf 891800695740088352) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 1117009268907638868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 98416223772692) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007219) (lf 7305793433487435923464) (lf 2007219) (lf 2007219))) (node (node (lf 103914386137229) (lf 810731505138958360) (lf 129755526299716) (lf 103914386137229)) (node (lf 138001394393243) (lf 9297870667660967264284) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101141145) (lf 1071934784626606094) (lf 15101141145) (lf 15101141145)) (node (lf 16846250171) (lf 90169349013516) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1543577607) (lf 3260687) (lf 936826796409225230) (lf 1543577607)) (node (lf 15235063971) (lf 1026913083346157608) (lf 15235063971) (lf 15235063971)) (node (lf 12953575585) (lf 8264979106917989695528) (lf 12953575585) (lf 12953575585)) (node (lf 15369789605) (lf 1112511166905303108) (lf 15369789605) (lf 15369789605))) (node (node (lf 1204243) (lf 3277117) (lf 7231970438291049119770) (lf 1204243)) (node (lf 15906218125) (lf 1008913531397734458) (lf 15906218125) (lf 15906218125)) (node (lf 1646729) (lf 1008901981559586862) (lf 1646729) (lf 1646729)) (node (lf 1639378441600868452) (lf 76974940848136) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10330428900450345598996) (lf 3244397) (lf 7231970443788607258660) (lf 10330428900450345598996)) (node (lf 516147) (lf 123154631360608) (lf 516147) (lf 516147)) (node (lf 14430150867) (lf 936847137911209992) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 8781587002582412951560) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882882575) (lf 1134990678310223896) (lf 8781650087062056714310) (lf 52228882882575)) (node (lf 68723839311901) (lf 1135001674567352348) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967070931) (lf 1112518860265586708) (lf 14967070931) (lf 14967070931)) (node (lf 139105000128700) (lf 8191246158425383026700) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 8781343814799604269076) (lf 7305658333200028598407)) (node (lf 6641602578041397330052) (lf 123156846174304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 98967590142004) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 1071965574978715718) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 29139004497941) (lf 3227975) (lf 8707800036183045177370) (lf 29139004497941)) (node (lf 16040452263) (lf 1008913531800387648) (lf 16040452263) (lf 16040452263)) (node (lf 1925315) (lf 9150593972437638709312) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567834702) (lf 7231790284410349322248) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269787) (lf 3424627) (lf 122056797306916) (lf 1269787)) (node (lf 1368215) (lf 126453166243942) (lf 1368215) (lf 1368215)) (node (lf 14295802005) (lf 806225706555179020) (lf 14295802005) (lf 14295802005)) (node (lf 9298276040562678857908) (lf 8781289767206029213708) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7010483411371519295630) (lf 864776899690758172) (lf 130856782774366) (lf 7010483411371519295630)) (node (lf 106115557138589) (lf 9150485866255372320796) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664186958) (lf 846764694902824992) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841401) (lf 1071933685718958092) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1138821) (lf 116061638510497148659695712) (lf 8781370833098833657870) (lf 1138821)) (node (lf 10625756967207516225560) (lf 94568604327966) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341807) (lf 774711505487986718) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329633) (lf 891811143516471332) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 17985404941) (lf 3457321) (lf 882786899415564308) (lf 17985404941)) (node (lf 1333096278779019300) (lf 1026916381881040942) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 7896134315035445444742) (lf 1144024268058640456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983273) (lf 14898937907) (lf 16711983273) (lf 16711983273))) (node (node (lf 7822230220957683957892) (lf 3359063) (lf 846764699466301472) (lf 7822230220957683957892)) (node (lf 483379) (lf 1117002668079775816) (lf 483379) (lf 483379)) (node (lf 6375989263) (lf 1035951067114553440) (lf 6375989263) (lf 6375989263)) (node (lf 1657395039200723024) (lf 7231862342004387381256) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 33537051025429) (lf 3359103) (lf 1071960073998024764) (lf 33537051025429)) (node (lf 12416524441) (lf 1026915283241828376) (lf 12416524441) (lf 12416524441)) (node (lf 16711950551) (lf 806229005224329230) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 6936696424625011425292) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 8707745986390446866446) (lf 10000343173)) (node (lf 12953329817) (lf 1144001176099864606) (lf 12953329817) (lf 12953329817)) (node (lf 1581121) (lf 1134993975838375966) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 12616958003) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1319055) (lf 3359031) (lf 8707863083279293595668) (lf 1319055)) (node (lf 1384585) (lf 98965375549492) (lf 1384585) (lf 1384585)) (node (lf 14027399367) (lf 1144037462198173792) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 1071986465699643500) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429708439) (lf 3375461) (lf 8781587015776552484896) (lf 14429708439)) (node (lf 101716973625493) (lf 1144030866671910996) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513271053890756686) (lf 806221308240166920) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056419) (lf 8707745983091911983112) (lf 2056419) (lf 2056419))) (node (node (lf 846764701413228684) (lf 900803497686532120) (lf 999906878006476868) (lf 846764701413228684)) (node (lf 9224227824150620029082) (lf 7379454319987958022172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008923978503880856) (lf 806234503185203220) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889607277) (lf 103363488743436) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 2617368583) (lf 3522835) (lf 9530507278) (lf 2617368583)) (node (lf 29139809902627) (lf 1134999474403246120) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953526433) (lf 1008898683024703528) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 936857579513495603) (lf 16443613413) (lf 16443613413))) (node (node (lf 5570256915) (lf 3375425) (lf 107762474844186) (lf 5570256915)) (node (lf 130304812884109) (lf 1116994971498381370) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 9371954894725486215220) (lf 876635) (lf 876635)) (node (lf 1067481769849749676) (lf 5460875831733246869512) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84122774184073) (lf 3211631) (lf 107763145932836) (lf 84122774184073)) (node (lf 93696104730989123072213014) (lf 1135030260728823904) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430134419) (lf 12013600776) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 130851011411976) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357615247) (lf 711654512359882780) (lf 1071965571556163654) (lf 88521357615247)) (node (lf 11658900734477227950108) (lf 8264952078723155656732) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16846119067) (lf 936847139119169562) (lf 16846119067) (lf 16846119067)) (node (lf 70927023726687) (lf 114358605185036) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1188972293469052934) (lf 3277083) (lf 7674566191972782178324) (lf 1188972293469052934)) (node (lf 8412526040113556504708) (lf 126456924831846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221260487139394) (lf 963872586382098490) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13208400242012120989734) (lf 13959299123) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 10182836931263069331474) (lf 3195211) (lf 129752707727386) (lf 10182836931263069331474)) (node (lf 131403384938639) (lf 1035935129564659776) (lf 131403384938639) (lf 131403384938639)) (node (lf 8634058124478226382986) (lf 1116998268758130752) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110621361574202983892762670) (lf 8191020976244990836744) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 8707863092075386617892) (lf 10404224882845128286226)) (node (lf 3825639465) (lf 1144040762276560998) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 720652914179440652) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 7231790286609372577804) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843072142) (lf 954870333855924252) (lf 15972958318) (lf 8191210140627843072142)) (node (lf 139101174472861) (lf 9298113862040845713436) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862875) (lf 936847139521822752) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808625) (lf 7674512145478718750734) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 90169483231246) (lf 1138823)) (node (lf 123705863954589) (lf 878307491057238046) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 963864888861179934) (lf 8523341871) (lf 8523341871)) (node (lf 15101321377) (lf 1112503468176310308) (lf 15101321377) (lf 15101321377))) (node (node (lf 1171471) (lf 3195179) (lf 8707754996888236507156) (lf 1171471)) (node (lf 1333096278779002888) (lf 1135002772938129454) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1646665) (lf 1117009267364134996) (lf 1646665) (lf 1646665)) (node (lf 136354878750888) (lf 15839158380) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 2080579607) (lf 3490135) (lf 8191237162221244547104) (lf 2080579607)) (node (lf 1532083) (lf 1144024265844047944) (lf 1532083) (lf 1532083)) (node (lf 16040730831) (lf 9298276029010826690656) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 8191093033839028895752) (lf 974931) (lf 974931))) (node (node (lf 33537319477261) (lf 3309953) (lf 8781541999571487998020) (lf 33537319477261)) (node (lf 1531963) (lf 1008889886931681304) (lf 1531963) (lf 1531963)) (node (lf 16711868569) (lf 1112496869630050318) (lf 16711868569) (lf 16711868569)) (node (lf 8255135803) (lf 87970325725196) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 8191246159524894654478) (lf 11074117765)) (node (lf 8265006124671624773784) (lf 810740301231980584) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 900814494748966952) (lf 70922862567457) (lf 70922862567457)) (node (lf 55531981545509) (lf 891820490371940420) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1319053) (lf 3506487) (lf 1071938083765469204) (lf 1319053)) (node (lf 163834346553390) (lf 1135006071473012788) (lf 163834346553390) (lf 163834346553390)) (node (lf 13490512009) (lf 1135033561478299750) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 135805658988654) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143619768341) (lf 3359079) (lf 130852622024736) (lf 18143619768341)) (node (lf 134702859460757) (lf 117657073221718) (lf 134702859460757) (lf 134702859460757)) (node (lf 1008921229322191048) (lf 720650710592782344) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859763) (lf 108860778528776) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 963853892469833752) (lf 8191291226307494019142) (lf 18144022454287)) (node (lf 35738222026805) (lf 837764099160358940) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867118911640) (lf 936830094340128788) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 68727329366077) (lf 7674728317161321299980) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 8781713106670514438158) (lf 10134560903)) (node (lf 1315106069458231330) (lf 107214062059566) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 581699) (lf 1144006672785473576) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 13288128563) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161191059) (lf 3547567) (lf 882790197950447642) (lf 14161191059)) (node (lf 7449468967) (lf 1144021520219095098) (lf 7449468967) (lf 7449468967)) (node (lf 1794253) (lf 9371954898024021098554) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 7674485120582419595272) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 3342703) (lf 108862657576996) (lf 10805780629)) (node (lf 1515671) (lf 125353654616164) (lf 1515671) (lf 1515671)) (node (lf 64327135043605) (lf 1062947927477813256) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 1071931486695702536) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365609119) (lf 94568470110236) (lf 13959692368) (lf 122608365609119)) (node (lf 139101174472891) (lf 837755300114546716) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701915) (lf 16577151002) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204578824415) (lf 122055186694156) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10268778631) (lf 3178785) (lf 7231862348601457147924) (lf 10268778631)) (node (lf 6912548903) (lf 136352529481848) (lf 6912548903) (lf 6912548903)) (node (lf 8412634141899923931268) (lf 1116994973712973882) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 999913472794427443) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981059645553180693) (lf 3342667) (lf 1062934183045595162) (lf 10182981059645553180693)) (node (lf 12953444525) (lf 1116998270033264704) (lf 12953444525) (lf 12953444525)) (node (lf 15906480325) (lf 9372062987713613070400) (lf 15906480325) (lf 15906480325)) (node (lf 140203773255855) (lf 84671522357256) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 102815008792731) (lf 3449251) (lf 1071946879858491428) (lf 102815008792731)) (node (lf 4362543129) (lf 138551552344176) (lf 4362543129) (lf 4362543129)) (node (lf 12618104419007622332438) (lf 1112497969007476748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 8191020978444014092300) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749213) (lf 1026906486276390940) (lf 1071986462277091436) (lf 35736342749213)) (node (lf 139100905906333) (lf 9371909845535072895004) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699612319) (lf 12013797408) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023743041) (lf 666610818766503950) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 7305757407988951777294) (lf 1204363)) (node (lf 15100813471) (lf 1008893187278503966) (lf 15100813471) (lf 15100813471)) (node (lf 17114341567) (lf 1116987276192055326) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 16577232932) (lf 1859683) (lf 1859683))) (node (node (lf 1216014783430770703) (lf 3408175) (lf 8191291198819703324692) (lf 1216014783430770703)) (node (lf 1384615) (lf 900827139937992756) (lf 1384615) (lf 1384615)) (node (lf 44535120437257) (lf 1026938374328189014) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354744303784) (lf 15973376110) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 5838725143) (lf 3211615) (lf 7674737335355692335136) (lf 5838725143)) (node (lf 33538930286613) (lf 1026937272601968724) (lf 33538930286613) (lf 33538930286613)) (node (lf 16040845519) (lf 1144050653250650224) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 7305757404690416893960) (lf 2023669) (lf 2023669))) (node (node (lf 86322065875085) (lf 756688309610414104) (lf 8707800059272789360708) (lf 86322065875085)) (node (lf 8254873627) (lf 7379409283991684235292) (lf 8254873627) (lf 8254873627)) (node (lf 16711852233) (lf 12013649934) (lf 16711852233) (lf 16711852233)) (node (lf 16980598971) (lf 720652914783420428) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 114358739402766) (lf 13221798021)) (node (lf 6644080675) (lf 900812293779554344) (lf 6644080675) (lf 6644080675)) (node (lf 96718788228421268288241696) (lf 1116987276863143976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13134604257418382426180) (lf 13154803780) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 14027071625) (lf 3440955) (lf 7231862351899992031258) (lf 14027071625)) (node (lf 11611185293) (lf 864793392365174842) (lf 11611185293) (lf 11611185293)) (node (lf 13490495625) (lf 1135043457082949752) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 6051162634893771505672) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 31338296188949) (lf 3506535) (lf 999887086797176864) (lf 31338296188949)) (node (lf 9002857885867424759956) (lf 1135024766928781398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933395) (lf 882803942382665736) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 891787501600555016) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121423) (lf 1035911486507892760) (lf 122059079008326) (lf 34636831121423)) (node (lf 68723570860085) (lf 963864888726962204) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087579) (lf 999897533499818004) (lf 6376087579) (lf 6376087579)) (node (lf 139105067180221) (lf 8781532961585907662860) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 6936669407425293664276) (lf 11208351879)) (node (lf 99517413531813) (lf 105564660129856) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 1135002775152721966) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 999907980940656710) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1220629) (lf 3293509) (lf 8781541976481743814682) (lf 1220629)) (node (lf 61026049777679) (lf 954870336271843392) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794255) (lf 9298059838636526469184) (lf 1794255) (lf 1794255)) (node (lf 62129856897071) (lf 639585922467348488) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805780617) (lf 3482023) (lf 114360215797796) (lf 10805780617)) (node (lf 1466519) (lf 1135032459752079460) (lf 1466519) (lf 1466519)) (node (lf 12544308434414017740820) (lf 98415418540040) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549813) (lf 7305550241306580729868) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076303) (lf 810733704162213916) (lf 8781713142954398154832) (lf 122606218076303)) (node (lf 103916399599773) (lf 8412580074508629049372) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701855) (lf 84670986248218) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148555360443678910) (lf 8707863078881247084556) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13490135177) (lf 3195173) (lf 8191093040436098662420) (lf 13490135177)) (node (lf 15503515811) (lf 139651064365182) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1008911881190768704) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 1062963873282097232) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136316053) (lf 3293521) (lf 90170691190816) (lf 117110136316053)) (node (lf 1581231) (lf 1144019867797536832) (lf 1581231) (lf 1581231)) (node (lf 5436465223) (lf 9371954905720602493000) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696787118) (lf 6936696422425988169736) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 8043618172539944263818) (lf 3187075) (lf 8191246184813662093372) (lf 8043618172539944263818)) (node (lf 8120639513) (lf 1135043458626453624) (lf 8120639513) (lf 8120639513)) (node (lf 14967038151) (lf 16577036300) (lf 14967038151) (lf 14967038151)) (node (lf 13872528070710259515448) (lf 6051225687487578062860) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53330676293663) (lf 107212853608476) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401632412) (lf 9371954881531346681884) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8265145767599913156766) (lf 1062937480976498720) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590849) (lf 6051252710184853962766) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p41224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc4018b7d0f321f7c37a869d098e031275dc4a1104602140418017001e0314263808106123aec92e878524d249de93b880d10022bea93bcae510062d3a934c7990f860b143e3525d95ee20345a54ebb9046136c011800f0b52167434e869f15ee11d4313880316fa1e643ad86c90f8a0af433144a19046130c250869f1d7619bc57b909990062df43cc875b20bb1f0c3648a749d77208c2508b810fee19bc57b4b038b3a16441c584750aa2123c3ad86270eee13b42718021001e0bfc18286ff0cfe0d741b0873b08a21efc1f48a8b84ce198a337c30514e9128626184e309b614dc30a861b0a4a021c041801f002e003c3b987890f0a16a42cd858f0102128417f8a8b134a19bc0868109062a06bc1fa8a871606200c3f48afe96072bec3fb8b84950f021c042801f002e10a43f181ed05ce04cc1b5466f810e020c0d5866f150d26964d588030fee271c4d289ca95172b7440187f716522694596466f810e020c33780e900da26dc56c820120b92a1e4f388030fee281450489a58f3210a43f044a18106003c00b8081010e26bc0d58b0309422a1c4d28a8b13b601b4337c0e90cdd2c0e3b98087010a008400f8017001e0dbc1ba837b134e26ac18a8341067e0c14221826b03da1a04099828706d526be0438083003e003c0868109035e0fc41f383088943138c00b8023091e021c04181ab094226bc58189eb163703a44dfd065136f3dd4475c18920e119be04380831dc249a477144a184ea021c04184a113da26cc58d806d02360a54447882510c605240a5818703263aea250c27509da138c92e84a1052a0a3c036824d136e0d044d3825301da26f434086fd137e1b7c23f9098894309d4444888b1056208449b8905094201b44db853b094626fc34089bd0e9a119c2ac44a38ee21b7c23f866e8943224441388eb111e209443184a10946119c93b89bd136e1a0423f89bea4ef021c04180e9029a3b84934c1891d7149764cd89f100da1dc408d853b052a2224448882b104e243c4758577094611fc23389fb0d0227da411c4e309b6021c041925d1046130c29b8b0b14922dc454880c30b52166c2c7827513822c8459b837b00da046c14a888f104a218c0a480df01d206ac4fe4823a4ba13b427184db010e02140418023002e003c548926914922dc437e82750f121e143438681161611dc5ab8a71060a2bc41ba92771046031404092650b4616a41a08b21168e2abc0d5846704a627f410290f890472d5c00f800f03e6208c1298aaf062a0d0419e8157034a0fcc0848b750b3620145a3482388120dd413a84ed09b6021c041828f111a208c469843b076a0b44365924f15960edc1cd8aaf1b960cf293bcb0b149202140418021001e093415e826d051e0c54447833f104a037c9328863018a07cc0ab89c100da053293ac82710c949a69348b70a4e717e40f85271862e1dd43d2873aa4df07cc062526d86b61cea52cca6b04a62962935c315067949a6524827524d249ac2cf85a3161601b44e0526b8106021403480c503e613ac27184db0046003c590926b161611d403689c10b2e16a410c8b37168e28942ff85dd23a2127c8d2526b8f0a1e243b985a50d0e16ac2c98b4716ce270459b876f023649ac415890f241a174c2ee85db144a2de421587e2a4d70dec42e8889028e0a3c06f80eb049a2abc1a0c315068149a65248275002e003c934926d0b52166c4e0808116420dec14a888f104a218c935526d810e020c5a3926f0b2e49b405e9265035627f4938861121c642740c68fcea4e3021480482dd226d49b65a384eb09c60214041926d0c16031410c85ff1e9549be5248275002e003c4e0808106f60a54447882510c649b4308814b24d6046c5908589166d49b60428f4705ba3b5a935c085010603140f9814b029a045c0748a25042627f2934c5a50d0e16ac2cf8593168e2d9c4e08b21166e1dbc1bd853b02360a54444888f1056209448788630aea183c0a552678f321f0a932c017001e498e0ad8080a4c320145be525f898e020292ec2f914e1496e49b8991111149663fc8af0a4af1a9c36152559322243a929cec51d8212647615251848a0a1a42bc95310ad1f2e0e881cd03020c5c1d6872906d50cee18a833a8f931f2c39087c8a49f0c5c3cf83b0a49b0c5c1d5524b88121104924c34f244e233a923cceb1a2a202468c4d1d99de34743f68d1ea48b107c3f052438afe123a4a3c94711bb25bc46e45798ee215e2901c03924052286171834f114225dc459449188be1242920c123024217fc275802aa47f25fc44a4819811a20e440c88dd08d948f61c08450a477115431d846ca47309fc13e86fc91371d6c39d481d903a226a91bc6af09dd48d622a846d04b248ce46f888592462212918c5c70e7548be35786ce912f260444b522d813a485690a8896a457172c2775211a4220232914c98712c9238e4bf88e2a44f26444575225827a082a911c89512fe20d2910c0510139482e21587992415487e26582b4a43b20d490dc97f108148664bf8868a42f21ac90ac9811085484e4a489231079484612b8881907225bc440520f8e921eea906c53b0ae9482e3ba85f50fc148263bb827b06d5481e21287a5075d481629180a6a40713e423b52018eea1bd4141867ea3ff188432051fd855a0a7c1b551fb86da0edc21e51f98c4219aa3bec76b0ef9) (ReplayFast.packedGroup 6 0xc9a952c37d0ed61fec55b87450f012cf60fc8b3d14ce0c14954529b96a61fbc5a34b3d83f2201c524929b03f24a945a74a2b8236045c59e8b1314554a9695281f9100e021c0418021001e1e6453883ed25321f2495087c703622b2c364875f13fa09b45ab8aaf077a094c8a452ad81da05a483252ab900e2bc2954cae510122d1a953c8d312eb25dc4ba52a5a51e07e2951c42b0af617fa5a7cb4f168e1ff45ba4b4f8ff6201c5a74ad395a61fec56552a1803e003c3cc87c70eba1d7c086529f8d9e4a763ad87c6a537201c3f88b7886870c541a15299810e3c8618b8f20a52f0a543c09295911e257c4bc5293862a0e0419f52918312417a947c807251b202c578528b8c8e09aa943c781064a29144b95283a5062d3c3ff8ae4a5071ff44058afa83db10740f341e983d20d8c0f6527f810e020c0d58a0101da26fa93ec53b104e242c2ad52738416499641b898110f12c4e2158b12a4831d7c3e349bf810e020c4df5099810e020c7cb9071031a42f2430c97710c13c8620c83aa96fb1d941f487c69637045c4314b13810e021409792729613245449ec95f12792a1e54381469607261c42f49639056258c38e4a8da4aa2172543ca4510bd29364688a45930e229251ac35706a6021c04281e70c2e07c24dbc7a50fc126be41588af069d2696469888d92ee2232412c991126d208e0a3834f244e2172337c86112ee234a250c0850106185430b80c483f3208c0fc8a4d09422094337495d92be2572412c7730b52165c522880d100228ec527841f0f322a543f0466f894219bc3c2878909da136c042808324be03144128a45101a200451d8a4f083e0bfc182844d0f322c243e286810d9d209600f80170b1e08d430b821f147604cc40192852506293a337c78909c6136c0438083098614dc30d86150b52166c2c7899f14822a1c4d781ab1636274a250c4ed09c6021c0418a530fea1fdc5228a3b0b52166c4cf8a41046a0bfc37f8a35135e06ac37089d301d226dc83341f99046128433781f917021fd43fb87e916962bdc5be84eb09c6136c04280830046007c00b800f046a0314263925f0d3a2c0c34f41f9810a020c00f800f03f229644d287f715ca16a42cd85a51356497c56e8ad9018a01b430b821f0456285441289e6934b0214041801f001e2d4c2d4859b0b4a497c4e58b2d162e03140368617043e08ac5178109134a282252cc80d0fea2bfa0fcca590b5216ac2cb84eb09c617f40438085010608bc84c82ff24ca05540f481ab151a1fd45048a2f162e2d040fc85270bba44aa546c4ed09c61bfc27585fd143e2a345a98b310dc217948f34a59810a020c92f80c5060a08d453e87f514cd28a61f781ae904b04244d246878d9e1f0a337ca59248228a441284a10cde497c343859316252c263ba84ed09c6008400b86fd050e1f8c3ef8b091d771ccc1b54b13883e1dd427684eb09c649f410e82ff0bfe1bf43f1486386f60a540a5888f12be218a52cd24114522094250882324fe29641828a6694b3497c04380850106200452c87a50f32271c5898ebb15a601b477a839b1e4211340624a59883e1dd43ef8a5909da138c17f86fc9613007c00b8581250d29663ba841f0fc21f7c3c2878924be008400786810ce219e493e928b062a09b45848e13060a2962584c31509da136c384852716122a7412983050d9e3892945c01f002e1cec1b5857b250f0754099527fa4be1dd45a585b5138a16dc34e869f161e20043b085470c4e149c0368b7d1a8e1e6439d525f802e003c92f52419452209420f838b248205540af830505fe4a1c93f8a74a50f1dd427684e30fc21f8c3999281a4ee1bf2920c4a1104a42660428083045e031275dc8010a4e2c4a54ac4eb09c6021c04280230042005c00785ff2482086c0f34a29904a107c25084e3010a020c01180171d76169c119838b0b5216742c8869d0d3e123c59d8b250c4e480454a8275018a1dc43ba8087010a01a4932815503ce28a408f9099111220ac487920d0ba61f843f1873324ef19e41b55099852a0a441b7824d15663b3e3b183409d77005c007925f104a12840428083046a03124d2c0e91d9d20963ba882309da13ac2718023003e3aec0f992770c2e08c441285a50b1a166457b89c51676154440183750ee2046c5be87990fc21f741ad84050852109437e8671152a2b3c39d8275061e1d7c1a78ab3115e0edc41588cf087520964118ebb250249dc118861721321e243c2859b0b1e26944128ad910064a1a4d2c9a5003e005c0368ad91006087c5898133251349a49428308934b1dd44d589a510060c2493489c6904b07cc3ba9287100626ac56e8ae106f61dc408d853b02962174431882b104a243c4478577052a11fc13a8aed15061bd421487e2a50f007c00b800f043e08ac0998109250a0c249348b291456281476780e9138d3b3e04380851d9e3bbc0e28ee0a50b1dd421487e10fc61ccc173836aa1332bdc84c869ea503005c00784c702be020293bc82324ee49743c29281250749a4184528185f2297c4068a66a4f312646a14ebb8eea12844118ebb085249e492e92770f321f8493e927f89d6138c0438085002e003c263808102aa165c0f385fea4fb021404180c4a4f33aec25080850106005c00792790b52169493dc08101892a1e21487750fc21ccc543527988521dd441180850106)) (q (ReplayFast.packedGroup 6 0x27b43a1859113e214ec38989d306fa1dac45741ed904224da0e1c11304621c4c08985910b3a07e400f800f038607b44df815102ba056c087875f133612844d38abf06fa4a2408f876b133e1d0c3c089711056243c90685e515fe20245bc49b38eea1e643ee49a795c2202459b499b822607e44df815b0942266a4cfcb2d0fe62b724cdc087010a07a456241ed8e2607b44df4937920a156a0f6c1130716070c2ce800f09b6008c2d384750b22138c00b848f09d6021c00f815b021e0fa494c8451083e107430381ed147e290c51c8a53141a05a42f290d121ba126c77c41ed803e003c089859d021e0c541c5875f07d20cf4228841b083a107c1b283612532008c2d3859109c6005c24781f906fa138c27687c90f8e0b043978a7d0dfe1fbc33f8b21152228945658b3716ce1d0c372811f0bca0c3c49b41c38e26044c2ce81f9003e003c4df810f165207e457d81f9022626fc5278591038607b43a1837d0ed62d044bdc53b115f1e042ad897310cb261c48241c383f21d0c089815102ba0c54527837d02b61dac3ba8ab7083e271c1b5845104e60ed41f284a1152e49143f18ad3081e1e2c36b8781061e25c4415889d115e22ec171834f0742070c507471382261c4c43289d28e27044c2c885a70b3a07e43b5837d0e2621944f689eb13e21d0c3c089711056243c118853b0ed625ec23f89fb0eee266c4e7811f241a174c2f28a090f3249144f3880913f9266e043808503d2048c2fa81e7141210743f989e692f7021c04285770ae6047c2e981e9139d219611886f48e27044c0fc8231140a1bd606f9099010e020c4d3411383f21bd40898713170a1fec5bc471383f2044c0f6c7ef0fce2dd2089c6f503f2044c4e587ef1381044e59e899b046a07e459e86f5133607d44bd81ed13c6044c95289de8227266c0f689e302262cf40fa8599136601b454e92a513d507d611689da83db266c59e82350226266c37a8b3d03f2007c00789db021216644d9806d133d044e0fc837f13362cf400f800f0e2621944ed811301be041c084814907d20e042c38451083a28aa089cb3d133607e41bf871310ca276c043808513c607d40a48113022e26fc0f689ce83eb2cf44cd81f906fe1c4c43289db0dea021c042808303ea28d420e81e708a2044c1f6814b13ae269e0c981871f0907d61bf81f512f728243f789fc83eb039c509811703ea052a432c1f3045a08840a6814b01be045c4f189cf01ce284a389c1f906fe1dac432882712f61c4c3a187808e27266c4d3871313b6007c007810913da278c9528aa093c70c541f483810ebe0cfa389c9a710ca209c4bd81f906fe266c37a8b3d0ef61dac3ae85990e261fbc3c087450d3e2aec18a83e907020cf432987c88e272de42c3871293b7021c0418a288e272194413897b10ba20ac487837f0ed6021c0428b370f02046c38985750ba617940f48a2493671bd40fc8a530fde29224d3cb3d046a266a4cfcb170fde2c2a4cdc6f503f2266c57f87ef15e1266e37a81f910121fcc5bc48a3810e020c00f800f021204341fa81ae8deb07e459e88a3010e020c54185d30c2a185c2f885f5255e1bd44cf8a3b083e266c9508451035e0e044e992a5146d266e4cf801f001e0fbc1f489d3146e041c95246f583f22cf44518a830c2a185c2fa85d30be24abc37a8ac5135626844cd92a09343021c04181ab13c6279a4cdc99b15320fcc52f499b803e003c18e810707ee297a37ac799003e003c4cd8a2b16261bd43ae8b7d0f8e284c1f783ed020e276a4cdc799083e021c04189a1254211440d787c70702266c3ae89a7137e03b44d949a187da2682589c0850106005c00781170dea166493d49dba54a275a37ac7990eea107c3ef86d7138e0df400f800f16260fbc1f4810913be276c1868745254a1bd449b89fa9627107c3cc876b010e020c9508451035e1f1c1c0873d0f0225c4415890f13be4a944f6920d13e1276e041808703560fa44ed89df95422c4c4ef52af8ed602140418017001e10bc4048379158a270459b92b5022e07ec0a580c510ba02044158599121e48345904a838f321dd492287e1080a10942158429158a2afc54189ab1012270255fca3b10122922541c11706fe2a0c3ad87c30d92297c4048a7095071dac95b8809157e2a0c9578ae8a56f1dac5658a9116ae4abe18782750e824aba562ca151012289249bc76b04ee1e044b8882b115e243c49b834f0cd61c6c2ba8ac50822286a958c99112e1228e45192b0a56b021404192b380d20312958c1f915f72bec3ff87fb15e12bee5ba880915f519be3378146a52f0df43b59296911f257c44748a383f2228c53c87fb14e12ca659487fb16412a5e17f8a96962703a44df4ab7810e02142fa81e8938f021c18b87a50765228e0fc89c7001e007c45183e507d6041c59e81f9156e2c4c502ca050ff627f255bcab70ff62aba4f1c1f52131276e1bf876b061a1d1495289db13c6273c13a840f022e4abe1a788af105625c43c052a581ce26fa589c0e7046a26fa451c1f9138e228c527ca4f0ff629224e3c9c70ff62702451c1f9083e0bdc59e88a3070208d42284a2b8236045c50d48a3952e09d4451811b022e28ac3fd8b371626289254bca910ff62a5a451c37d25321dac043808315a60c3c207834f115e20ac4518971046a06bc9528b75155e27f439f83bf01ce) (q (ReplayFast.packedGroup 6 0x23821c4c8e712de21121bfc91d12fe23e219ec50b00a20c9e0478227a43a026a10bc977114d07e6075871283eb264445d41c38ed61e0a011c1f9022613b426d808701060c9c0e18af10046166c3ae859d0b0e2dc44e08b3706fe1fcc08d8b790f32482c3e387c3144a0ed40fd81f507ea0fdc55786cf0e8a085c30b81ab01be272a10bc6850e7907d62ce89c1241628944568acb0eba1e643e387c30eea13b426d89fd02d207d425086170fc21a2c1a980e7155e266c1f9838883eb1d743cc87c30f8e1dd42ce84ed09b6007c0078563121e041a011c3271642044c0fc81c315e2021c041802303ea06ac0d881f3042e089c1da83f5144a27045578377022e1d4407589ca83eb008c193811303f2070c57884ed09b6007c00781f5044e069408687c9062a0e0c3af833d04be0e2613086ce83eb037c5908087010606bc45183f50b5216445578b71166e0db43a8876b12f5008e193811303f2070c57884ed09d6136c011801f001e27f40fa84a10212043c2d48591062a1d7c5b885510fe62de43ba87990f8e1f0c39d83f30c861b3a0fac32713fa2c8408981f903862bc404381f303ea0e2437a8acb062e493c3cf83dd076a0ecc557840506da1d4438988a51042234421d46f583f20c9c59081f50d1605a410f8a248d17021c8324389803e003c0ab810883eb03a411889c08387021c00f800f03ea27f40e18b210dea493c5658389046608844e08109144a03a44f18169155e0ef482f43898f920e2427684db003e003c22884a106b6043c3af868a8deb07d44fe801f001e0fa408786f4838707d44fe801f001e16744578599004616743ae81f509da136c00f800f0f8e1f2439887330d16041c0e1856a8d170e24345833d04be1b3a457c3e9046a041c250432782260c1c19346f5846a1282345c75b07120c541f48261067914e68358f6f03124182193c32703f2044c27684e309b6008c00b800f0a7228549058aff0fde2bdc34986890b36163c3478ad9091e11d457686f915ba2b84574847f0dba119c8cb4539864e07e408984ed09d6138c26d80230042007c00b800f036a14e457b86930d12166c2c7868f15b2123c23a8aed15ba2b8437a8ae908fe2bfc30384670bca465229cc32703f2044c27684db0ed61fbc57f87990a721d742ce87c70f8626ac1da837f0d16185c39e868515d21b3c3a083f307ee1e0454c89e712e6039c41088a50e251a2e2ce89ab0eba1f0c3e384ed09b6007c00789a10d1622bc36783f3020d1a2e3648a5e8a731e643ba84ed09d6136c011801f15ba14e45708551023e1a2c2e9893706e62a643af87c70f86243e1f986cf062a20ae321873a8d172b7429c8ae10a76008c00f84eb0aa21d0c3b5873d10561a14345875f15d22b6454c846706e61e0448789728a731d0c3cc87750ed616342c885f115b226ac3f089b30e7a0dfc1b186770d0a1e042c28ae912e614e4233890f904224142ac463f823e14ec2bb432783f2044c40483270c7d22be27684db010e020c0d787c3104f0fdc36743278f320c9c3ad868f20b90c9e3cc808701060c9c2d285990b4e1a2c59289c50e7a185c45788a303561d7c93f89de8e7b1e643ba84ed09c6271a193c4ed09d6138c26d80230042007c00b86f50d122c3c19392430cee26ca193c8ad159e0c3c5ad8799121e1c9439e875d0ebe2c945598467076e0c9c3ba85f10fc20d8c2c24327964a2cec2d9853b064e22ac413890b0ab10c9e1b6808701060c9c53a80ed1402089c1fb81ae93972a1c389490f8f3213b426d87c70f860b1436748af89da136c00f800f0c2e1f1c3e186cf07e60fdc08784a1140120ae3cc87750fc226cc1ad86710e751bd63cc86950ea6166c2c785510dea1f0a31fc7f7101207e408984ed09c6136c0118017001e2e0434986890b52166c2c7868f08ee2c5c24886f916da272c5968b4116c61dbc310874d0a7611fc08d84670aee465c4878703105624bc31f41f993f607e4271811313f622bc3b987530d12008c27680210d1e18bc4e982fd0df9282627184db140b130c29b49fb860e044a4edc30d0e8a276a4f6c57f0bfd276e3b58373250d274e3cc87df24da1e6427584e313664a8c3ef49c78fc226cc4dfc4290df922be4578b47251a2dc2457d25d115e201c57248af9012202c5a341f9915e2b940fc8b52915f296492c8b788deb1dd4344868f0c5e1b3c39d835b0fbe0bd437e41f98fee2d1a0e1c65108ed044e0fc8113251e070a089c1f903861fc440388af0dea044c1c58b79083e11441f68a70926f1dac3a1920d0f024ac448741c3915e1bd40e1811303f224dc94d838b083e11441f68a66926f07e40e192a8915f070c0fc88af126e4aa24d3c28f133f0d3c913888893371d7c1a0493783f2202c95588af845e044a37ac1f903862d3a250c6f5137d070e08981f9010e020c0e18227094206aa456c425138d12860438227010a12840f485910b4e167406f80fb115a1d0c3a28aa0915b22bc3b588ad148225ec52148ad915e138c00b8023091e1dac4568a1315422a74552811f0a761e044b88973105620844878905241a15dc2ae85e5093611fc2338abb155a2aa43139201150209d494b48ad861a1dac04380830f0225cc41088a5064e0ed40d744a1844e021c04181ab02b61282414c829115922be1be8373146d1c4e1868326838707e4089859d0386) (ReplayFast.packedGroup 6 0xa741584981808a20d490d809c92ff027400182b48f97021c3e5497789fe489a4b7c4ff232925b622a927e82b300bc0ac496b8a3e2aea31fc7710c7d25a63b78a3e91d7063447549678a32490a4b2c76f23f119b63b7866c8cd71dbc335446b88aa11aa237c45508dd11a622a846888db115423645738ee215ca2bac7710ae9257e3b8920c8eff1dac3bf47818ed61e022bbc7710aed1f4e3b687d28fab1db43ea47d18eda1f42244c4570911120622b8480890f115c243448588ae1212192c30d06490ca618683288907115c241494d880e47ea494c3171559241e56784ff1595235e28d8a4281a3235c06848c391ae230a449c8d71125219e46b886691e725dc479484f92ee213a466c977120d207e466881e919723344654887919a221a42dc8cd10b5212e466884a916f260445b400b9302002a43fc98110fd245e4948916921724a4485493392be24ca498c98712c920564c38814925b261c4c24923930e24c245ec987117917164c885c4913b264444e48ef924623ba495c923132d232649188c8902f25bc40b48e792de239a459c97f1165204e4bf8812923b25fc4a6491b92fe247238ec96d0e3923d64b5871c91e7259c38e48f192d21c72312c92d0c4923be49586248b8b246c2e244d191e61342476c8f109a122de47784d0916b23d426848b391da13421a7c8b7069d22c645a834e909f22cc1a7484d91620d3a068c84f01a1205642680d080172054005481f903e002a40dc81b0015205e40b800a9027204c00552218a16488251bc03308ed28ae22e8a2a9453020c51b4417882e28a2302c45d0c0948163ba924482ff021c0bf417b810e05ea0c0c0870301060e0438182892b117c24a448d88be1232901c0852409029e04280a68fbb1dd43ee43b3862e0eca1d8c31707611f963ba87e48fbf1dd43ef417d810e05f22a8c4610aa10256041809488eb117423a47e38eea1f8a06ec31b01b90cfe18a833e8cff1ddc33f449388be124a247c45f091d18be231862e88e71174239447b88ba11ea23cc45d08f111de22e847684970c6412545858ef216124a9c45d240525464a8892192a6248239ec18d01921cf404852b5904220ba958c2a504d54abe28d84eea55714644f652a985ca49424aac92312a94a9632286550e754a8e3538a3aa5431f3c375424f849e03ba94dc523251f0bb437e4837930220da946c03b04d54a260288457105e210c472807100e6026c04e848302364a1e20a928384ea269a93fc63b103120de41b808ca4c3015c930527b8c620a24936c6650d31498602c836aa4bb1a8c37549a780e601c41bd89a6a4b7496c1475259928e1b02914c499240e14b2419c8cd1065489e8ca920791f6480659e808aa32b12742965099809601ca830c4c30b69417e155826aa0bb0d3c38e9229116109c6154836a84d309c40098268970b07641b54b81800e05d2567cacf0a0e14248ed42b185620daa5bec10d03592bc65be819715e12df67ca8191217521c640e887091730d3c46b88b890d726044354aff95fe44a25bcc02502192dd634f869d0c4e19fa5b8c7530f892db601882ab04e12d9e22e84f108e92d3e7d78b4ba21a06248644b47905e2cf64c088369677185429b4b3788ba00fc23b4a91810e2a42596c317240d2ca65738b010fe22be2592c4c30d292c863d187e095c326dc37f489595c2225258bc10d03612c4e589819703163e12589cf97032242f21d7c317075d2c3e3da904e90d321a4078897f10a124ee4bb893a95ef003457b4b0b8a8e1cea4b2c9650e392c0e091842703cd2bfe0c590e295f7006c1354af78036099a43ac92910e92bc60c58f82928b25144c088fa90a726044294aed81ea21564b7885495cb03240ba4ae192fe2362493c927122725dc48943ad862e0eb243bc86912fe21da43ec8cd10f92b762778ad98d6e1ad439d4ad388ba00cc25f8476959f2b2c8dd850d236d2b2e2818501238d24165818904958b009c2774abf826a042255dc7db0c052ace4e8821d13d12abe3ae873a955b1e7c1d64aa588c61cea550c32f02192a7626488ae918f254c463483f919a20fa54cc191011d21ee4a9887a952f117427c80390cb211da54ac197011d2a4606a85cb02f9297e2658a5e950f1de43ba86069507135c2698a818ef21dd42fe4a7d89b2134c53ac6770df929c60c48a4101921cf2437c95310dd299e019808094bf29240464a5982ae294e2b38108949f484c0474a4d86360c640154a49a4261b0a521c677095212420acc2b102b20202520c193011528fe13b91f89477024451cd2130d8125264918948946f13e404a4605807e11e2300c60509be180251ac4e109d217fa4dbc775084a26da3f0c7750fc128ae01984bf08f128a63c6876d0fd21b843e84a15862a03ec1c2833e9427021c1d5c317075528360388841908225fc41648db91b64a0c9308b4a940319e414348f791ee13424fec82111f527ee04689e78a56277e41f88cd12010eae21183aa93a7023441c8073106325bc41849c7930225124e2ca4d0e2527060d589ce935713ac2718a95083e17f24d0c5910c0d0e8618781690741266e18783a0931f021c042897b86ae0d4c0f3490f9322263a46dd28315ed22ee2df81c502e122be0648170914f1a2c04648a5908620864c088da8f0720d4045473d82e2486441a46f5811611ac345c83f119a)))) (q (q (ReplayFast.packedGroup 6 0x50ae15f8094a853154499b54278aa24ce2a12c70b12b624ee49d8913284719ac38d8574a84304ec4884927848209e415a46138a82175430989270ae9507e005941d847a496e1218241124522a6025882f11ca01c4039848506f6496a192c36f04a60c94147888f11514f069e0924292470a3c4918640a837012c9c58455105e239447d8071090614ac09d860d0406022c37a8839122223743a6846ca83313a4367541785a64882491c923111550562e59413833e490a0b0d3ff0a55054e0b0815306d5504696e882ca81f066c0e99242a633194c98c540d8ee61a5aa05c23900154cde36a86cf0f364cdaa04c23d2601501e96e88f8a80b212c4805403916623e296dc0c925b550060db809aa7ff20cc4804815902a21329fec04b2715407e282901e84af08f412b53fb91ce23f29fcc5210bfd4fde36093f5a426023295fc9df0119442e28f92bea03f13fc88580af203d4fce28781c1013d2b7622f8adc912b225491d53f1803202029f7c5cb03dd4fb6410846aa7d71abc37f53e9909623da452c50b093647ec452846c9523077c54843af8f3e0eba9f3c135021948ce91982569143103c45053e58c4e1cea9f1c5c90b8e19229f0c03509f24dea9efc6070b1a180a9eec5c909dd4f6e31d846ea7b30144285809aa7af160c2474abf88d601c42a98abea6071304981537b897a4dea9d8c56727612b7628d8adca7ab1a9c15a534f83024d3c0be53d380b6117c25a8966a753016c9d453d1a4364f329e7c3730efd4f3616e9220a79708f400553c7a78e03c29e4c4b313094f1e0008070a78b018497cc45f25f14f0e064938e8f4b1e9421287dea783108c0c053bf836a082a924d2490879196e2e785cd0c93192432d873aa77b0b7495d921524414eee4aa8848a77309fc32c824aa76f01149b053b5808a4d2c417882d10d6486c9b053b3836e47ea9d8c4a708e94ebe0728258a5b7115c02881b700164b6a9d6c06f063a0a2413353ab84fe18b412553a9896e26129d3c1b524854e960b1815506d54e8e1c2833ea743119c57541e383c607941b5539f81aa06029cec4ef03021e9c1d6539b88ea11dc32292e6a7330c7412c539786d61e2434f539584ba00aa9c9c6590c094e461a981eaa71f06e42df8170a71b10bc184424f849e204a9c5c19326264d2a550c15d15414e2635582b4a70f017402f836aa62313dc9884b8583ba2e122e0c5c10b8623d62ad890b11e9496e13b925b12d1244629d85750ab62194488538589ee4b3a9c1c69f27031d643c4926aa6ff00f49bec4f726f7159c23a487790ee082a9b8c23d26e14de600d826ca6ef26bc4448294a6eb2b64915537382ba05441b55371872e4dbe35382b92446023a9b6d215013d4abe22f92aea6d706d404d5369a6ba4d9e105887b108d498e0179262a6cb00c451f536380ca0daa9aec50f26b94d860db8a9d953a026a9afc0c901e14d760e0809aa6b715ec2a8535980a2142c0db8189064d4d5e35186df0d814d560638182a6a70b7404f53518d5e48ae043922aa69f108c49453118cbe4c429a6c04500e11a2e345808aa69704f403849858a3626129a4c65112a54d1e33b8698a68b13ec166803701294abe35792aea687215c41d53418cf6124a39ec1c50e794c0e27b9302a67f041c3b28108a67b0234345c68b08d94cee41b8842a6731acc99bc6b10e754cd6064818d11754cce242933185a6199437e52bb8d5608f495d532f8c6211b2996c45d09ee13ba995c50f15954ca6144807294a700f4529531f89ee4c7a993c2d3264b1abc53a530b8a1e4c2a991c0d70aa14c86012826aa63f197c59b528da51a0cfa088c48507124882085c1110022042a98ec5cd0e754c6e0e792c0a6330b041529317807609ac0128108a62b19942424aaf884224a22a4c549155d4c36986808aa6272d1c04553118d5e0b04367530f8f8e1e6437f4a59807a2962986c839106201c2985c1c501354c260469307906a486c5675305a43a48824bfc83d106a207490d897ea607194451b5201a402210a980c8130f054bfe32884bd12a52abe3ce8aaea5fb12a423b447b807e197c23d52fb884a1e943f2482b8c9e20aa97cc4b312cd487e90f8aca959f144456752f789a64bd627086cea5e724f445852f1807a1944977c56708f54bb625e847689a321bc26852eb91da4ba635986b125cf15842b2873aa5cb238441f808aa5c7160c09952e18ca61b3a967c0330ace4b3a96fc75d0f8d23b627b86510d9d221e31d80c908aa1a9c11e84d111ee23b4437888711ba05c412c80ed08dd04a6094812d00554b7690d809aa5b7210c04d52d98142485415a52d78ec215aa96ac23d05694b4e39a8662a5a319dc246522b8a3e48aa967c4bf08e94b3602d802aa597162c24752c98afe1232963c6a7047a207c47b52c58d4e22da95ad2b508d9216e42d894aa3f3091c8fc52c3926224e2960c19b24854afe30b85fea57b1e1456c52bb85ba0ad295cc56d09114ade122802aa4ff19e437e4aad83362ab2326c64d0cc21cea922c6650f9a1b9a921c0d502f9489e35388b294eb146c53a520d8b7e1cf28fdc045013547e632391958ce218ba567c04505ba0272565c04501392aee28e8061014d2ab606a8108948728041b54a3f855602024cbc7a5084a0eb24c8c1c51176000404d4987896612424c2c67709210ac603088d6853b) (q (ReplayFast.packedGroup 6 0x10f44698861042e011c0c4818d0e261d143a88b5b163e168c2c489bd166a1f5608d8146808f0db421e88d1125a23544ae88cf121e234c446830d14d62664042830305f2291c5478b5704ea1f5480e8dab109e0334a04804705291f5616e8091106a26443ea8b63115a2b24a99870a804300840078aa904da54fc1808ae8aa6b10f43a29534aa7f0edca9f554f80da0a52aa6c1251379552e39f877eaa931d2c3895547860610f41ba8a46aa8b2b244568b62aa870e04aa0c75f24d554fe1e28ac9247e2d7aa9ec1f513352c0e0438085160554ee010800f20bd54560439514aa731e444cd442988521f8a8c6d025038a4632a9bc75324d154d695393ceaa671a9c046883d12921b143c895318e961eeaa97c021001e09bc181826caa5b1414113c227011548fe04383e1249d2e0691f9219056e0acc2678b80aa571dfc3dd9529925a25ca9b6c51126da4aea375c5110dd5549e04688819102096221fc73f087d549624b88a68fa71e4c3e9552387061d8c1308340934b093413189a515d154861698308aa3f12bc4c2551d809a013c427466f883a1142220c66f0881487e41a921b107a207490f49a586ea269414754ad870e0cfa08cc1192959546e16e870aa667142c99948c783220e6c04883cf118e20eaa8cc23d04a952b608b94ad0992026aa8bc4ed09b6020c1c1825f05a249ac3b1875f0d954a661e99298aa2b10849265513810e020c0d84a1b8bb6177c50d492590962492a88c29b2a1f19ec928550d80da07f466d54ad819a045c0b84047808e52b2a85c32b0552099aa46c50f2919542601b82c901290cee1c2833aa9d7018447f94eb12aa133c37355078a324b22375c6eb01394f469e888f8aa0b0e6c15c54b5959609d4022809b00e2045c20a94b4aa07139c0155403a80614a2a80c81711320ae2a7fc04d0376026aa7ec75914295046a08807095f7003457d46eb9092255437554fb8a12533aa7cc5130962016c24854f78a0a011429693ff00e553d624e896f27fe4262a79c81d057153c61998266a9df01844c254ed83422a4232ec6ab2971192e32e864b0e7553ae28e88ff11f2255448d85eb0bce06d42b680a7092a0b4c33286eca9d314042974a0d85ba28328d6c5030a0246b2a0dc4ff2835506626b9418a9cf00cc23c54e5861e104445c466d8c4219b2a71c3ed0f9153860e0948a837f06fc8fd54df8a061c142974ac5810e173c1d38ac4a9a7142ca694b3789e22cdaa6ec5030a59536e32984fb059a48ba999c0512436238c999809ca9b348ec46f881d129218ec11e86a7246a5124362831d072e1eb420054d7928a1b02a6ac49f08d51a9631086a525862592a69c8e324360144a29809b29a315b4a2d4927924e2592a67c04b0909533626586c0a997194c36654c989e2129423a54c781b615424b3c45f094e259aa62c0612987117c4b354c1a3fa0daca5fc4490611228645082b8868b12a498f414d823e257a0a2c14d068a05129a0c06526814d8e0319362a97b13e423a49df8116277ca39438f8856060a03ec07d071e0592a5dc1df030552e63e786e6a96f127c0228505106a20e490d8831013a026c0399489022e105413a94b586f6208aa59c19113212f3e5ea8bdd076e2f3aa58c0450a0a05860b08070a94f12b4a5354af8096126c03854ad809226baa55c2a504d12de601d8b7904dd52a694a8780a94f15fc2d654a58a76156a4f3c9e701152106022850523f62104a4454a38312022aa50c0610a3a123a968c51b25a12f7e183869e97b72f645ed846717bd0e2e1c58450a93f094c1e84ac5958a0602a4ec49f0a55526e0069378a93325c43bf549780760434a4ac02504d9524e2859452a9231414295548f80060952a46c1c523f531a63ae87c298c731a46318bb5076e2ee2631cc6907720ef4631548b808a50440394175819221bc0ba547f80c2261a634cbb718c20f0c63452b5a56a5222092c0ff28fd048609281210055522624f8070a90f141404e4a0d8a0a0114506809ca90b01140258d989323486490d850f1321520e46e846ca90304ac015486f90de20ec048547f8eca0d02a1cc0450131264e3c694390f7624b44c9547d8a0a027aa3dc0510a160282a3cc5050a5951de4fe852ca8eb07d44c148a7914e11aaa39c4ff0a5951c627484df28df1ddc3ba86f8a8db0114039546b80c61242a34c03b020d22ee90b88baa8cf4984040546588ea198aa31c011001a04caa30c6a30a0622ca113c045044d517e0da856d0bd951761e783cd06da0ca2a2dc1b50bfd51662c4848ea8af014424253b5830e4ed2a2ac7cf0bd529265248090a8a7014424154518b96074c2ff544f93be14ba941cacb013601cc0388415022e4a0aa26c32d020d512e41e808ca8931a9c15c54478096120aa22c9fd08d54ede09e8187019203c4428921b24324eda478c88f11e11b5625a80810b2e123a149c27705251b3636684d90da9510e2f89204a883172c0bf427d8056293413e836a934b2694220479b8f361e74277537d807a129c9be42198432028c0f7543f893214aa40cc455093e2062a1ec7450f0150ee3c9899a845b08b41f38450a8731e343e8543787ea285221fc7ff06f21dfc953843ea86b14142969405013950ce35786d0a8631e643f0542f89e614da9f4c1c50b7e4fa404d48a990722cf446e923b115211b2a16d3fb12dd) (ReplayFast.packedGroup 6 0x3a3c37b861d0c221f3c65754c1aa020c2c22a85230d5e4a6ca3786ff0cf2558c90180190086017498094c1030a5564212817aaac70c2c0da842b2abe0764a60555f86260c3caac808b106a48640b78dd2aa0302bc16982ed01465404aaf84e92ac5540618783111c021aaca8082baaabf559436786d10c86193c3df8e9d2abe0c2caac955d1a5a4c72ab2c4d72ac73a74ab0d55d2abf022caa2883caabb55640c28193248636eaaadc1971c5d55660c48dd2a543143495055578696555aa8dc08b107a2324187830d2a360f3c31887ad0d99555e0558d9caa970ccc134550d83f654329f4c50f27d14b6e28592daa73712f49cd5361830e4d8237bc9b30ded4db616e936ca9c3143ca70465d8a1a197295ac49f25691cf62df873c82eb06340ba4a138a16284aa53c7fb2a954b8630a94a6845b0e041164219884e0862477c2c125c1116e22d88ee8c4b116c31240d186260342251c27909451c0620e8700a8af142ca2b47d388261f4a9bdc03d26f550f61b9943ca877104ca1d535b8b8e4d6a9d8c03d2761496692c846caa870fa4aa154bd807252f2092c385024950de3af9436a3f31ad48fc555589c21b42aa9c6ab05715546719852ca51b4a34134554d8d5654faaa3c08d24460ae2719c9fd08d9388641e86ab29e50d2e1a5845506260c446a680451c410d2e1578e3306951b5634c869f0daa19faaa2c6ab103a54faa8dd51b01190d2e72b805b096e498c1a5553f861e0c4415c4e3388aa0c4c18880511c43204c705c8350119379ea8092ba95db048c0f7434baa7e36ec05e95450696064c0cc8de6869736eca9f80bd2a8a016c034834b06260d24188830d01162bb441e8839110a2154077813526ca382c6f0886304a9382e0458b3d11f620f44648505061e0c349e98e0b08ce14ac5118207079638ca705c08b107a2214188830d1c1609647104e0b811620ec43d883d110a0c44186860d0382083412c8e0b086e38aaaa2c5051bea4f4c0c98a411d1e20d441d860d0382486c43d809f041a0b4c2179527858a549aa9fc0c11cdd2bb6189830d15da022aa99c6310d9d54c640e9448aa3720f4442951aa89b0574a26530186260c4498049bf937e1be282fc03120bd54be46c846caa4f0abc18454f1807653c29c9c5672725546e188830d04b12bb65768838aa2f115437a481f8a0a11541898311008a127c296881f120128a601c8a28aa2b0c4c1869513827a03ba51bc4ab146d540640e944aa9af012ca44545389fe1274a67540f83a6172c0ce817ca573199495c85fea6a7141490d9352a79f4e9404053c38c6248ba294c8fb0a514da635e88b2a6bf144c24752ef8a3213ba964c49924754ade07c802aa533010c97c52458afe12cc968523f80c24f22511c501144548ce022935ca31f258c4c187ba954b1184552518d8c2a16ba8a5c5170a6d443e0c393c2a197010c55f5025897a2a5a7d9c13d1f17061c9af4ddf80964d2a6d5d4d712dd2d8e28c857f259249143004b5f80c2259a5adc5030e0a14b259bc4bb0cb22cda5abc58709192d3e01e92ee966b172ca074b1f8cca533a574c51f29a52b2625d942e9553194423b4a8f89ee129c535c65108e5293e3cd87c688f713dc23d4a47a46611b2511c60d0a55284e24d945293ef05fc0c180d5036526f62bf85ae934b143c04d4999806a02524c7c1c126d11c0610d838a87c30f8455746fb8e02138437d495d89f6025246ac0d502f5234622f8065256d233e2c085fe8def1f8c4db841f07fd1bc637886f709dd22b63c887ba8fab06347ec4711810e020c220cb13169d10fe2ee814c873f1d9407f93a2873b03eca89432386fa1dfa023c37d038500860108113060e00840118b5f15d2200c5ab402194d6021c0418047057a00848658fb3064607cc0c481af13ed0c8e535843f14d6011c15e8021010e432c1918ac9073a021481282d506060c14a9789a5148d0c8e0438a6b008e0af401090cb010a40942759515249a284c5478a2305ba06dc8c6918f221e185c4b5402194d6011c15e80870042097c5238323159248fc94c924d0762284c5af8ae906a610143908a23078e0dd419f89f701be03ec4de811703f61102191ca6b008e0b04043808307363e2c87b86a7060a2ba41dd83b9149e1b12023ca6b0106011c1da82d106462ba4a9f8aa927022d6c1cf843f85f22a3a1cfc3b514d6545c523837d0d7613b426d8087010a2d5c365923f03862b244bc839b12ba546c7fe4323860a29aa023ca6b008e0c145744047808e101c2069544808f29ac041804715520c8c4fb83f11f66038c8a543238646011c5548a6b2a8e234c4688861125a46241f983d916be2b241cf81691446483c58f87650e2210fc5ad83870b4616241a089bd166a037c1bb87d48e2307cc100898f2a990c8e0238087010643147c580e3847a549a023c42f14d626640438085061a0db421e88d3119e085c0fa80471bbe432c8628ffd058a08f4a8e90f70d4e0c8c4fb88ad16be1b1491f89431592204c4cd80e30e221c4a456c31d0f5a1d2c1fe8713072e038ca80432387be0fdc564953916bd011e1b6843d11a224b44698975042e29ac04180471f663eac19189f707be0fdc5648b5f073e54c2191c18506461c4c9e780ed01ce2d6c58f85a313790c8e18e8083001e007c3a2875106462d6c58f8f7d109f168c083404786da))) (q (ReplayFast.packedGroup 6 0x593633286eeac9705742b485b6ac3b018424753e7ac3a06e49f354698eda1dbc373445b866651a2121c24308b51d9e3c283390ad21d9ab24d5651cb9591e0c6808aab3f1c14acf55c388da11ac31895c2ac8b1c14281955aac870b6c16b905ca19700648655641a7524552b1fc4e90aa22b62b1ec39b170155ae2e5956aac770a2418e8268ac73056c51f56378d6e1f82b1ad09f2bee418ab19c41907ae24a2b18c53b0236217e0a381ed83da217ab17c53b0f1e23d2b16c789072958ae24d9098ab6b56d40384aa180762a82b14c5071c5d49f6310874d126b190493e8934ac4f2e1455d5625831221bcb0e562388c6091c0155621862a0432b0fc1930312427c0ef90628d531aa42de88b2ac3b06249c7561b8b02518ab0cc6a30e0a023441e8835167a2554a3088fb0dce175c29756178eb6198a195c32b072957c628195f0ac2b19c434e40558e0a115499e808d114e27ec31c86330d7a20d445988e30a7a16f42ea89310906120449c80550cd5584e27f88a8ac2348fc8ab560fa242583630891c4ac170e041b55609848a091c33f5607a57e51cab02c6312679580e3088530ac031e242da55ffa8e22a1aafed23f21b157ee37387cf1fa957e600193d4abef143471755f58f121a72af9c56906720432af8c6a30dd114a69628528abdf182c7a855c78096571aaf6cad9137d571eae38072abd716fc96249878a3a261aaf4c78906d5571ea23848529ae046cae355e78ee616d2af2d5410215251e23689470d89578e91f912e8bc7178c45955e1a146577e91f9090abbb1a8c28488b2abb71a8c28488b6829b245c0a655d9883e1f8aa4bc07100e604d41449496ab97158cae555b18e0a56c2a3bd4772475575e16986faabab257c5848926aba715ec39d55d18f4e0ec2ae7c1b90b7e17aaae6c18b07361ee289ed2f92279572e06b935aab9322e429e871cab8f257c5848968ab8b4be48c555c38aa6525aae0c4b3238156fe92291c0a587150496155bd8d461b0aaddd1f90e7556e63eb87aaab6f043c012826eab6b0384409539f833e4e7aad9c65715b151fe1979496a3ff1474a3f492fa3fe2594412892ea7cf082c06393e6912b2254ad04a3f8062131c51f46c791be25243634a478c76291aad8c63b2b3d036606c802aab5f0c5418c826ca397140c27f91ca829f00bc0a780d3021156b6263869e854f0a9c14c836aab572b6437f55a9898e498aad3c1a10301569648b895e9fc318443068fe0a79f131c9e755a3829e034c09955a18d4e4b52acfc6a324b1567609781eaab37154c234558780620a9cac35599804a099aab2c51d2ac922be0c388ae9297126c8da48cb9196252aacbc00701e9565624d8f40ab232e1433c9590ab270bc40f29202ab232e140519250ab1f518447c4271853609c2ac6c49f09323cdaac5c0d90305562633c9250ab0f0cbc1334869827a443c0c380c910d156160dc85bf0bd113462df84d1221d560e3f184372b0522f645e884cab071f3c679558181aa067c084546981aa0684a344e278b96389aabfc591178155f648e8942aaf7065c1064d598d5e3562abcc437041955de0cb819920dd55d68ee90a5221e43aa475c8eb2aea064c85e557591d641929cac26527294c86008932085430a841978268a653010c9948afaa523065c0c9929096970e6c8744b1381122c4c5a55573832e44a2ab8c1b31c4e06baab7cc8f18b21b84645556da2be4e248ea556b83be480c00c8182aad3065cab1556789ae13a436855658eee1de40308494952306140cb81931696460c5489082aac744340cc90709c4306441cd8e2101215586281850123cd557e27f85011e7155768828707220d556e95f852caab33c2c3838f0caaaf17d42fc85b0aaab4514305913ca71308f49c4554789a65552aa2c509288d546e7198a229ccb1404717c5bf11652de61998b7904d204d4144807498c304f49a5800101dd227e1508e648f7316fc0dc81728e330c6c18b81808e2b183430891e8868f0d1ca8d434b893251ca1a3c0af011a20f41a58c61068d0f2e3e685ea869314840ef82f9014d0d1e464881d0e320d241a38715061e0c4418686bb1c5e37d40cb83cf07965534159843705c61ee4496889e98c30b14630551b869636729d3c1a1274d540606a81a100760ccc08754e98b9e4c72a60c60d29d127f64fe8530a81b125ca614c61869631846ce530fa89e022a752c0150052099a732c32b04d1389e06a81829c0310644944de98ec649aa69bc777281934b638394f498c3555c189831108aa02bc6308d37011a20f441a881d102654fcaa68de898c334b463086530d9a1eb47008e269c6b0e043374e27861e0c34aad808b107a2074464954d079e38d2700c6530d9a0a94134875f05da148c357930e98c334b46308e01032e0234a8d883d2a8a389a700c30f062238d4355954698c334b422a82ed18c2480c021955b26013186357929b0cf2148c17686ff28de10ac0da830b061e0c34aaf81df03b20dac8fe8309070226dc6304d2d815e555c189830f062211546968d37011a20f441a881d1026553415c8de9809638043508de91ab319dc94d4d2daa02555ca608ea508aa34b49808043014e137c28e95611cca012c6ac4d2d86165574aac85cf28321734696882a9d4b530405780b11d4a022c41e881d2a9a3a72752c1852ab2077c74e8e6f1d4a) (q (ReplayFast.packedGroup 6 0x17cac456798322596ab31d5a52cc648fc0468b3d11f6288cad99645278a47d2b3bc19318c1598ead2923f00aa591489b565f970a0354550565b87365124003816e9c23486470880a6aca702240625603aa96208499755ed8f6a10dc1e855b38e12580aad2c089018a01560578054aa4354848de849b1e91548624c849f1e7d073e0e78182a8c745dc3829164a7eb064487153698b72060a885c4ad09213a363da95bc9c9f0af444f4ddd9ca2126c6a346c78e121b1a6b1c63b128d0156061805498ff074c9554a398c761b0212bcddb1bba0daa02ac055092e548412b8a3918fe3a2474680bd1e92126c8de82a51c2d31fe02a849704ae02f451c952108aa0a9463f96530d4e352c6a38d631c9e46043da8e171e6a023441e88351292486c47188b32cc601446b186990cca12249ec856d0b7206d42f0910b1e85393e22682bd06120b4c4bf4d638a16143c79a92451e8531fe51c8c7f23021ed46b186a727ea1b1270bc6772792146c96896870d3a15f432b878915b256926b1ca3900aa095ca908631054a126c7274c7f80aa126c12b82a52a4228e422682bd06120b4c353808d107a20d44a4881d24364f5415b8239072e358c31886c126d21b1440087ad18fe08ac1ff4d63854a113415e830905d60b9c1698d372d0e09ac44f90331ca22b2ca1c836b02a6143c0da94630b0246da51cd52104ae015424b8499093e28e405e8edf1abe358c79f82a52cbe19dc28d92d12d0e0b4c37e857d2b6528e602a8257017a127c24c9521054a385cb4386311471385e3848ed5011a597c41e82d31292495c3da8f1f089a384e15e830884af095c05e8f4108ca1aec02a952104ae02f47098e17011a20f4442894b092e596c96887790a364f2433b96870d3a1e243c286630e6e1ad4ad2c9bf26c5385e12b915e9c27125c318863b1e26385c709849b22aa19dc28d92d12d0e51ac34a857d23fa1e14af6425780aa127c24c9521092e02f4ad2808d107a20d44a4888524363cdc2828677248a4f2428d92d100861de42be809d05a61bf437d86a10d6e1f841ad8ad90f0a1a5434e863105121b0438482571e35569605e8055093e3b62a90d5212b4a4752b32c50f23b55696ad295212ca6597628886a32cc9594e05e8ed6ab4b4c24a90903eab1f1a8c823968d1fdd548602a849f2a4202f47a7552180aa127cb3880bd1db128e6353808d0e1228e2a08c70323ad4da636288030d814a1e02d8492a03f2bec97c4f4783ae17fa736c7310f8539ae02294109c2b1dd437d4e11836a05ba640d58f16b52ba61ee818094bf0094009810e80ab25b4061933d011a18c459e88fb00aa2ba480a901d2c8a1c2480d968f2ab614c4259968714be20141838cdc95d3015499e8631017a0a94574968b2c8a0a940468b3d11f607cc384955b0a62297c40287b51c22113415e8c809c23408cb43901e95d30154061903e80ab023441c8831267a18c44b680bd0186015494396911e26384470a804500e65a0cb2982892d0e59fc8aa4055811a20d490d80bd01860a9402a844d057a2ba47368e6b0a0a54845654e6d854a023441a921b107a20747a4850506120b4cb2e4ae9854a0af4b488ae91cd71134046883524364cf4318830905a64884565851123aa393eb4391b495d35a447a0405592da02f406181f315d20154727967880ab023459e88fb00aa3d24304949095d3030c05e88a7267a1154b488f4723021ed4574967b0e064752727d67d008a0a94046883910624cf4318896d0dae5a1cb3f8e6d1cd646f4b2f82d5296e0b6409c89a695d31ed4b48967d026a0114152808d107220c441e88c9106a229c2a9933d0c6225b405e80c308aa1b5cb43967f1ca6393c21896970076525c556831d118e5a52218c199027203acada83d1048210c44d34055811a0a9459e88fb106a4cf431888a708aa3d1c7a48d611aba1414b3a964526d23d5c2dc96871e7e01545748f529e8f0a94046883511c6486c41e881d129218c4b4891810d4e1ed436187031e8e5a1c79a850b27b2515ca4988b3124e047c2f08e2dab4a24fa715cf1b1c5a38acb3b9176a50f07cc05e9681011a141441a883912da486c4188f1b1c5a38ac022967d00e62b2ca5b809b02724a1ab4ec96d22bd4d1e2579346acf359e4b2291eead373d1c3538eeb2d1b1c0cb4656999df6584c8705697a1223bac28588a901195a5677a967f21b143aeb2790eaad271c0c351968cad231c24b3a46c78c761b1c91d568fac0e404ab46c7b503322922b45cedf2d12206436b808d0c62584cb43903cad13591482d568789664d1a0f8c42703e156f638195bcad0b40840cc8ff0ad0702344b68e111c2a594c8b1568192da4592b3fc50b115159f60468b47269959ee046883d1292495ab3ccf491d0e3a2c8f19677aca60232aa5c2bd2a9559d6282955aaca7144402288351072486c418809b013a594c0385673a6c6530ab38c2dd2cbd59be0cc80eb076e01c4001936eacdb3c442578f12acd71a8c38286c2acd31a8c38286c0ac9b1f34b2656678a22599616e897f92fe0232b31c6310d895986a748182acbf1414046883d106a207490d965ca88b5114296565dabf20272b2dc28904ad4da6282936928f1596632b875f04d14fb62a993ecacaf1a7c34e86270cc559560da8236aca7045c20a82df134d594628388a8ac9f0e6c0c88b810f05) (ReplayFast.packedGroup 6 0x427c28688b30b76156a550c03b0ed30be41354339ab4a014c2188ef305ca0a940468839106220d441e88c9114e4cf431c86310ba614843b48abb014e003400d804300be017457d95af04da4e2c03882bd063a04ec8c08d37032e57b48de8e6123c60ce48524769ab4a10c40468ef300a60b9441e881d05a60bb43b4918115421a9cb2793d5056e43a400183971c4e4e2c8514aa180a656942188ef30ed2460416985d3011a20e4418883d103a20d499e8639114e25b4351953f27aa0adc001824107324e2c038813b134e39849e28e528ed30bb416985d3054a023441c8855106220f440e8835267a18e431888a7057a552c13493d5063a000cb3b8071214604ec9e28e6121210b96152808d107621ec41c88551062229c2a9933d0c6206d45a582e50ed2460455086d72cf634dc86e8b811a565944aef803b01aa56bcb404d2b9cf2597c84f4b81832e023441a9219107a2074b2d86d721ca5944afe4aa1836a023441d887b10722154418883d103a20d4453933d0c6618e44b684551b6a07740ec86a72a7e43748ea88e30aa625b422a8aa11ce60c7a550c0851cf239f484f803b01aa2a841b5805f2552234433294fb236d1da6152883910aa20c441e8955106a115415e954b1c9e4ca41348315063a59dc84f90a50ed25944af047699b72427c35396350e062e1432e866525510b960da808d10722374418883d103a4cf431986390c62229c4b6845505a60b941768b81230236d4353953f27aa0adc0018241073201c409d89a70ed234ac5c295c3271636da6dac197011a20e442a8831106a486441e881d0d4e54fcb2d90e91ba20c7c8724b8185da0b94169808d107a207441a82bd2a96393c13486a727aa0c54001938b214636e45c29634969706d4152808d1072237442a8831106a486441e881d267a18c40ef8b4b05da59ec69b909b2302065c85d804b2716596c8318dcf2b86078a5a5d33d0c62229c0468835243220e4418885503be174c0da883d103a18cc31c845516962e048c081972176012c9c5807102763984b3c90e89703077c2e982a5057a552c84d932904d2587ca87831d18c236d46db9063214637bc8484b4ba67a18c4453808d106a486441c883110aa0a940ef85d3036a20f440e863905a60b9484d9181032e42ec025938b00e204ec7308b4b170243a285dd65b278a436284dc5d3057a552c72782692c3e0c5418e81e318c236e277dc337065a3d5a779c0532d39398647189112a8937be02595dd2716170218fc1970a1a22cc35485bb1262258c44589030ab604f49c58c6100ea012418f828e9153238c41a481984161206932808a8863014c02a8431054a2062218c05500a637c46f695a508aa120488f804b1de6093477d86d705da148cb3d933d0c623984901800d0036017457d826d057a229c0469181107a20d441c88a9119220c42838071225637bc83791310f6a10c26f7cdef1be60ce619783391eaf56ac1b54e6180aa1b5c730906f1eae06d4176967b1bde37cc15e8e4f15f656440f190bb241a44aa730c6d71cc23d5e8c081b500aa023441e88351152207490c85072cf244ac0ef90ba9df73bcc126805300aa120488f912f009601546f88ded08aa4cf4453808d0c7218cc41e88351072252447195dd106253ec29e909900e219a41bd828f22622224ade87af12c53bce0298055103325b487e448180a6569402a95e300aa1204286881889030154046883d12aa12048984819a78a44aa240c6a300c21c0c9e2898722561994a5c40539032426c4b6808d167a23ecad98053054a3c6a029c8192cc6426c0468b3d11f656cc02984ff1e7d014ead288192cc6426c4b6933d0c62023459e88fb2b663d5c78d852305da014c053800d2b5e010c00c8d37106a238c453855308aa556c35e8f3f1166121424185b90cca15b494d86970aa24af2029c0531eae25b499e8631011a2cf447d95b314463c6c41a9219107a20746af82ed2cf634dc2408f53036a077c9488efb2cb64622240ce4f03c63d4a029c1b512da023459e88fb2b663c6c41a9219107a2074730805309fe557c78f81df2cf23bca029d33d011a2cf447d95b31446037c41a88e3107a207431c88a72c8a1154aad86bd116614f42ad8903104a3cfc4938481090a014c4884f57811a2cf447d95b32c8a3d5a84dc8192cc6015478180552c0e1c247864e61ac0a552a44fc05512da3bf240cd5a52c8a023459e961311f6598cb4195b32d160bb42918e611032029c021938b21352066ad288190c62591404696132cc62cf447d96832b66288c4b6915d054a5a2c176967b1a6e227c73081b5107621ec41c88551062229c865909522fe43760c9813d18c259bc10450cbab4a25b4b22808d2c26598cb418b3d11f656cc511915d054a2064318968b05da59ec41e881d106a486469b889f036a077c8c496792d31227e15e8269113e0c540f191c89cc3206431895a512da591404696132cc65a0c59e88fb2b66288c8ae82a52d1634dc176967b0a4620e446e8831106a486441e881d08aa00ecaa595af2b864374053801b00860174865826d00e652241b58185067204ec20293012b563984b46c9a7048209d49ea50dd836a2e140f1917f2cf24372ae1c32f02ba570ab45c08d167a23ecad996452c26473ab41d663011a5914b098055224156ae3ed95cb2b555a065508b84acf7))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c9ac93d920c606d40bd4c8580a60a8c15e933d0c6209a40468b3d11f620d490d8639114e288cb3a85050d7e53fc6428193098e32341fa8bba990b2bec48884c7147e1a7c2cb8c8498c3581402980c1207e014c4b082a3057a3164018826b0472023441e881d167a23ec1228afb128e56cc9ea82d31b5a318262cc96118b2581402980c100a600c415182bd04d6091411c8afb128e0154046883d103a4f541698cc51be63182662c05305460af4018826b048a2bec4a380552d223824630c30908864f3a62cc05500a6258415e80c1200e014c02a84c71726322a5ecc1a12485258602980c112c12e06221926092db1ddc3b9869c92c32584029896d011a4cf4453883d106a207490d88e317b2405435384352cce2e025ecc08d167a23ec41a88e3243620f440e88a7267a25b44b080532b664074b3a86bd28c64ea421a915c97271c248084b81ac82458a4b0c05512da3ffc87e9691220d251e18a831904cd227e175836a81334ea4809405380a602c404c4893885617f2387d2210dbe515a21ac50b00a2515ca4993cd29fe4d74aea4099913e093424380530a4a015404482a5128e4cf431880991db21da45c081b31e46130c5dd8be5175e0c1417c8bd9179610d421b82dd052e1c3c4498960970318c415282bd04d2130c5dd8c8b07ea1afc646476983263bb204cc89f0076251c1528053090e552c76c808d107a20d440e921b11c62e0426186990cca515c3b4809905ba3d3c9a38f36813300ec9ea8bcb18b2000c11c8305013209b466280fb03f62e4a3b4c2d30ed24f525c0c1971e452c3e0db965a948f0154783494780aa121c783489f913e02c4029489f890e227c3538b0f0c7648ec11e8895128e237c4708a47246a207441f827506de51240488295081e0f043c8818916f354f44444b0f890e227c3538b7900a61154769808d106a486c4718b0f1702145c630850b00a24f64a4988b326ba06d42b685b91e2e18542ff4c618a2e1494788966d14fa19dc4c292d10a6e1bec02185f126ba3c5a587ced305ba2c3a5bcc48700a614941698b7917020bac35388951a7634e4769897f267a142c3188f112cda19dc4c28699055a4d8a5c0c96d1e312de616984870d4625b4587ced30a2225fa44fc487113d241e2c7869e91eb47f49cb448780a602c447a82a500a6023441a88e3267a18c424384c30d3219944838b81161e0114a2b938b21252c3e152933d011a20e442a883100aa1aec0448b790f925a140d99021161e2fa25bcc631057a2de25c0c05311ea121c26182a5267a18c434c8907011a20d490d88a70aa619dc5c080452cfa4d749c58135260e2d2c8584b8180a6241c47a82a5267a18c42618487011a20e442a883100aa1aec0448b79057a1f24b4281b317ca1afc5f44b7984d20c74b3b8ff0920f23d4152933d0c62014c26186990cca121c0468839106220d4471883d1192229c2a9831f120e2de40229457292e0c748be81972bda47125bcd33d0c62023441c8831114e154c18f84c3090e1aec3e49021161e32341828cdf086e413a550c11b1221241e04688391062229c2a9933d0c620c7c15284c30d32121c41a921b107a232433b8907008a59f49ae9497026a0c749838aa1032e57b48f74aa1ab8a462c245918c920f0a9499e863109861a6433b808d107220c44538553063e121c41e89490d761f24483902320b62c3c21b8c8d060a337a483d0211d1a413a243c2a5011a20d4471921b114e154c99e863100aa130c34c8665090e015433b89072011121e24394572241121e41c8831106a238c02a9005009653ec24380712ca215b409a918d2015241e567913691eb014c0588053011a20e441888352436229c2a9933d0c6225b447a8907202e01149ae807327160a242618acf2cfe2de483c490780a6023499e863111ea20e4418883511c6486c453855312da241c022967d26ba01cc09a82891a6e130c34c869f0cca515c3c48aa10f0a2de47079159159e145430a915b0b5e19e42c082f91ead2de6b3e81352d0e2b3c8b88b4b8c2a26f2550c63122ae322cb438e2b0e0645aa483c96d202d23d641c8831106a486c4b680551ffe2b3c02291052cfe01cc87d8289268d23c618a960a886312bc29b4339aa160daa18fc2bd16f10b960468b3d11f620d490d85052cfa09068fd81fd292101760c9813d14821a2c41c86311062215403a963b18c1014e0298f4100a656942188ef3054a0b9419c824115760c7c02e938b0086012c90191ba80bb023417282a5048220e441888dd107a20744b688f1009658acb2880711cf639dc73c8e7d213e476c09d967b2406570c02e836b080a5a32478cabb23690c7ead28431267a023441c88311de6014c17282a50672090455d8855107a207441a86330c72229c4b684550dae1a8c48388b30a7a0c7c0c9813d2716545463080750006012c024836f0572394c147879711e10c7e4538455011a20d435186d7120e22cc29e883910aa20c441e881d267a18cc31c863112da553455086a9063e36dc47a431f91c6552c8c091b529f61dbc18f4aa1a36e012c730813b00e10906046883d103a4cf431c8631114e25b422a82d305da2a8412090a327aa00ec3b4c2390ed12a86169808d107a222e40e95f92715090635182d3011a20e4418883d103a20d49ea800304720904039807102860a3c44588651542) (ReplayFast.packedGroup 6 0x20e446e846d107621ec418883d103a229c2a98631098638240449009209e0c7c82490210c1e065c21b82112af604d40da8dfd1c020b0480b8631060a0c0c624869f04a64e046654e01a8321b3463e8e012ae1382626185150c2a50ba18fc4f309860b1418f86cf245e4bdc36690170d424134a1792d50c2a0b4c4d9956e9bff4c64af24df3aca640fc6f981f3114e023441c88dd08da1d34418883511c6037c76c903509fe4264a6b944706f658c26f9cdf3207d37f65dd931902160c0c9c14df39db2229c2a98157096626f40468b3d11f64124280949d0c16413a4dec617137937be30590109a77227c37e46418a06414a311c6230c82030469d4dad8c6249b269dc2af00a6023441a8839167a238c46e88fb08da18c469d8dad098e56a402d91b924da515a69dc053169637bc69d8df1811a20e446e846d167a23ec41a88e32436229cb3a8d9b292137be05e912296970abc6304933a436238c6cd49098d56599a320c6230182014c8218641055e023441a883911c623742368631098e56a434c804300b6199424290388c83140c27f9057275240e2311cb4b198a373c029967d114e11540468835008a093441c883128da2374236837b0e9a496c409853f107a207406f855b06f6496c4848933111e1904147862304ea0ad20f6c53f03d9313e04682e5296d2d2e6628c4f1696373e0298f4c9697037c029967d011a011409a88351072229c90d88e3106223742a9946d08da0a2431880c31b9e4d7426186990cca515c5a549ed8c2a144c4f64b4ba3ca2d2c8e04dcf9bfa0dec1448045220637fc6e7828b013a026c411c117082a208a627ccc5011203140298f4d01be014c22a808d008a313c98091d303e63a64a5b4c4f811a59f44538553167a23ec41a921b026a01140298185021637bc22691d30a0a5244627809a9bdf20e446e846d0c6220c4a368289106a238c9c086970d3e1994a2b95c09bdb143c7354dd1831243ba6e7c50b0a22448c9a391409b735064a144db5a7a647126d6d4911b4f18448f64d9b8e1e258269dc0bd225934ae3298afb2c71337e329954a93fb27f42364cc580a6412a635c6111ea1313e304965498971a3c3664829a09a171482746bd808a50e403982d305120c222e2c70729b9170e28885bf038a515221acc4f18a21fdc625429783824f62029c0530182014c05585c300a60abc14b80550b8a3164048883d106a20e440e921b11c62374236846b0c621a9c35e93a9207e331421a91b48d7b17143538c6b2cce47522e2c5c300a60a5c02a85c50d7a55a436b93a9012220d459e933d114e486c47188fb105252444b0960e90531af441480550b860a5c2e2956901222cf447d95b3209d331688f94570cca3216263869898d70a5c2e191812b1e41125c9c1e112d5277e33295d69053014c2e285c300aa4ea436b808d267a229c41a8b3d2436238c47d88292d2252448938961a8ae524c9ec922104f22594584843e90534ea47f4900503322e4c4ef46bd80a60abc635808d267a591441a8b3d0c62238c47d8a232b661af426386990cca515c8fa93d3239d1af6635808d167a23ecad996888b8b0a5c02a808d167a23ec64290012d2246222e1c0530156014c06085c3052e17148c08197012220e446e846d08d620d4471921b0d7a1b5c414903f00a2515ca4993d924424d7413c8965029a24fa414c5c500a61af49d491b48d7b170c2e2805312c20304046933d114e20f441a881d2436238c41486bd208a1a9c21a46bd80a6023441e8949052e171406091810d463a3435e4829818220a466291ba905303043518829198b016cb1c4829acce40ca35ed667208d170e02980ab0b8a20a435e86d70b85249e20f86fe8b87014c02a84550182023499e88a71be237b4803883d106a20fc31c86330a160144353897f103a486c47188f70906121416c892727b214f42f08939127e047c49888750b86072a61bd215056d20a62e2805300aa1af49d488288d7b014c2e286bc9053030488f46bd80aa0304803965d225d17160298961052e30dc055808d167a23ec5118835107a232499e8639114e037c1268455198a065c66f84ff2c0e1af435f88b30a7a156c481890d105251743cb839b0b89337e0468b3d11f656cc06f824d19be4ea46958505207934ae99e808d167a23ec0cb8a23106a486441e88c9103a18cc31c88a708aa556c35e86bf116614f42ad8903121a20a4a2e830f0f2e258c2e28b0f1b35337e0468b3d11f6288cb22824d19be141481d93d320a5337eb228e9d267a023459e88fb032e288c41a9219107a232440e86330c72229c22a955b0d7a1afc459853d0ab6240c486882928ba1e5c4b185c5161e369a662c08d167a23ec642d5b3231130de02980ab00a631ac9d4896100aa0abc046933d106a18c44718c370d321994642969128ae449a642c08d106a238c80284ff090a010cb1c4c6b80aa591480796912289258602980ab12c1318602d95a898b355dc8c04c37898e014a44fc2e7113d2de618d9620852f014c0558961057a014c1518031049a0ed40348c5918c2023499e88390c62215457d826b04d24c84aa580c104720c746428cc50326131c51f8c37177604d41f383f507b603bc63e8c8d18d603241ba8791080e2de414b4cc5811a20d490d883d103a0af415186a727aa5124b3382d3072e428c9d483092122)) (q (ReplayFast.packedGroup 6 0x1b6e2df81b903121434b12808b001220d459e891b1cca23ec2f586db298141b6308852ea0a7296c1298a6ca08b065419080eea077421c81d918091973a3446595eca08708f4aa9503bad26468a811ca41167a23ec29794c10c2246ba80ac32104b122060cc8321110202424a2c9452cd1371e3e685fc90e321c40b74dc39b8e370c1b550058e123f9a7f4c703231d251e38387051fc9247e0188946910721ac48f85ea90af215c4414f578e0e3f72779c18921e13b4e3bc85b09d77420c0c890649d07064c0cb90829cf706248714e799bd255043664e77830605f40ce83ac9cc3064c84e4e538c1e47426ffc7291d7537cea27808c89630ccc01d84b082e705bc0b98007099e0ae26dbc045269536d621b83cc998b530c0f09362966b4fbc0c04ae987e20432527c2d3072e0aca414c26926422ba235ed185032e44d2258c46d08d618c42a995b685eb0f540c140d780b612c49af407580ea030403a80d705ea0abc04688351072238c46e846d0c621af426386990cca515c41491b48d7b023459e88fb1be2524435e808d167a23ec89093a9226e241e2e2913890534ea448491d48d7b18446da8714869b242485540d780ea035c05e8ff1069a402481f8b3d11f6288c82493d3209e40d4311c611086313fca1f434d9482402217ac0bd00e9053613e828106d501d61a6862300ea053435e805308aa02344538839149e520a0a6c0750c460d3427980d7011a20d441c88e311ba11b4318814d12123bc4357922f05ea2cd20a6c08d107223742368631106220d4471921b114e0d1c022967d28da053414480c3121242ac9a3906d1c124d7484a40758c460d3427980d700a6115404688a7106a20e441888dd08da18c476c84c31fe210c481a851303da030c804938b027a010c03a848f0512241a1a6c34d1e8220a41a6808d107223742368831106a486c4538623068e035c0298455011259f4a368a4f1b6e3314937882290530d3481f44318e9a012c84c95b500e208f4218434d811a2cf447d8623068e014c4148df129220d346f94dfda48a3d3a1a6c08d1072237423688a708aa293c1a64df38f963d4479b92450b8a3d3a527c74d011a20e44188a4f106920a6046883911ba11b459e88fb106220d447188a71db2413c4148df30a0213fc6e290489be71714295860b2092571c6e2d245206937061848c7d86aa31f2662c50b0a22143c8559091248a427a643c2a50ca6532c134932128322ba2311c6230182014c8e980d70c4633146e08c8700a6115489a819314821bd43458835167a486c47188fb292251e45118d9b23ca4f4c8e04dc1817a188e0298f4d01ae188c662804500a6321c9c59134990f014c85446238186035c662805308aa02344538835107220c446e846d0e9a188c7a290a1149f59f4022946d06f6293a311c1f300a63d3404688a710722374236874d106220d422a967d008a51b41bd8623149f5074ada46239b823714a5b44318282496a18fc6990b3e1a5a0f6c5130861035e06b8df30c45035e311831f03da035c35ed6050d7a023441a88e3149e2cd618184c30d321994a2b8f368d7b023441e881d149e0b0418193470d79293e27986cf245e1a84b338f4e81af188c0f684f3063e0d1c06f80892cfa023409a88351072229c90d88e3106223742a9946d08da0a243188d370186053464384c31c121a7c34c878501ae0b041629381021606bc04380d5021a005459a86af0a2e293c3654b35808a2cd49ae8acf238d035e27992f70d9e48bc29b86b10b1e19fc1ae80d6990f0c7c046883911ba11b43188623106251b41448d37114e154cb3e813509e6144c25785370d3e163c3c2848f003200345bc810d01ae0b041629380829b51b41bd80450a16284ca6793d924421dc408d8277082a208c1a7935d029931f61a982f2966b2b3c89241ed811207b406246bd9e9e4aec78a434d85ca0d320f6c623063e37f40f642f5ad0e0bd453a41ed9e8207cc1a380df2cfa023409a883d106a20e4453881d2436238c41888dd0aa651b423686310d7a46040f686cd058231f464388230996142c2879155236e094459a82b90736436263ec289026a07cc627968718fa208c288966490470dec0228acb013609d44114c7d959e3a0a0f6d67d114e023441a883910622374236874d28da0dec4718b3d008a07cc1a380df08aa31f464391b50a16284c944811b04a2051c0f68812990f1dbca2b8e5298fb59f409a88a7011a20d490d88391062237423686310d7a4604a3682891a6e154c2598c4f2d0e1a7c34c89b30f0a1e2433d87c71bfe1ccc3cf819b0456229c2a9967d026a16bc2c1836b088e084c21682d305f2321c6458c7d101a43aa715c7530f8d1af6a368289058a069422683090d7a0b4c0da8acb244208dc288850f0c2e46dcb4391da9bfb07cc311831f068e037c2828df113f6229c2a9834d1bf9380606a819b030137f60ab87cb1e6e313e25989bc8f9757bc7a547178f9605f21a6c8a7011a20e446e846d0e9a20c4b3e946d189e0dec1a6871710bd035e99b80d71b710c7e311831f1be7023445388390aa6237423686311be60abc01784c702b656a434f8019003604349c082c120bd37ce4538553011a20e446e846d0c620abc16286cd005e056cad48019021a0fd40844ccb847a5412624c2c50d9a1f0499b431f8c4637cc0618ed9011a) (q (ReplayFast.packedGroup 6 0x207430488ff293915c635586f481a308f4355849b0096142422b951b144618f431b88fb11f2208445b800b11c61aa4a6a853d2a8a1c742b880d0823b012c22b91811f9e55cc980811d22bd0a8605186671e1e037c23e8935116a3ebc01d86d7054a532c32994192cb20a841358247048a19fc34c86971fba1f1c2d5859f0b4a184438384370f3e4c64672866f2ae124d616088b5a0d63f62333c24d0936028c06f850908ae02ac8c08fcf090e55cc33346f58736410c44c881d11ba22d4a6a8d2d08d9199e37a808b0d1620d43a688e3299e55143338934a0d71aac24d850908ae1c14acf8b5b0c7218cc47d88ff11f2271c44b88212bb62554471966b2a9a5354a34962f2a89352638391429a8b012c4b793ff269534b631e86370b81241e24c8f2a8f6714c48f647af8aa652f216bc2d722bd0d1e16b914c814702a4051413793c60c22051c0a3026e3f3a15ac6030b0e181a09bc0a3068e42ea065c0cb0c62241c7a440cb81563bac15286d71e925a6c8c082bd00a6064c0558d451a9209a418e808f1072215441e881d12921c0c351819324ae4a8c3d987af08ce18cc07b80f5026e04fc00380cb2c860ad21a3c3470146448c8944347814642ec05183472139241e38192a2868f241c0c9813d20d6028c1a38a411072215469690750cb2466a83ac49723360a9401f84790aa603dc18e8269057a4604b4991d69a5b0d1c0518d2ca0d7028c84e93fd120d34b68cd8e751ce234b48e94907a252028e48380a31d7d3bf62de85748147241c0518efd1eea012c24c917f26953dae2e581df27f13bf67cb8907814602ac4838eed0a1243740c990752451241e24c8efd20e2241c47d88fd167a2084418808b29aa03a4a6b49078932241a75ec0db26b5028e0518ebd1d7f02ac7634ebd9d7a028c8ad4ebd81463e5a666c8fd12dd028e1a380a3199a41da696c2c111ed333624e93fd199a12749fe90a922c64222666c2a50582194c1348d37062a23dc84440a3a1ba028c24e96452269229e32c84bd0d3d184e332918e81470d1c16082a50ca6532c13493211a6e506418a89e30612028c47b906b223a1c1c4bb8185031a05f485c434781560d1c453861320f643f47898b471f49184e28480ab0932184c75f8f6d1f1a012c9a5883111fa428c7d546138156184c66691251dc933365a3907c8c27126430948a7868e119416b8ebd114e0d1c0558ec709323dac7be86110e0e171469688fb11f2426c144882111c61e243c2846d28a60d0431882530cca33342d28698a137012c24c88fb11f223f441088e3106211b4a2980730c62199414486969ed7012c24c934b105e20b4418889721353af64538347093208f40558ebd00963dac22b8f9f0b8a23ec47c88fd104220c4ada94d4a137238c47e9453171e25ba453c3472136229a892c509032648a43838f50a1373c3c24c85092ab641d63838f1b81563d42787c4991dfb20dca0d48a7868e229c05584990a121b5caac955a914f012c24c850908ae229caad808d13a61c1c41a88391062237423682512b6a41d21a3cf0f068e457c055909b0a123bf475f8ee50326022c59e88fb21463c6a84dc49d0096426c7b68f8d027a462c038509ba1361274309c5090c2523de9758a6a8c271b5caae955a868f3c3c8928347231a3e5c24e804b0a12115c046955b106a20e459e883f0e0e238c41888fb28a65514038852b0db2046c30988f6a31f12f434c518da136456e24e804b22b6462e24e917f906223f48b8c5311fb9458e84d849d00962d6c47e883122b74d2c7ba509b893a012c04693fd13a6591441a828911c6514c33284bd0d3219448544b8f8dbe4e221a3c347225129260649408868f0d1c7e7488385fa029a2acc1b9221e16fc4414347a13a3c3c8928e61009604f41a38559058a12f453586510aa6024441c883110aa01bc07b828904a61a7c2d18b8e8ab33984048883910aa115c0258835027a20c4037824f0196545441e895523a6142422b95dd28221a8c5248a3b28d21d1c3c782530c6a258c07b89030ab10d1e09e8e61009646040d9832121362a541a3883d1072125c4428855208a03dc003855304b218c423984f705a1449689290baa2b300449ad5077815641da892c0ab1d8e02ac78390778a121da40488b3d11f6428c7a84f55967a23ec8518f549f4313dc3288a6b0ac23122535c4f7097a29aa787c0ab224a3c3c8a6907721f241747d05125a24a012c16b849d22b23dbc7c8813d00e220c447e8fc10a6318443838530a2b3445424e850927fa556c383908ea24b14240558f291e023b9c7608a41167a23ec79990a38c221c1c297505d893a4ff25a3c49b27f91e5e7e087cf1f750d1e54a8b4726950b5e054919b214642ec7e791d322520d1c08ece730096126c28484570dae1aac11e88a7011a20f441a8839103a238c459881310622374ab69043299e551429e811d00e211b416d82d70f2e199c0a1863d20b9448e24d93fd213943ee0ef8e26a1d70354ad350e9847a1a8c4a48885103a1b1412c83bf208518961cd9042847f08fc31250cb81563caa6dac7b51b69428e86590a2a1bb02ac78350cb8162432c8af50d9800e0aea865c5092176126c91d88d911c6533c91d88df129218ec9ab8894a17702ac7a050b194761c0c7a450a38162466a84dcb8906762ed284ac37d051d41e622e80331499) (ReplayFast.packedGroup 6 0x28c8da455581961554286806112ce47422aac0610a3a032c25484910cca290441d887b107a25540c9813d0d46504437386e905a62aec0da820b04121fe48eb448788562aea065c0cb0e0a028c05584870aaa3b047738f2714822cf447d94c1278a3cb22aac503015611542aa8ee91d7214740308053092e5874248857f0cca586477745558a0602ac2aa8ec314822cf447d90a31e7d15562aa85d70156018438285030d4614b447f8955130e4f143328ec929723b322ebc0ab0e0a140c24b93c51d921834a6080ab278a3b24030851d09221994a7587cf1d99155638285030156290459e88fb2982428c9e28f52890f032c28180a30aaa121c8428fb514822cf447d90a32331121e055849f090e3f122aac705078a15547b7964500c214742818497092219949e2908b0c1a5304a7587cf211d155638285030d4615542eb852d11fe25542818061130e4f1433287970dcd175e030851d0a06125c2488665278a3eec30694c10f2e53aa2aac7050a064f1481143c5893e1c14281852d11fe255405584870d4601844c393c50cca090e7eb86e7047f1f3c7ee40cb8d46028c065823f21223f0c8c89155032618ec1218a3a847f02ac06586a3047e3bac7628f291e26064c31d90b0847f032c11f8fa51f6e18ec03086a3130e4f143328fd110ba1b0428686a312862474afd423f81960f141da919b1cc2022c41c88dd10aa20f44a4883f106a018428e80ab090e125c248909d0cca54549e284550d46457c31d93db0aae155473991d10a1a1aa411f8a3b1fd21b121e2c0cb2302466c730808b1072215484e915f027a18ec8228127800e2202065c0ab024e3b140558f2901563bac0c980ca824f3f3c05181272369090e38191bc824f466c1218e610a3a0af415280ab090e125cb0e909d027a175c0d583c517122e740938165278a4e422ebc0ab090e125c030851d092219ecb0e8e612aca1a8c2c191d70e0628ec73886311c9e24d21e2c51d092e587403081b5014e0be417f8bab177201b40ff957f1711090e8c086d70156090c762969b1e910cc6198865704d1090e8c080a30156090c1e286f5102a02ac24384b3120d0f1624b80a3116a241c54a883d106a252490c8e8d278a55d2121d1810146222c45a88cb092e46044838c59152a20f441a883b10f646044a48e8d103a1154030851d092e124433d86652c3a559415286a30dae42947458e891d0e04f49e2858323ba143435488b30b7624d41a987890fc61a7c31886c504861edc49889730efa0f1416982f905fe0adc1dd8c82878b2aec0da8209041610bc1e285d70612098c6694935970a0dac17480a6920f018428e84910cca4f147e8885d1faa3a34abe865c919740ec7db48b5a1223f0cb4991bc911702ac05186f5054a46043518815090e22d47b99259032a18c444582691faa0c74465488b80c20d2417c83051fa22aec0ee888b1fa920568c080ab1f6e421c62c8a95102a04f49c5883910760b4c001800110aa21ec55d936f01de06d41db8208916b1c0c05584871fa9222e36b958290bb1c0c7ea4815952a121c41e888b210d1bd67e184872321028e05480ab01a2028c78345098c123daa051c0d10146037c37a8f97093a012c284845713a60234aad883510722cf4471883111f6514caa280710a561b6408d837b1166051c2a085d510ba49542ba46f5a252034605480d101461bd485d8ebf101e18dc328850901563d54046480f811a20f44a4871dacd218c431b46f581a202ac37a8907015603447a046f581a242ec284871d01561bd238ec0d11d7d1bd663589fa8dcb18c4acd465f904212c208ec49900a5034605480a301a20b6c08e865f093a591495f87b28cbf034405182db0146047432f80d08cd3196431b465f8c6e18c43558fd90e0a36aa31bc03d0ace12f423c40d181a204747dc849d2c0e1c1c8d545438312433a1a3c03b057a0a9419985428543125c9bf411d81460344150811d068e0b6e27b92f0823b1b5c126803b05b618dc08e8571230118de160847d092e0a94329826b2c121a6216dcfb70cbe13dc5a742a181a2028c15082db1f9e1aac025850908ae023441e8835103a22cc2dc915f047a410c4098397018e05b4ad390e285b70b6c8cd4543821e0094a7842db854a1964aa542a181a2028c8c08637068e3f3c8e980df152a20f440e954d05b6125c4a4803d1d1a4594874863105410b6e54a8839106220d4471883d103a012c2848457023a5514242909900e208f49c490430ee219a4146813b10260b6c1cd8543102918de8c080d1014609347e7811d152a125c41e894905ae4e4c8cf42d79d1a475a150c56708f10476355804b0a122a5441e88351072207447188312a7e533c038876f0cd204ec4d382db07320ada068c0a901a2028c08e82a105ae3c3c24d8fa70c6e11b446e88fd0ccf17147ee4637858a126c31886cd0f5a3f7430887070a6223ec47f88f92136225c49588e30ef64e24a2986e5101d0b5e1508f0f09363e9cad88fd8854315c415e82a109360b5a150c49b0096506c41082a085af3f645ad82a52c0623ea08ec0d108ca028c16b80ab023a15c61528cde85430ccc236846b096218c42a981852626525a08ec49b1f9e121c8e940d18152028c150811d1e1e3ebc24d80df0a12115c7d38d7d1af215c47c280d11fae14840ef85cb1c4e0e5c4cb90430c06)))) (q (q (ReplayFast.packedGroup 6 0x37546a7819f034601146de8e31269604f424b849f1c7e52f454b85531c360c8407b49b9816635ea4d3c23d202926566bd8995010606dc28289a724364ecc9ec8d4f1cb200b445a49a7905a269c0598d4e934f011409e93b5276e522424b8553297a38fa4cace97016636f46a781b70a0a47ec90d88f9132a56cc7534995893e4f8471f494d893e536236dc8f929bd0a866fb805d0db60a844a68d7a930f016c83c84ab143125360c48d9f036e54b46a7818926b2022c41a89911d224f4c72c42a18db637dc02e82a11baa06d418b831b0306172c49acd9f03823a42445c1b5062e0c6c6b28d690382060c2e58d82854335ec150888b123f375412bc35b06be0c5c18d817b27de1c62067c35d06b60d441af8d8f019e095a445ca41167a23ec41d887b106a486c0c980df0a4a0d741ad8319062e0c6c0d581b3010e222c0c184e509ae172c49a82f3123e141404d804300560b14ab383ef061201ec0624935858a14941ad943328621c5430e820d185230ac3fb8ea69117290459e88fb106a486c1ad835f03de222c6cf8a41106a486c28293d90136010c9e48e589117247c282809f27b2222c16e8e66923f369428190a31b51247616e86ab12fd222e28292990135033e56792bb1a6a372c16080ce854324746de888b054238fa445c49f1a9e12644458b4b1b99222e24c80871116396248ec739123a353c71f93851b79247603a8d7a8e73149495946db80ba37dc16380b30e7224746a7891f0db64ed46cf46db8166353c35d813d1b3e141402286db119639aa48fc91f12ba24d46de819f1ba924d648f895d06b60d7c18b816703ce36f40d38d9f1c6206dc1cd8c12923f00d46de491d8e7202cc24f8d4e8e731ce424b93491c7d1ce671f82c70e7214142818da5120f1abc47647398166353c6cf80b30072020c22e8a4d008613ec39c91fb2766232e9ae81b5062e0c6c6ea880f1d211ce61ae835f0072020c22e8a4d00ce010c422883126964ec46de46db893e11540228843108a208441894d508da5224a36855701c20504a0f45e3893e01d2067c2a3123d01766fb85e3015201747488b5f019e1b6c396c49d1cb11b6e0558d4e819f02ac6a780cf08ba021401e8a4d008635ec01e83150636159c086810f026a061498640cf9cb21cb40558d2f1a66350c0c984ff13ce18446af405d8152178c05580cf00ba1b6c72c8d4f0e5b012c3968d67269620b441888e311fa232c4b787091b191cb69fe8dbc8db7090c69f849d1c6d090e24f927880bb02ac22f808506320c6c030802b0082090c97c8d551c8a36fc6c186db00ba0b0475542438156117c04283190636018401580410e6e1ce43968497278a090c72286db1d55033e05485e3019d1e5697c8d54819f35ec3ca80ab1a9e149418b8e911d2e43ec6ea8189011620d44718907278a033a483c6af25361994a298d591cb11e560558e3f1a9e1edc6bd46db9aaa1edc6c140cf9d3e034472c40cd8b7e06e430685010db658940c48009019e0334045883510762cf490c891b1c5e21ec47d87b92b0a17ac3ca820d1446530420387f70fa212744ca89130aed232e2928d751b0a0344a298d890cca1f9617685230d5e1bf22f1c5e30fca02a46bd47e58c1a14044fd45e38156353c30685010ba60214292873306b60d441af8497093a127c72c8e3f08be528403094ef149a1f9474f803d0072032c0b28dbd1af63a5c09e8a41032629ac41a883b0b0e21ec3558b991372178c10548b586320c6c22f92cc9117117c18c831b005e4b3242ec36d076e27144a6480f8b96060a37ac2cf12b90b5e16282a50ca6532c1fa826884870a941608653299609a434f9659062a1e2439d87bf067d032e05180cb05ae090c7e2880f0de920fe0c490da8f2f18c438ec08d242659a237ac0ab1e6e1edc8c946a986aa0d8422845c183121bd2121c06125f2032c16b82430b823f84a6f88fb138e1c722e0c06125f21c54354424380c24be416b824301563b1c06582d7048617043cb4815800a51822e0cfb91af623ec41080df08aa127ca6a846d0aa618cc31c85c11f0a1474259961d0b0601844c3867b2aca24d40ae851d096658742c18061130e19ecab289350f1218742db45c18a061c1435188ff12aa51a447c8e6528c236042e047978e0a53045ad849f1f75090e03092f90f2e4afc38285030156090a3cbd2bf0f2d1ede24f80528f2f1c14281852d2146530424f91ae85af028c16b91b48deb4864afb8009271d155606a83a72b4d0b5e7e7806125f2032c16b85551cf6022c41e8949094e159c01e84790c621a8c8eb87030d81155628e84a700c212442b3803d08f2189c22f808501aa4ee401542d781961a8c35d84fd05ae39ec04588350aaa474216bc08d1ce220f44a4861d00c2261c33d95650a3a12ccb0e8583126a1e242be867301aa117c042964b0e76173c27787a72b4e0b5c8c04555a1c64864afb845500124e3c86640cb8196028c2aa8fc52126140c5208b3d11f6428c8e245d7a57e5302121d0a329823d4a065c0610196259c12185550196018428e87050a06129c24886650bae3ddc30694c129d61f3c7be45d78bae1aa695f94de8baf1834853424380c2032c4b380cb0aaa175c030851d0e0a140c35184a9092219947f094df11fe255412145d780c2290459e88fb29be259c38a455581563d0484e8fcf0aaa) (q (ReplayFast.packedGroup 6 0x28be20e822103dd287e3fb8d1a9437137c27087aa93e71fcc3fb8c5293e327c45a98b310bca287a4f8ca1b1682177451749cf93e2273c2ee89f2982f305c64e8c190bca32ba60bcca5182e176c6104ca58bba177c6524d1d8f0e34746908cf29cff01449ae921b11f2125c5114e7b944650149ae4e77a6ba5014a604cf58326420a43bc1b910ed1e1e3e68cf481a307cc068429b853659ea3b3c7872c95195e32b87669ce7115cb144e67807657ca732c29b2b110cc606a93c086531d4419442a985520cc2731c51f2bfd398602b95a29c9f0b04a654e4586fa529a10cc123043138e60678e7e9c6f142c94446a58c721a92718c087273938a628694ea9677145459d49bd894e055c2b389bc955b00f40ab8567155938960228e2385ba521a4b0d21b11c6258270dc505008a501ca4e41118dfe1be416986650221383e31882892d0d21de887860d030e04f443b4e0d8e0a57c26edc4572bb93766255805b055619645338a37946e539c26992ca9b9b04d451f4dcb80720c2a6e4c2d30dfd370e382849f05ba50d26dfc52d27fe4d326d9c8d714fa003453a8daf8d6e4e6a6d5c0730cca0a248c74da991ae0034185416189fe12740b04da58df226fc5904d9389c21b2a6c7c49b266536364c2867714ea018c17e95f5113d254601e89509b1312ec8a54d85895e452a6c1c49908d50e261c494929b03135c269947b29a2524a6b4cd211a3a348e6908d2299eb33d468e8d211ad133d63f787f70fd233d2691c8031a45348640487f31a4135a63f787e719e134863ff8d209abf4b9423749518972159c5b345ed8bda254437345558b9e15526adc19324e629022d8c5850b61355e05780a29aab147c37e4d4587be06ca6a1d571288134f62e5808708be4bba69cd215057534d630b94d29a6706dc9ec432986e203ac1944d31980e300c3f88bf89a5b34b46988ce70fee3462698c7f5101a33da696c809100e1fbc6754d2980760ccc137462f8d6218ba2f9c03126f202022f7c5f30bde13ba095c54f02560372693c0372855269602289a49a4b001471c4cdfa85a514a669c41f08321eaa641c0cf19061c247534c83acea367a62cc86b02e12ee690a9388819f033c5dc8e3e984f0b4c609c505159530460558074977324bc00280bd1a9e2e3624f8b6d815e01d25a7c0b7000924be00280b71af5231e24f8e3329391cde2e5831706361cda45ac2c1054a194c1344823896619dc34e45578aae24ba185c4f706150d4625e931e819f033c74b84f70ca24bb2185c65125f9033e4e28d9f0066033c18588231aae01141ae835f06b60d4401e8dc3007e3894282800d047a023441a8b3d243e486c47188fb05ba026c75781b511ae398c22b849d2926204c29585dd019222d2411c03d000a1ccc1ad8317062a13dc41182dd0ca20b1422692f7283248bc1fc87df1b92084c0ce822b1bb6180c39e8eac9047141416288ed0d4225fa1ccc2c511d9033e067830b807235ea067c399138a00f401f830b019e364c6948daf1c1a14140cc808b106a2cf490d8acb05ba38a4411849d2511208e01f800d11ae383a067c9c5019e367a39bc1d30305033e1cc8505011a20d490d8839106220f440e803d001a00140f9830b019e349c95d8dc911ae36cc24e946d104659f2067ce31011a20f444283212a3208f41cc89c51d2e2204318828903320c842828045011a20d490d809b036a20e442a883d103a003400288c70e660d6c18d8737151e12a42a9869f01ea03240678e7709be516239bc73706ba19fc8c748c78e661abc4c392df14d50e664e2803d007e00cc01c800d08ba0c2c6978d571a6234e46928d331a7a13dc1908199011a20f441a8885103a232490d8b4f0d5e08f444082550c621b2c3d688c7079e527c69a839906ea48ac6aa88d71a8648849ec8275038e4dda5a7cd312576356a512c5890d3d28661448a0f8ca2463a4e2c0af000926e62b3810e911735940db888a932b0184a06498789ee194436547958596194c5b643198346095a150d2152b4101ee24e8d4480bb12749a5400580ba37dc15080051b3d00b62b394bc800b0d6c1af800502ce079c0168189036e14140478835167a486c90c899111f6026c9ec800102e216e43ca807b0a5601d430483191c6e4aac7224319930e396203dc02d000a062404787950a0a06dc41a921b0136010c00193d9167a23ec41d887b107223744c8944b110a0d6c1af816703ce0c64019831900f61cdc39383190062198c24b8315132a306c6088c0f04a6283a4cac31900f200c40178497060a26544dc8a0f1432537c4e28e4b275238da4e2c9c51b924ea46d94a199cc6530c7554a0f9c1e530c71149c58c764f6c07582589373149c1038c26932b082c2938b8c8633125c18c831b132a0c0c04081350416149c5128a27005526565088a0f14991e5600281b7005a062441a85052436026c02193d9132254b43ca8d429197126403a473981121ce2002cdd5000a00b412b8185132a20d490d8d4f008a232ca964005805a00147054995830a022a002d21b0a0a0014465809a916b0c5c18d8dd9101e3aaa002d21b14323a5c002850506b60d7c18b831b1baa4f4c0f781830b72489a016c9951af626e44e2921b010600b445a8a199cb2014446593d8938b26e490d89950a0a353c02288cb23f526e66bd8995105a21444dc891f030a) (ReplayFast.packedGroup 6 0x36fa5fad0eb0aaa4c72276c4ed2a0513ae27584e50055152e2a5869e945f02ac517407980f238c40ad83408a97482434a4299853238c2095c12b01ba152c2d649a1934218725efc39d07ca0fa436645438a8644525d4d1331fae062487643a188220e821e0c3c11159011e4ba804693af0e7c65247118ffa1fac605470198b630ec6498bdf195518b677b8ec703223c8a1cfc4d309ae180a10dc62d096619fa0f5c21b083a07aa1cec39f0e222ea41ce85ab060e1c04126830505fe2fd45e24701873a16ac4eb8ba90e220cecaa183050e010a0620d828111e1426610d90be8e031c042ca81570716107c5e38bc10c022e848748bc4981b1fc4606509597fe1fec3f38c06a1071ff46024be78ff62f9a7a3d03100ea3da25facbab177a2f7c5d94ba99752089407d81ac97532ea45fa80fb0e0223525fac39d070a2fd41c2833f0eb21c844f18711073a2ea4119844704360894a2087e10b2a2e845f591e89cff065c0c890b89c63091413547118e220d94117838a8e230e141838e310ec60cfc07c8de904ca0c143888185073a2ea403f84b31cfe0d8485880950152135403393949cff0e7418383851c6237a43b1833f0cb201fc11784b30b2a169c5d4830505fe03e40c2915b0d061a3413286310e22125c09a88f122c6494404a80a90086134c26b90bf166a17fc7a39181230645f48868e7f20413d1e57f8f47031645347834f47a1b642f48678ef721da426c5114e31873a38c42d586969c6334dc1828711030a0e745d4838521ba08bc03f8165098612cc07e8e31012a02a426984d509b22fc487d80670dfe422c316867e9c6303e40c28385062a110406288d503022e142728bf097eb131c0b249d78b4e0e72388c087010611040ab80870106122e7189083219206347d7439d891608bc388830509160e744eb4befa1c646040c88fce97bf09d484a837d0e8652a25e5c0a31e052ebe7ce80a31f252e9e3b98af18eee1a6a50acaf12301122e24587630eb22f7a49bd1fd0d3d122e1c2833f02ae0e1419f815b0915191e329869e891746341c5841b083e0d841b28701070a0cfc07c926b049a28545d4839f179642c4323869f114e2ebc13186530f92122c2c88f470efa30245d88c0d174e2fbc5fa837d023e179449b477d97562ecc5e282750ef93d1e5ff8bc30fd22f22698d17b0f6a469a5ffcc0518121fbc606448ba4d61a7c32987c90916031455d8beb2a4246aa5f5cd3117ce20043f48bfe97cf30244038bfc8917122c289851716e9122e29b84d509ae136437f848a8c8f2ea450a838b070a0cfc1b28361083e106c8c68bcb21621c0446a80f901fa49ac1cf81350b2e16a45d086010c8e0b0432992f715f650bc05380c48c8f107c1b283150f922f9c26f84e10c8d2f9e20d841f06ca0c545f3963f0dfd2f9e20f836106ca2f9c26c84750a6e2fac8f28fd7234a462c0294beb86c21234339868121312f9e18a8be708ea14dc5f58f472132098c3408bbb091a462e7a591bf0936469284cc6990cfe52847a5904923a23f5c8d2849f2cf92fae277846322452f9e26b8647a246091c323830504d52f2e1c2833f01f203f450a926b073e0c546939345057e134c26a84d709b21f2437f848b0b2e448c123928a891749ac18a869f0d3a2dd484c86470916448a5d7cbe5175e2f2c5f38beb04ea1fbc8c5518d870a0a94935518b97ce2ebc0239295212945fe5f8869ca2c70314220805f0302139484c515b817602c48588b350881453695a9114a24b1b44ab39426a17f107485f51238aa21eac39d50fb8eea107c47850e98ffa47a286ec41b0eee0a0c47850bf966a079a858c41d088e23542204e319c623dd40c78f849c63066475d4b35966a05ea5f8c27f17e12fde1c2831508be4d8c8454bf1850a422a5d4c41917520e2a3bed0950e7e4a543be4ba98436089485884191752490c9264ba989be13947184ba388320eb25d0cba117462fc42f28bfe9747177c2ee8bf697432e8c5d085db175142ee02f908aa1630e1420c833f0e420eb284cd3951bd1422e07e92b68f5f125c3d75087907220c441a921b296941ee0418c20a0f31adc2774e3189ae38c2502c4f3140941de90d88b3013616e4a2d4ded838237b283ad21d26b941ae99d935c8db31b64a675045937e50c2088c0510a16044281dc1532c01408e16e86ea9fd3141446c88dd2436238c47e8fe1a7b2524c2ee852a8eff18ac01547418e821dfa7bec7a10fb93dde31d8d5e9edf021429192369ed70fbc3e44f55a28e0e6c85f424b8c56092a7a3c7350e5e1742796c39b217130ce390872f0cc5308e6178c230dc230ca773c45f1dcd3c9e21691fc9dcf144c2774eb988fe3cf24ccc1a7133138c692683ad01aa173c7184c4f8afe14640ab86172b9612cc97c8c4f2a0e16d42b486730f121cec9b185c91e8d24cea8b868b24522cf44998eb89d934f64a0284309d7323ec2184eaf8d5e147c9964eab83123aaa756d4610db53aae4c8883529453a9e0dc818924e6528a745d335242e5232744c5cb255531fe30b85cb18fd308601c8c1909f2147c6104945928a537a743c04b02c136bea698d2189d24cca652c5150a6d1c7631d871c926724cc41a4c9d89ae3082629c78928cd308622e93dd2735306626c8dae96a70bc49014b418b9e1734952499989f60b3c4cc4b318e5e1cc42c283670cfd))) (q (ReplayFast.packedGroup 6 0x31b41be879103ea326c3f3804683eb16741ce83d307ca31b41878077192e1dac1da838521f616440f582731922305420883a1023e22f2023c59d073a0f4c1f28c6d00ee325c39f83c1008e26220b3c59d00ee0e741f283d302ce07d461c8c9718da391439f87fb2a520f020fac385073a0ed41e983e50466059c010874903ea43ec2c8827303d609f43fd82811c8a0df44bc8973111e2194496828f078209346378ecf01be5292140cc3509da303a13ec1f521f609cc3a4807700420e741f283d3076a0e1461f8c7719420c3c3c887710a76307c1d088bf1186223446688f3131a187c3de86bb04fa3b3c0b2824d00d20a4213ec76301be0ccc2af84650cc507ae20f82330bea28bc3f081eb0aaa05920fac74900ee0e741f283d3076a07d463b8cc10fd2104c4c986e10dba31720fac7fb050226244c1897503ea243c7228c43186a1e3419183a1181d059e2ce8077073a0f941e983e9188232fc64c8c7906fa1d0c13e8cc30fde059ca4c427d873a0fa4119859d07ca326403b8cbf0e860df453d8a79070a1dd487d859104e6328c94b878100d225c40b285a7104a03f407c8bf1191a09f465b84a318bd1806010815b2a45059e0fa890f02cd15ce5e28e45178d059e1ce83e9076a104c3c983a128761f4c3e881670ba607ac6118c2f21ba1b746164323a8761f4c0b385d303d50a063a48c7284932f145de8bc7176e2eac3a188ad064501de2d48076814b1c2473b4079933228a4331407785020c541ce83e907ca00843b1877300ee03fc07c83330b2e2e940ab83e70b560f4c03c841d213215cc47880852942017c052908b04922fd40f595cb0e7617242fe87d70152150c0518fdb1de644da2a1d121107e3f1221fc5431f7101e618a8385073a0f9c1f280210b5601dc07e833301fe055c0ad859705020f4c46a80f9087e180426984d70bfe136403c86810dfa1bdc60b407989a62ea47a59167133228a48f291a500f2536424d91be8c030f9c1f487630ee60f9418a8095224a11d43408663186618a43808ba90c02107c6aa87de8e03174c9028c16887f0a0418a839d07d20f9401087630ee601dc07f80f90666165c5d2815701fa16ac1c2841b04fa020c04384db13562c0c5d4912508ea27c461987e085030c541ce83e907ca00843b1877300ee03fc07c83330b2e2e940ad815707ce03f42d583d3070a10fc4fe870121ba0a0413e849309b626ac4f589cf08ea462a380c3e707d20f945788bbb0a6e145c28a87009777134c26b84d90bfe1a0437e87018dee2e843804af187ce0ccc1f28af11332025434084d309ae13642ff86fd0dee2e848f291d10e0a479a578caf1018909f620d828104f92e9622e846309aa44943314af18ec61dcc1f283e908860bfc183868111e2017c053828709a6551c124946493fb0c7409a842f073a008431880770666055c0da857313fa457c894820910f308f443c887f04b127f61ce83d307ce01dc1f2802107d203fc2d583150ec610fc5dd8527178115ce1ce83d307ce01dc07c80b1213110fe2cb80df0ee62f945f68bf9180a2f5c5f98749061e1e443b8853b294a240c92a8963087e187c5d28bf503d61a042e98c0108fe15ca03bc021073a0e147679523045e059403b877308860bfc478868124a121463dd8fb88b4323ac7c28f75030e3e5a14cd2531f9e127c7dc41258f4648c2010c0210b46008407f8125073a0f941c2844d0886059414282a30b422bc4478428580620a620b0d21b10a101e6246848f0eee110c9b14021873a01e407e828517be0f941f383d3026a08bc64f80211fb244d404a80a909ae13d482590eb23a6324c877402180f2056c64f822f18f60a1401080a91f2e3b1c0588fdd1f9e1844384849f13f900861178c7b073a01e407c828507ca0f9c1e9909911aa00847cb8f631f0a06dc60d402198f60e7403c80fd02c20f941f3809509aa13d46448c7b0042329c73a8c94994f327c63d8021093e354c64a4c9f98f600840b0807901fa11e41ce828507ca0f9c7dc8e43012a135464a4c7b82c201e407e8479073a0ccc1428bdf07ca0f9c1e9807d0106025426a84d721d631ec7218c9580f205841ce8443060e23c45f8869898f7025427a822f026a02a463d913523a643bc8258c93836e21040ad8f4c98f708bc09a863b21fe457c86090170a0a06dc0ad8f15093e39aa03ecfd91f7218ec7d34079870a08bc0b28079045e01f40b0869e915b54a44564c738782483c3c68c7a8fab1d243c8837d0fce54aa3ddd089032644522a5cdd122690a160b08285073a0e1418a84430a9519d624d805289db1e441d09475078113ae85487d521dd0a160b080790b2e16a43ac8773073a0f941f383d307d20e1418a822f02ca03f407c847908860c1c47886990cf219d413f828517ea13b427591230dee26ac5f88a6313b229b453284670a8501e63ac8773073a0f941c2831508860a7403c88f08e032f045e38bc90fd647a20b0c5ab073a11342d38bdf07ca0e1403f830705fe0594199816121fe45b426187010c22457a0b0c3b507d20f4c1f285a70b2a037c3dd81610c7631cc25e91aa98e718ec25e84b309861a5c7959193233619944c5c70919bd058609a91351e9a47b425984c32382474c025861102c11eee6598c9518e632c46538c9f0f221d0ca5287fd0f76242c4c54c5d98ba437465a4c5b8a0a) (q (ReplayFast.packedGroup 6 0xdfca428e97116a38240f780bb073a01d424d8e5f1b3241ac6f5439d862a35941ce8d751ada222c6b8850b184a522c12988a486ff3a5c18a88b51c1202ec1d0837f1d210e866b68de31b2208f4984808d243e4c9c701437f9b3e01148358d7a869b0a046a7431b863602ec1a680531af50d36140837f06990e76697849b1ae90dfe6bd831b0a26125c399835b06fe49142bf8b3b0c2a135c3ef85fc86ff3a4418d837f050237dc6a7808d016220d46cf921b24650dfe061831a869b396424d8d4e863739c45a7831a864701149f4431b800a01546bd42e5847a18ec353923b1ac648d446f83bf2a61097612e8281818209f605e827c84bb353c14080c31bee097414080b106460a4418d82e4864706140c4891e86370a0425d84f10c1214dc271845d01620d741af851300ce293401e831b062e0d6c12e829103de137c0c18e911b3e36f47458dd485cb0b9409e89511b790b9649a8818852312ec2788b3a85030a044e28e70850f0c5c18d85cb29750a0613e82811ce21cdc12e83170636320c148808b106a486c6a7849d1b3e39641438505159606d4169818309d229d45678e9e85230c5c18d818502f606d46a782879b3e3a44046921d13490a0613e825d1ce20a040c28315063637540c68dbd007a26e2140c25d1906022c41e883512aa0a0412e8c830e5a353a140d2192436125c1408d9f1d2226446ea4281819e185ca619245137a010c74f8dbd1b3e375428886a30e0a2a740da8b6284fb0014738425d925e09746bd4265a76a1ebc9db425d817639c2124c0c9047a4b1c07188171086226404d816b289107d63c38d6919f107ae4c0808c82f3127ca7b416d8a02182c297837f0bd1057e2fc842b025e1f8439885848227235c00684a925a2136435b847508ee151c95240ff882a045c4d740f9808a141404682e5210e274a071c897047a4b1403fc00b00f305b4a244077893e316a023c045256900860238ea9008e01e4183839d088601fc1c2822f02ca0ccc07f8077004218c41f283e707a60fa41da824901c6021c0af404780f20bfc183839d088601fc1c2822f02ca0ccc07c804700ee008431883e707a60fa4089817902be0a44071c31d03d6038c87f41eb863a062407190c082f31ddc3ba86fb17d637ec0c48dd7166a02c407ed56504f901e61ce807f070a08bc0b2833300421d8c1f283e701fa1cac03c8d7e82bf23c403f8385045e059407c80210ec60e741f383d3062a43ac5fa8b3509ca18ac85d40fd873a008403f8385045e059407e80f906660c1c07f804700ee1d8c1f283e707d20c540bc815f1ea23f748b691d7145225748d5894d23d905e64a880bb1f723e9c0bc8fd92cae125ca6c417989e6551ca1785952249057e1ce802100fe0e14117816501fa03e4199804700ee1d8c1f283e707a60fa40af81790ffa201c65d4179873a011c117807f070a059407e80f9066600840fa83e907a60f9c1f2876300ee057c18381130c6210bc09a831d02f207ac0da909901523e5c7d38879041d07d61f283e707d2134caa380951fb209947cb41eb873a110c47882ff060e01fc1c2822f02ca0ccc023807700421d8c1f283e707d207ac2ca825d2b960a043ef872f0f4207d48bf4281862a1f5c56c8aa517e21bf212ec39d088623c403f8385045e05941f283e70dee481435b92390e622fdc2c241eb866603e407f8763062a2e945f881eb09d21e8c37e87de83d715442ff86f715b21bf20bcc1791a361fbc68941798fce1fec68a415f85fe0c1c221822f02be28a44ae8095015201e4619965709a6135c26c90990c4e125c2ca86fd0bfe1f7c0bc8d171a221fa468c417982f243fc89a94d9222905e63088e5282bf3e5c7e78611195501fe0af80b300fe0e1417f83a1073a0a1c1998601008e01dc01083e507ce0f4c1f48443015603040bc81eb02f203041ce804700ee0f941f4825d1fba09967e786110e1232a212ecf951f3e1c246548cb90ffa32ea0f5c25d0ec60c542d081eb1afe3f6459a80db2ace0a0499c87aa82f30304055839d08860f4c143838505fe01fc1d0833300421804023807707ce05e40f5c25d0eea16842508b3501b6009c209828103de17dc2fd87a10bf213bc2d684710ca613f20bcc0c101560e7422183d3050e0e1417f807f07420ccc010826504ba1804023876307ce0fa418a81eb03ce42640f7817901b64f4c4b6828106461eac2c584d926722b6423a8851082e064c1a68ff0882f44d4894811d224107ae12e81eb0b42104e06d817f0b9e25b4140c763062a4f9414043a1873a0a1c300804700ee0e821e0c46108ba15aa1d0c2ff049a0f9c1f483a105230a445fd8be717f10a461488c091002300a1d0c3e507ce0fa43be8bc68647286c2fe4291900e420a143c021070a056c7674281862a23c4930828684fb09f46fd4047860e011a13ecea301a239720fac45d09aa1b4433141eb82f616820b3c7e91815011e03b839d07ca0f9c1e983e9070a011c5e28bc7176e2eac3b5837d05fe2ecc5e1857312e2243c1878417081e09d45e489af0b2207ac5df811f1739011e1ce83e507d2059c65d816700ee0e741f28cb902ce0e741f283d318ea011c0b3839d07ca30f43c88749073a0ed40fa83a1117e25d41be878083eb0e741f283b503ea1f5465e41f5873a0f941c281eb1839011e2ce8077073a0f941e98c39192e) (ReplayFast.packedGroup 6 0x2cc15f80a9112a117c292952109ca00a400a84dd238a413c0288e7b23d20a9439b8ba481f71174059801501f60b0c26a8095034646ac0d383b50a4a117ca908a63040a297410082fd05fe28cc530840706ea10f4469821712ea070c53b859f0b5604c453289a314b61d440fc420194ae103c52b8a63076a080409883e714ee298418483790d2229b2100ca63076a296c10083070d26298453b836d2a6908065398a5714c6139c26e8a3306120fbc53d82010d0629bc37e86df23dd08161da83d507b60f8c5308a5b14f60db41028a57081254d453b86930611081622e82fd084228cc53983b31866080653690530d7e45d207dc0b30152225426a845d002a117c1be8201012a03ec8cc8f33206212740258e7b14c646bc27284dd132e0eac9ef40fb88be1494059952109aa0054100809506fa02a444a8a6309ca13744cb83ab142203ec80e81c127be45ca07dca632312139c26e845f040a1bfc37c82fd05fe1a0c5198a6120a607ec07d89a2840b0b948e69059277a47da100c37d2312139c22e84dd08be0be404989970dfe08044ff89dd14161b848e791b322ee47dc24c82e48403225417c830506fa265c1c29189016602a422e845f171a080410281f70ed64664799903109fe39aa3b5c76b05ca473476490588ed74574764901c870b137427386ff2312117457a8a8516022e3437091b322ee0b948fb437da31202a444a8b6309ca1174013837d0ed6024c0c08979070a27a40c58b8d21ee435c17290c4870b0ee41dd83b7140e2784aa0897b070a27440fd899c92f3009c272818108ba117c56089e5031608140fb90e121ae3b247fe476b94ba1f2453083bb14f50df68c48b63060a0bfc183897906fa1f243b5437d89aa005404a87c914ba29ec52b8a731466296c5088275270203ec53b837d134525e626a8015012a15cc3e48a5b0ed729741df8a7a86fb1dac1be8e4512f225f244acb63228622540549010912b2d8c44a82dd228a117488e8b9d08be449c2738029002a137499988d924762ea4883489596c6117c893845d223a2e74014801524422254421910710422ea615282bf174b4cbc1354b9d96c6117422f9127093244725c6c45f164212648e24b3589ce137459a40ff81fe22241474b6396c602dc7ee4b639642030c22f8b63012e02f4a90807496e3001c12a49338932142c499808a96c72c8404480c308ba117c05e80af2a423d1a43ac4e709aa0b1443a4b4f88be471259ad46f1d6d2c8622e91aa9607148404285c920f12bc63068ae9a9be2a769a988f8951b0b74a3e4a79a77a3f6a52fc199012128be013817d07be060a514c19d03a6510250dc6af0a2e1bfa46dc8db15ce13ba4fec1cd2b1527c6856860b214d272e2759088938b272c4e28197032a3dd24f5c9eb13e232bc3f78caa93e31fd44038cc093d732e465e87f119511dfe231877e93ab04344469380939f41d452049b98f322dc24c4c0eb13111d063cc83ef25bd0de61bc8741254e26e24e5d5631f2d27164e28cf51f5d2716ab18f8e81b3021c02b80d8920b02c46ab455d8bea18720a4c53b029224142ae43c986e2039c3a583c9139526f61f3929288470c1464743af82ee108c1d749b9881210f24d5d363092915e63b8834f122e15e24d4d06509d63e124c9d387014d26362b58e61053a56a24c4c3712a91260e07680e9135126064ea89e104a627e229cc53909d63e440c38f8092f3045ca7249718df20a0c37f494d881209d41ba9376926b1abc37c492f8b6e16bc3c295d2925b0efc5da491f8ef2579a41fc33314be20fa487c5051be523ce6888d130ffe3392212c425076513ae0c68193217a13ac05e8ef6919b435424d90de91871de43bb848c9183144c257942e89d7064c0c690bd09d6030c87144eb831a064c85e808901be122c27588c1171a433a460c2c51bae375447b44eb831a022406f8193217a13ac3db90cf1182127486d808d106a486c46190f1015e59c47fd48c39bae375491f8db3184e3fea460c18d0112037c27588c10e1243ca460c18d032642f405796751ff522b627986ce91330d5c1a981ee8e2703b4389488d95d20422445d3e31d5d21e60d3950890eb1f0436848658d4e1b0241fc2cb1a511f562d480808f831efc3e08aa48fa71d7c19f47bd806a067c3de433b83460b0c51440fb81f60cea208c4111336072c43a88c08ddb1f3c95086ed099e19942f3856d250d1f4627884728f7b0b1c4ae47af8b9605f23c9c51f11b2348439b478d80b612dc040478185ba2ee4a4343eb87d611423bec8bb2919181632c84bd0c091d0ea4681c50b7e032439fcc5910851cde24c88d911ba534c47e860908611cb606d96608e0313cc91746f78c1207b233ec6ff0f464b9a315c0650cfa1242314d14b0cee2d5a313d3990219187e02288f92436388a300c41f164117ee228866f083205fa2fbc3870eb24a349c045e98a7603ac2ae45ad8b9217f22cac3f5248115ce1f38e348abf08ac04981b289db1d64a5643ab82ee0eaa098c759070e0d02090c13129010086090802089c703ec1f387592745052608d81488947046c29d80eb0aee2a340a443af87c60eba250cf7d13661b4220bc5050a063d9a209c25d07430c6c71f439d893601d21a6c49b299d0c6e1a6831b019e39c21a6c0c306990dfe16392f6869b02c4261834d06360a041ad835f062a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e1a1b6cb7b0fda2dda0fcc36d018203ec05681f906fa0f6e1828af483f3030c0fc437d88ba10dc8bd436d818203ec05684e506da07cc1be820107b61a4440687f71012280c5a68b83241655c2348c6c909ce135447780ad0d2249a43af86df24160c1457c880715cd1b7e272845d004e060cab889e513d23d5418089808d2302b4231845f0d060bdc1808a1b0d2e1aa433f468396021fbc57c43db8d92139c26a88ef015a4e043a9926907b6117417c83050606286c5758b01150a2a6c51e86e104a6454a1edc45d0fee10dc55e8b65228e094c1818a5486fb030405684e709aa117426e86cb06fa50bc17c830506060eac34085a90dfa0f6c21b88031e3a2c54528845380da27221edc45d15b628f45778a85135a1b7c0368f3087570eac57e87fb15f10eae404880316fd0df627384d50d9602b43468535060a0df4406838590122d321bec4e709ca135426e88db10022bf21b6c4e508ba009c22f80c32212444410b836d035e060c0da80b1067a40221b6c4e508ba009c0c08f2d13c9085e272845d004e06140c08e7e840311748bd84e508ba009c0c28191269e433a0fcc45d222903ee05684e709aa117423086cf0da220ac3cf879914e629fc07d87f50fde29a453b868d0d1e16a4531861b1466268c0368f0081f711748bd81f3015a065c21b80e5815a139453f89d914c21fbcab8866f071a29da056cb2101f647b427380ad09aa1b3c31886d1042e2d3c5b1831b03f2149424c868b08da01d446c80a311c62cd410087c101c907e60568b4f06da07e424d8a6283f30db426a8217169e07e45b18f0d1e9202c476f805120d62cec7a9436d842e139c05684d50d9e18c424b933c81f711748d580fb169e07e41b6805281f702b407d845d005200547e0837d0c6218ec9588faa86fb117407d8fc1169e07e4766849b015a139c26e846d11b20e145318a6d0d4e49641be8f690d064a3a1c2c8dd11fa117407d8fc1169e07e4766849b1fce0e145ad8fd4870b236422e80fb1f822d3c0fc8ecd0936130c0588b0d06fa3da21b6c49b1ea107e622f91c5018207e2102c84303ff21ac44b965a83f303ec7ee845d2356475c0afc499182103960cb9188815b085c5a780e51642023441c88dd02be154c6c1846b09363d4405691d682bf057c5a780e503f22c848568b471e35057e590808d107220c45a78015004e057c4468135295e3d4400a802702be056c44640e588be47145908075092e126c07281ff01823b7a0ffc1f9011a20d490d815f09aa0144835935927b206d40ff8b3b21e90396590815f058a01d424b88cb057a023441c88dd107a221441a8453003a117c8f091652a42411c11e863b27b60abc93180511026096407290a483ff1394517415f82be03040af80b1070a0db40ff820523122d8c22e83ab092e0f6c88e903123662a5441a843da436238c38743db892e01d41b643ab82be02c41b6820516c6135426e8537075610f403a43ab89ba135429b8b6308ba0f6a1c2c38506da08140af918901f62d8c26a845d09ba030405883ab092e14dc1ed843d893618547868edf1ea6103e028906a87b744747999031011a012c41a921b0c2a4d748d743ab9e8e01d4a2b911d11ca2cf454a438589ce137433282f90df90db60af80c101f6057c766836d01623da21b6c30506da081422e80fb1f82126c5b18f9f03fe057c27384dd06fa20b49a681fb05f24f6442288e728ae199437e8fe709861b7c544437d81f6139c26e921b11c64ccc3878fe686db117407d8fc1040a126c1b68ada83ff08140af918901f62d8c058830506060be40608af514962a4c1be83851f3e3da4766850b09362c3429a8b4903fe081c735438584ea0dd41028b63011a20d490d88e3070a3814703900924963c349ec811f14250e16046883524360e746b08d5d1dbe142ca7f894c86fb03ec5b1845d223a3f048188f33152a20d490d93d9246607fc8d7861516910db6261815e840b057c8c480fb16c6117c7e69127032e024441a921b0162081213dc27b0cfd081622f845d233203ec7e6903d00ea030424b845f16c6449c26a8f3f167648cc8e4415f969e475c0af8b6301f608148c484e508ba0074013836d1f8240c40cb8739011e3ccc41a921b1a664f6486b81b502fa0abc1bcd5a903650db607d88cb1fb90b963af826c842f03ec7ee420581f62d8c22e845f1f3e449c88e8b9d1be240220afcb6302be44e2100cb6308be449c27384dd0156028c7869145040a514a0afd1d702be46240cb808f106a238c273845d09ba117c055820123323ccc068945323660816332928e84032d3c7878f5082bf2d8c07d91d709ce117400e84dd08be3f047cf8fcd093202ac0688ecd1fce012c1768305014e4a3c37f866502be514c47288e911ce208441988fd29aa11b49a594d70862288c3a6813b040e244457140fb81f602ec8eb41f996c644e20e1d3a115bd03ee22e91ab0152413c07d80b3058e02a40e1845f0a4a548428282011e7e07e446c88e111ba486c41988fd23f64d340fe949c840303ec05982c70152070c0fc845f0a4a54840288e7b09ca137446c88e111ba1cdc90d883311fa3d4c9ec843103fa535a0fcc0fb01660b1c22f85252a42139c26a81f88387117c292952116c6139c26a9009038607e6a99846c83872d8c22f912709ca13747f48737227d03ee22e91ab01f6) (ReplayFast.packedGroup 6 0xf5e1eb830514e50f5e072869107ae1f22172c029002a1d6c17243d78e1e106c34880e5015a139422e8015004e02ec1f683d707de0fa40c0837d13b21e6429c8c69021d1c3e20d869101ca135426e84c30f92538c29b80bb07d216a4446441b8d2202b4072845d1256106c38784e5004e236c1f683d707de23840c0876b124e1ffc4ec492788ba10fc4fa48db81ca1f24348473794d2201c53b470f87d248f2348c0e5015a117434883810e1e24ac20d845107ca236c34880ad01ca1174387892b09aa0e0420d845107ce00541f2809509ba139ca378315015a1174014801d004e0bfc18386fd14024f3c34088f1018a09ac0538131024604242cd876b14d11c3e3488381062a139c27284d50052007426e80270e1e1dcc3ac8aa5098625d41d8853701620bfc183844307a60f9c2d4858f03021eac0f489790266290a387c0ad060a236a348c305015a1a4446d441b89ce137420d89268d230394231845d005200543c28691060a0c1c13386630e1d1a4634884e709ba0c1417f86fd0d021cdc53d46918d2224a43b980e5015a135422e897912fa1e145528e490e06392a4bec4e709ca0ec41ea87aa92f357644bac4c3167524a61c6877301ca02b427384e508ba34943b589290c3a1e1455283b107aa1eac3eb892b92561c2438191a09257467c38391b0925302b45a887e916aa107c1f58a688e6f1afc53646918e6e1a4405683e10ffa24a239bc8e1015a24ac00a802712ea043c2d187370ffe0f824bac8e1015a11744948539140e20042d489f492572384056845d002a009c08389290d2214e450389e1133a20044fa859b0e3327bc07590888d230e343b984e709ca135426e87190bf62b14348492991c202b422e88510e6d238626a8015060a025246dca7b112b29dc3fd8a72911b117400a802707de27640838850902317d44db47ff88ba1b7c3fec015004e041c2ce810e8e1f3a9422e91510dc3414c51946df93963ee2348c78515490f265bb8ab1138627fc513811707911a0e3ae856a88a72bf405683ab15ea1a044008aef079b2b9c23f858f15c50de656d868d07550d661d5868d16190d262298b14844308845c387f916a1088640287ed16a9085e11a83e083f31dd43cc8aa483371a3c13340e5815a1174072819b1c7e21d20cdc2c50ee61dd41be40fb83f22dec5b987f315e9039605684e709ca117426e80fb01ca0d641b287730eea38eca378e4d0e0e2dec5b987cf0fe21fcc7238b4915ea2a1c110845081cb117407d841309ce135405680e503363edc16380b30d9e1b4479480b70ed60f34534868d0d1e16a45318a3300da268a0cdc45d01ca02b40cd82c71f71066e2098a7309ce135436884610d9e20ac3cc84dd0e0e066c37f89350d020bfc0fc419b89ce135436886cf08ba117c7df919701663cc41e6849d0d1a298a072c0e508ba45ea072c4e709aa23bc072819a840312740468b3d1c6d066e22e914e81cb512c10082af08ba02b407d819b09aa104c27383490ed61eb404488ef003a232449586df0ef64e043a98aa50f3e1e6410b86830d22204407286c906f2260236fc201055e02b42098349079a1b24ad6420188ba02b407d819b09aa104c27383490ed623bc22f87fd079a080421b86e11e010f3627384d508c21b3c1be879910550806046883b10f620f446487ad01121b2410083d1079a1c3c18e8397036a1b7a3fec45d015a03ec0cd84d50826139c1a4876b0f5a0224477877b27021d4c552879f0f32085c048883d10762324495887b0d061a4440880e50d921b7c0da870f88ba08343878f008ed7466c30891148e1f117422f957b0dc3444488984ff093a27ea1a4c19b01f6139c26a88ef0da21b2c32783488763139c272838d19a611421d5c3ab16ee2dcc3ff8af486930224056845d003a0ec4370870f07c2187406283491cfe06bc39b470f815a0054013868d0e1e166c2d489d48e1f0f6c22e870f1e551b8600e82af2b510f861f08b4d16a21fec5a443b1811211743dd81b3068627841909088833703ec27384d511de02b40cd86cb076202f43704737940e27fc3fd8a028dc31b8422e8f2a8dc31b84387c45d08be466c24e91928dc31b84346938115862c541df8a9e8dc30f8422e845f2336464c27f89fa87c30f845bb880716fd0f8640087fd16e50f6e5838b1510022c321d8c1f301f6139422e845f076206440cc919b1c82464c8448e3d219e13fc05e92c126363cac0da902b093a522c843808c8763265c1cb84e708ba1374048823d107a207482182b31b9246a20cdc45d09ba13542738201012220f4464881d0f5a23bc272802707b60e5c3cf899712520ec41e7904308424d3c0cd832127d642321edc45d0402024441e88c907b60f8437089e487c31eb422e83e10d061a441e686e18736433a348c0ad076e297456687f710122b5ca9b8ad08d071eb40568a5b07a22ac43fb8809157a54dc55a43e18f5a02b418e85952a864e041e8879903f22dec3f98b7287b71394013934f0426060a07dc0bb07b6104c07d43db81760304273845d09ba35cc6a0946f1c9a4c240588d9686fb29fc53987ef14ed03ee22e80fb1f7107e634187f710122e0a07dc0c1015a118c22f80fb03f2265c1be86c907c21e7c4948a1b154a0d843a9867f16490df61b683db06da0df43f4830516010df61b6830515f90db61b687f71006)) (q (ReplayFast.packedGroup 6 0x39411080ed2112166c49340ed815a0394076810307e20dcc3f68ab9083617a44e4441b84be02b41e380e505ee16a411040ed8206097c1f8837305ee117454d908901ce03b44d685a315bd08861108b0115fa1fac57343fd86f22c043fa8af481cb097c3a983f106e6040c0c282f701ca139c26a845d09ba1f243e18ac50f3e0fe416186de87e30dcc12f8103030a005401383fc86e7097c081818505ee039405684e509aa117400a802707e2236c0c087c907e6025436f8373080629843fc8a688807005401385a90a710fc605683c706da097c3b983150eb22a941e38103030a0bdc07280ad09ce135422e84dd16022bf43f58ae70836469c56287b522f50f1e12f8103030a0bdc05684e508c611840138403078e2bf41f8875924e2060420d874595ce200457a43f184be040c0c28015004e0fc41fec84f021d0fc617b8403078e2a6c57e825f0206061407280ad08c611742308d3107fa49c43ab83f115bd100e12f80e511190f1e12f8103030a005401387450806168c08783c70206061400a8745004e097c20185a3021e117455c83f11655100e4088103030a1d1400a8027020e0f1e08183c70e8a061417b845d22f624ac20182c310a1204608181850e8a0054013810713922ae42f4c0e70bd11d1612f8103030a02b4272846308c2009c3ac92710302106c389c97d100620145a4468382625424276441b84be040c0c284d5002a009c2d4859b021204c4276950908350f363fe856a84c70f34594425f815a098c12f43d789ca009c0c0881102f9098e1eb826301ca0bdc05687c907e60dcc3f98a6086e70c543af81f907e629fa131c3730206061400a8027021e1d7417b80e5015a1f0c3fe8799079a098c573437382060bdc072845d08c224a454d83730e8a1f241da943d12e62914389868315bd24a6056845d08c21fcc3418103030a039426a845d002a1f242f48927125624a4428492b82060614272802712560604a0789b69257061426a845d002a1b7c494c2c30129249e59780ed1579236e3af879f07ba1f121ebc0ad02060bdc57c83d7030a039422e84610f92236c3ae856b124e1ff246dc0e50f92040c46d892787e629da46dcb27030a00540138ab5021e03b42f4c45d21110f5e1eb8b4c87e303b4844437986f220343fb8b54833700a400a819b04dd0e161eb838516910f5e406880b16e50f361e68b550fe62d321e6c80b0ff22e0a1bccb7b0ff22d22131c7f11601040e1eb810305ee098c57e80e50f920fdc530426388ba02b40728263229e17a469882f7124e052457583cd147a094c1bc43cd8d121a4c57a8aef15b620041e6437994c20fc454d4263815a1eb417b83ab015a03942f4845d1a621eb417b8af510022b9c2c78ae304c60fc4530426385ee02b4014801504c60de456d869304d9098e014801508a611fc136868915dd040e1eb80e5015a11740818d3104c60fc449382bd11b5249e05687ad04bd236e22e80ad01ca453c2f48805100605245a48b591562163c59c8253149616943448b0d08fe2da22f4c45d08be464a131c0ad100629ca081c3d70206098c07287c907ee02b453b880914e5098e081826286530eac0564263815a097e17b83aa82070f5c46d89290206097c1f8938084bf040c056845d002a009c22f8ab904be1a243498b7716d62c544068b510b52166c2c789c913aa2cac59f80eb08fe421212fcab901ca05245b0845d14a2094c8a7414988c611744934103815a118c22e801508c2007408182630d1e1d5455c8a510d1a0db45bb9271101a2b545a883b70b520d2404082bd1e39040e1268b6102062ae43a7814916a2166c59585a913920ca4455890b0b1e17a459f4149925602b2081c0ad07e2097c27694fd14a2037c081837516561d340a4897d96a224ae4068b76829327242d2858f0692052459f492991b629ea493c7550cc5236e1eb80e5015a1f2446d87f707ee29ca46dc3d701ca1f241fb87530f861e6453f471988c61174331868f1d490f5e17b80e5015a27a41eb8a030e3220143fc8a07141622363a992668e330bdc4f480ad0e32281c40189fe8e331c644f083d714061d6417b89e901ca02b49338a0b0fff1fdc4ff471993ea0f5c501845d002a1184013831d0ffe2674083888d140e1d4c2b58718911b0c741eb8a0305ee27a407280ad08c6117423087ad0fda34c450583fd24e21d5c38c47ff87ae16a450143d785ee27a4056880913fd0bde1eb823505ed1f9e5b98b7b0fce2dda17bc3d704520bda1e4c77509ca00a400e84dd004e17fc099928506d647f450042f787921ffc1eb80e5015a139422e821d25823c8417b89ff159a289c0b490d3218e1ed43e48b7687c31fc45b942f789ce1ffc1eb83c909ca08749608015004e08bc083933f1e420c5407280ad08ba00a426e82f70eea2a94183879901860c1417f83e1125617dc387c6810df90bde18a87ff01ca139c27282f70ee62a943e487aa85ef0f5c07280ad08ba0bdc061892a85ef0bdc05643c98ffe03943e483c888232d244ff8ab116f62b3451389c3077a05a408b85df08210bde26e84e70dfe0bdc4f543c9815a0f843ff84ed07ae07cc10e822f0792009c27283d7043a05f405680b70e1d1ffe22683d687831d5c1e0470f88ba1b7c5038691900227d229cc59b0211106e22e86de846702b400a8027020e043c11985a307c1) (q (ReplayFast.packedGroup 6 0x90c6ee45e98bd2126c24c8f448bd33cec24f91b88ad70a7434f43cd8d7e1dd427384d508ba11843cc85730e820f343ae8c690f8e17a42b543cd815a0f3435f86df044220243154741879a10bc1c280ac879b1dd43cc85730d7e1b7c3a4874515562a6c2338aa3079a1d2c05643cd8eba1dd43cc857308ba11843a083cc8ae7118c23085728e972ac44038aa68e931afc315831b09451d163cc86bf0dbe0c6c25182210386107c056880704be510c3a247138b421c4a3a2c235063a16cc1c583b507da0c1c37089da8d7f1afc14a873981261c661828a7a8e2727bc23389f88247048c2da470f8eb607e236fcb0d0dbe1c4c58880ad10121c3a389c7131632024c3528b148e271b7c58680ad0fee1c3e1838ada8dbf1b7c0498b148dbf1b7c5888b0d015a1a9458c87f715b60c1453146a58ea61a9236fc77b0d3e2c3405680930fde2c5458c86bf8eb61a9618d81f88c5718ac59346919e061264782462b9622119c5ae45e9904e1ff22b9c3150ebe1cea2aec7731da510363cc8e2a880f10342038ad6870b0e145738af9100e2bd21f3c3e706f22b9a29dc4e709aa118c23084dd062a13b40fc873b158a16845054539820e15aa1f0c3e10fea1fbc5a643e187c22d2220ec3ef09ca106420e957089471d740fc445389363d0a211c4e709aa278caa1840311de3daa20dc7ef100e2d5213dc46308be09ea14ac29501262bf217bc09305ee2e1a1fec5dd168508b60f9822c87e307cc54843eb8936506a1f3c60907f90f963aa8718824b1dd409243db8fee348a1e9c4eb1d7509fe289910a842b08542b9421b84fe086a1e4c517285d0bbe01a958085370bbc14d43b180ca54421bac51b0c55024e3d6809286e70c5477d436583124f9a1a4c3652b550ca64b68e1684671a8c352422d812e1ce210bc96d16e9066e28190a2819707cc0654093842e024c056830511290516390856a812708cc2cd8217071a1dcc0a282f701ca024c1d8845106b6107c55287550b4a0f1a049c2330b4a08cc2cd821705ee0394049834908460f1c5978abd0d1e1a042c785a914aa2dbc5a189cd06de0eaa049c2330b36085c3b980e5083e0c6c43a837311c2024c116819b02920ca21b9c2170466139c26a84dd06e60bfc18289790e1e166c19480e486e7085c119830706e6051410b8233003a137417f80c50aba029a1b9c015003a1f52194ca6514da119c531423386520f040568145042e0bdc1ba838d083e114419485a306e60054013810707d608ca1b9c3e504650ca6056832907b6051410b838d05ee0dd43b9841f08a2039418d887500520dcc0a482bd0d1e53c40cd875509ca118c230802724e226f40c088e10b421a444ff437381ca02b4110880104bf097c58e43298b56085c1c6859f028a02b417b8375083e11440148015004e0ca41b983e707ca1a4c346810904d604c21b9caa710022ac2194c31d028a085c1c680ad05ee0dd43b9841f08a2039418d8875076a0054013810d06522c744dd8b4901d642a435f868d16890ca63a588011646270c4c480eb1156242c2c994a5167108960e290bc842f0ca414a80e5015a2bd44008ae70b36163c2d485a515be2b8c4d68adb08ce14ec08d8aeb0d1e1a042298a3d15de15dc1bd827706e624520a2c295015a08943a2822b044a0a5410b859b15be1d242c78ae303e6039411889e915be14ec00a802708be26b408480e92126156c48685a510ce2b6c24d8144844b08d4112423394d220045394225816e08920eac1d5119d0896182844d042e0e34119822486eb2dec4008b548467139c26a86d1042e0394056802908be066c3ac82a5017a030c946868d07b608cc3da8f4d06e3126c8e04233ab1a4602112c0e5063611342238217071a0bdc27284dd004e4e0453f89970466089410a818306e216242ff83c92bb10dc600a8027162d08ce22682f7042e4e0453f89970466139401381810916276210bc0ad042e0ca21b6c235045227d217bc2f7015a1f343f387ef0fd22dfa17bc7cd015a0bdc1b6859b06ea0d241e98ab901ca163c2d285a9167e2c544e4846706e22d84347868114a20eac5b543498b360c541a443d3815a1fa41b6859b06ea0394558858f0b4a16a459c8b0d138608841b8868f0d02292c5b483ab80da11fc251437596561fa4591436d86da1fa43f58b4886db2ddc3fa8b5086931dcc27384e5002a009c2d48759154a1eac20c83d3045a042427642f7852a02b457e87e915e90a5605682950f9a0db214ccb2b08ce2d8214ac0ad085e0eac14c8b87015a118c23082f70d1e1d543408a5124e22dac389837504ee2b543b7858f0b520c3c2038b3f1392046c4d78889052a16941a442f7853203940568b610e26169458a84670b362caa14cc0ad0e260a642cd82f686b3046c23f830f0af10bde1ac80ad1006039411082f686b302b4401842f08c6118434787550d0216a41b68b231496270c5b4858f24e20dd43b7827716722b3429d811b061e101c1a789170aee11fc1ac43c796322d942338b2e86e7223caa742f78b4a2c3214cc0ad085e0eaa12fc467168908865ac84671645040e26a81850d06139c26e84ed0ee60c543ac8aa5158a1684275813101ca117400e845f0b52169430d8a3f1f9e040c0748b05093e494a081c45d08be0a644d840ed93062a8c07389b481cb02b422e82f70206097c1e3837307e2) (ReplayFast.packedGroup 6 0x6dc76441c382d2070c1da87c88387040c3cc80ed0eea15cc12f822307ae070a111c25f02d21e640818c6924161dd42b9809309ca009c1f1818304460a6212fc0ad02d21e643ba85730f8a46148c0875b1372097a14cc015004e08ac0d585a70219088e08180ad01261634905860901da05a43ba87990ae6125c26a8015003a009c04a822b0c3a499c26387850b4e1c9c3ad81332956088c3ed827322be474c31d8b5d16b22024575427388be097c8e5852b1e9a426c8e0425f8e122d645b98ab10c76276a111c77523fa1f7c1848395113d040e0b48799020602b4076873714e50886231845d2c2d070e21283f881db05a43cc80ed02071d4c3e140ed815a05a43ba87990ae6024c24b87ad002a007426e802706060c1417c831b070a2a94251920b05ca029c03a85a7021a1f2416183f7020603b47e78f6d0d8e3de20b4c7750f3215cc04984e709ca135400e84dd004e0c6c43a84a30e1e103436780ad060a0b1c17c8997070a482c0c180a7070a005401384c70b4e0314086822b0916040e4ff8a03101227a2049c093042e1d4c3b9831b154a1e7c111825f0b52009c22f86df0386005410b859b0212088430b8453046a087c27281812a42139c26e86a90bb61a0434786f902062dec4e18a4b0f9e0a62081c45f0d1e1a042c787890b36548413983410206194c0b485e9139a2954381829980da3d3a139c0ed02d2273452a8b4316022dbc5978abd06ee0eaa0b4c7cf0fee419c50b81691581097e2728027042e1d4c3b9831b154a1e7c22f86df0446070c0c095210f1608840f984e708ba005426e827308a60f9c1bc822f043a0ff42c4810913c6104414c80ed05ee2b1c12f8b5514421a043e781691dc21be446642f78a4e427214ccab306da177c505427389ca13743018243843a0f9a111c0bd0441024e10b86a50125070e10b80930ea6088436f8015003a117c1148223045602b40e1868f01020f9c12181f88387088411582130452024c05682170ea61b7c27284dd07ce07e41ad94310bfe16240e14093852a13940138221045208740be8235045e085c3b986df08c61174230801d09ba117c04982f7140e2d44516841f04e60c543ac927115aa05a414c8589131a2cfc2ff85dd08a50a660498a0709aa005401381090d0626a2139ca07042e118c00a8461004e041c55c83c105322cac93892ad15a9088604983f304420fa410b84e5004e09cc1c683ef0cde58cc0c1830d0f920054013841b16f90c3613983e9042e0e343a986df0b36162420e427387d20f1c10b875309ce1354139830d0f321a1a186c273015a1afc10b427387d20f1c11080ad042e1b7c3478681061a1a941f3859b0f1202b41f3858f04e50c363b983f50dea0c6c3e0427389ca137405683e70c3a181c1d785d30ea61dcc00a80270f8e1f24399841b021a06b40ed81e106d609cc5308407061a1fdc5258acd16722da44e1837b06b10c365b78abd139a2d0c52a830d06de046c23f8578878f085c1fb830508020f1c36487c888030fdc056859b25be1e641f343c7860a085c3a980ad063607e43544221812602b41f482170dbe0e4c2d183c708020a642d4859708a21b2420e81c384be070c406822088a30c1414a4299842e1b7c3a98755053110061e3821709ce135420087530eaa1b4a200c401078e085c1c983e90dbe139c26a85a90b2e1b4420ec31b09ca137422f83ef03f2114433785fd083a0ff4059845388a6126424f8f3888a7114c8db4401842e02b414a87530b520c6c0fc83e6878f085c1f484010bca138c31583c689c7085c2d180930ee61b7c23184610636138c39d83e50ea60a62315c2170d4a0a522f2c77308c61184182831b052a1d4c39d4401842e168c04983e90dbe1ccc39083c703f20a5414c84e3060a0f921e3c2170b52168c05683e905ee50dc1e383e5060a0f9a1e3c0ad0dbe0f1c12f87f504410fa618d85e5042e10043a983e90ee613942318461004e1cec0fc879f030218ac20186f582920af41f24403815a085c20186bf87ce166c3544403842e1d4c36f84d5002a009c1f680950806043c38946a98dbe070c11087f7078d18ae20087c90bcb0c6c056821708021d4c1f487730dbe1394231801508c2009c22f873b03f21f043cf81810a760f9c2d4859b020e176c1e680ed0932424a2edc9ff13d21fdc505453b804e13943b9875308c6118439d879f03021f04470830508822762200c2170ee6100417b8295083e0e3418d887508a114e627384d509ba168456289c48807117400a8461004e168c29c440187d2085c36f846308c2024c17b8295083e0e34228830507ca100414c875724e10fa604983e907e71c6414a43e9842e106c3b9831508c611843ac873b0f3202b43e483e907e614ec20183e68a77005426a8095004e13943b9831508c611843ac873b0f3e0604056853b0b421ffc4f4441b862a1dcc27384d50f8223bc9c043cd95fe460213dc1a30de9085e1e680ad01f60c1c1e6831b04f602b41f080fb046a0bdc27384dd08be25b420d82ff0dfe1aa410b441b8eb6118c22e8029002a0fb41f487c1151509ee13d83cd0bb50bee24f894a84f70f3427384dd0d3e09ec17d86fe87c30f845c1841b16f5176e07d80ac87fb176c5aa83fd1461176e2f28a210bb628722f2c5df0bca2cca13dc69f04f61a521e6c6bf079a1a7c18382948487)))) (q (q (ReplayFast.packedGroup 6 0xf06041800518410d663bb8e14848744d41ac9121009612741e086510486241c35782c5130e0f1c8048f97011a274c41a8289062a4ccc379840d0d2d0f061ac9121093a0f041e38f9700ea44521e3c7e50cca514c4728b3d011a3e5a1e0c359048701a429280c5048644da1d7c8fb11f223f4410883108da11ac03982512b690e466f7900a86db1774a234359875e0e441d7912106da4bfc1ac43afa2420eac89a849d075d0e1600a804b093a23e447e9333062a20c426f851f0de21e64039828907090ebe16384fb245e18c488a846d015240243c98fe922650eae89082170a4a44dc05190090707012c3c0436d86da0e0c1c8d135071b0b1c4834383893a13fc1c14385a40a0c221c1d115226a554416384fb27850db64b788f92436149489b80a3279a4022189c41f2861085e10b836d06260e1432c82a522420e0c8909311226a1964152918f0cca262c7cf4385842e0c4c1b680690a4a031432c82a5224214945d783838c2600a2189c36d224237846f28f8d062608047ff431386da3e348908243220a0e0c881831306f10e0e3f2866500510db610b902521fd0c56025921b11c6521c4ef9452861b001413140ff99be09e424e94f518b60dec07f421786da085c88c831506da0c347c8912106f31274b034217861a0db47c890f922420de487c80690a4a085c88d870722390de6152865312ee337c0c286650d2e1a642d5859f263221421b6c30d06da0de21bec4ff093a115c4b78cdf2aa25114a7a88fb11f223f4310863912d24b144718831127224fc29e9447295e24c448b811b1df9078e0f1899286f3448489a811d1f2d0dbe3848f9e86db43fc18691210d760c4424e80690a4a085c89b80a30e0e01d47cf4217818a04de16088b51c9e0a9410b82ed026d0d666a49140862b1c2488e430da2420c3418a9135062f1c2489c4315a1fe0afc1529115093a13fc4b788f911c6511c47e883119be00dc02584572aa25114a5794f50c620dec08d827704d60a3c11c889124ea56d40a343138e12441a188c4ff093a5544a22834b19be53d4310874d11fa09dc418892306f652ba186d0ff052b4d1427d82c711de0a9472786530d660a5217bc831288e01c408d82e5847a1a9c45095a08533238c3099452852b1654134429384d609ce323821b0d2d09be19083431799098e00a8039183213e404182ed0a46098c277426d808a1414a7b8c5b0a5a50d4145828d11f623e44e388972436026c08b8415109a08f435394490d861b043c887470c6a24c422c800b0a8a4b12131c4f900724e6c3d186fe82d316dc0b485b484bf011428288f911fa486c418928284871494111c0a3224108860558bcb1e15085e29186af116a0bb437f87990ae2490210ac3110626204a0fcc76507060d020e1c0870b9e2b720b4c761161501e6353823d2476237c46c881d116601e440941498642565c80a41098e1214ba081c18b161d03ee21b818b17b903b60c9860d261d0396903819a815b0e0c1308de8812748046994029a8a60076454808c802b039400a801d0529009e27f843127f6121200ec739002b00a400a84c3042d005601480ed0ea6005493384c30126139426a84dd004e14dc3e494e31ed6186c21183e50302100a00ac75301da499c04980ed0052139c00a801d09ba117c05683e70a6a16a42cd858f0dbe1aa4340868f02921be4040824d020603ec51e89ad15ea2b8c577806d0dba3ae207dc76d0fee101c56689c316722da4525830f01f5040e5808ad71686273452a8b6f080e0c3c3b880fb80da0ddc08d8277133e0a4a076c02909ce13740768535042e1d4c056859b063607e407d835506a60e341c886a90d021b2437c830901620bca07dc02901da14d410b877306361f042cd85a9002a009c30d80fb084614ec08680bb036503ee01480ed0a6a085c30d877306361f043a981f90b3602b42d48015004e1aa436486531cf2043405d81b3138a176a076c02909ba2812014c0ed01f600a41f380ac81270c5c3cf81c280530c1c18d810307de08a407d80ed0126125c27284d50052005400e84dd004e0bfc1829633015a0f843b98753071a164c2cf85ab098e1a3433785fd1b7209ac2fb8183014e0ff40848f17203204348619101276a41fa084c24d0442550c3704103820603ec076809309aa005401380ad07c20f9c3b98753060a0c6c552859f0b5602540848539141627d43fa89fe820702dc07d80ed012602b4081822f0b56098a081c0ad01f603b404984e50052005426e80270206180c0be823707c21a4c346859f0b2604241fe89e304da459c4c086e107da122a081c243015903ee081802701f6024c2d380150b3204244f180ed044602b207dc0ed015a024c11585a50206139426e858d0c3a181c10a80fa8207024c2d380ed002a009c08185a50b3204340b483f70abd040e0568093020603b4111c5a501f5070e3b987531549040e2728027020658cc0c04103860a0c6c0768103046a14ec182816986fa02b2081c0ad046a18240768093092e139c26a8463002a007426e845f012a0c1c17f8ea50dfe088437081030156029c2d286970cfe0d5433783b504e6457a081c45f044503b6049849709aa00a400a801d09ba117c3ba87990ae605a407681030c12482c0e182351ed60c6c04a83d70e1e09bc18382ff0dc2029c111c0751f4a3e8c7ad8f7f1f1a) (q (ReplayFast.packedGroup 6 0xe49de8f4f097a30849bd94bd08ee3d2c77685530c620a5c421885310d621fc8878ef706763c8c0ca814887830144002849d078239ec0df95b316b6524430491ef235647a40418c210a63147ca388a80837f12740288e7b09fe115c47c88fd2436238c10a8831244253fc0df9453288e51b43b78279051a22e44a089190aea1c6c2a08ddb0cd50f0624e91a709f214c42a291eb078247946f6813d26f642a21e0ce9b0781151624e87b28a7704f46f6453180a223e447e921b10624d7469993d92696479487781b5282a42a21f1c0510106001478a914f1c3e45a424e8e7b22ce0f8c610916a87c712741f1430d88fe085c29285311aa63b6479580a3061a3d3a298c083000a14c40548da3205612f40168ff1027a01ec74387050c1a413461090488a6300142928e9b209614c413191a689cf1ab445b447f842e126427380511cf614ec23f84310a8a18ecad892c90ad63d3c3c98f4a8ad722940fe80468a8b12640288e7b08fe10c4308834b09fe3d342a2882d11b24d2ca6b846b08da04ec0fe863d27b22444422855f91ce284a29dc4991e2a45a429d95b322d914ee70e8e1904bd03fe0288b5b0e0a23e4a1a921b01fe4f62273c49909fe139c054904b0c76554429cc709209d14c68f580a32095139e2928f151c32387480b916901460df4384916c88ff23ec273882125923d321c2c51f098e1abc15780b327b248840da82d327d61bf418487db0cf20e149d283f287bf0f7c18443f380224fc21c2c7af05ea06ca137c4c71cc20dba103c217040e02cc0558f63260601447dc849907e63f6c24c80ab1ec6014415784ff098e45c447d88f91042238c2368dad0909081e10b8005040e3e9c6bf8ec7093a012c1c283f31f7212f427b937b14d63e844e281b31eea15941378fae87e71abc1f98f6309c623e41d5843087e71f943328027075718447ee43859d8e012c2928fdb01461e047b14207842e0b1c27d8207245e18c405483ab015213ec16394330d5e020c97f83f51e5640ac24e838529210f4628f842308fd0eae24c86bb09fe0eac0288e7b1c660d2c21886110a8a54ba1d5c4991db2405ca8d84e70c46413a103c217040e02a497f91a91e5640ac24e93d10a6246aa103c21701521264163820707560f4451191e72092459c028878087a30ed410b88f924360f44028935d0a750f4647e88310932085c2928ed9202e4124025909b00e61834a8d93810c3a094c63243ab87561c54218420789320b1c35d84ff0ba60fcc29c80510a760d2c218861122da151441688c511b211b431886cd0f5a14f424c946d29ae094c103820307a1151690d88e3087a4884a7f9457292609e4a12453b80a21aec47c853b09ce14f63c08f4e8a7712648b58f15087a0c4229cc5d30932413476c901709ce14c482744e78096126427f88fb11f223f441088e310625354236944729ae4d2c31e8aa087e712641d5834b086218448c4899923de3d44856904f00964d2c21e882c8757126447c88fd243620c41d584e7133213bc02883f3269614d69e68f4e89df3b646ef8ff089cf461c9e69020875745244cc83aa89cb19c431744e380a239ec99984dd8a3e3f5a26ac499209a01447648e7b09470fa48f3447f8a3e51bc918841087eb18448d543f38932014473d84ff11f623e4410921b11c611b423594ff292618f448843e9836a06dca0a90f087573c5483e813d295d0dbe357851f2b964fac37e87d70fb619c4415873b0f0a15aa10bd12107ea0dbc26082af042e196419fc69f09821964a738757055e18dc3c485a3147e17cc57d82bd067d085e1b783f3042e02ac27f8457011a20f441a881d243643fc11e86a7289222cc1cb85b9201201449ec8813036a05ac063847e842f085c1fa836f07e60fa498191030156403402884c1055e25b422b8005047a023441e8835110a486c40993d92442031c0da82d3075641cc06490bd002a2d040be818303660f7c1ea8308875700cc31b856702b618c431342218892078c4db40158066306426082af15a6539c34c869f09a615942b086790ce24eac3c4873b002a0dac44f87d90dfd085e1f982170a4a08841d590092ce244da23fc1832179118eb38910487570fd41d582170a4a08841f480c481b3108c2e84015802a0362230c015160504a600a8128829b00540a64021802a0082090c0150241117e00a8f6e88bb00549a84459802a17ba228c0152729109600a8a4c884700543cd441d802a4dd220dc0152455104600a84ee805700540154407897e4c7a201c2d31c26110c22492611cca4f3a200c30905d64f3a17ac5cb05ea1eba1fec2cb29950fe616086531c9e4c84a0c934e87ef006cac343f5a22a0fcc0af836e87e70fa47cb43ef91764c2a1f6c85701ed0fa610b80b31e0d0d1eaa586e5068d0f9e24c83e287cb12641f186a700a213fc22b834b286a23ec47c82d5138e4b1447186c10d86515ca4986330c7225943d892c287c74f34a028b5a87c312643c992c8878f21c4a2443aba60644d21b7c2171e0d090e8228934842f090c10b912109fe12741e383ab06de0c5caad436f893a35bc6b58f5906de09b21d5d121042e090c1d586d7009613fc24e8457012e0f8417bc08d0052274c41e883510721dbc145828d103a238c10a82f687c30f1c7cb43d7a54a46521e3c243042e44840549009093a37e46fa831704d9) (ReplayFast.packedGroup 6 0xfd424e804b2056028c8d487e50a931994a6788e511d2239c59e883311fa022c03882030a550fd6865902a831b13fc0c6849d07c30fd44fd418d89fe0f840468b3d11f60632172c47d042e0b9423e82170a92127427f808d2ab620f441a881d11c6533c3328b8f23521f9481542e5817a3cac025849d09fe115c046883d106a20e440e88e31062274ca67944700e20a34145876f0236469cb2282e48c4f1f5c37f418d8bee3ccc0559030823f0c840cc80f681f3014427f8457011a27ecaad8835087a486c471821527b2515ca49876f0bba03e408f818d1491184e22b86128c4705347ee46139166238c36c44dd89ba3c522ffc14d1f7117de384906c8bdf200c10845e598d6085a2efc14d1fb1176e384860b121d174637f86fd0fae19c42ed45a9872e031c9b441258bfe16d43c281248b3f4b9c535456b829a3b1a2abc7db0dfd152605e8f2a89df1c248d544e3905a52ba0a6c08908fa053226ed30322d11356028818f1036133ca7943efa796210a1f4c0af202d0f9e0578ed887cb02f478a41cb904a4954a11411fa7b24884a2b9493082a09e408f81cb127621ca1e0cee501563faa0c7c18f019208f41cd881710da2b921a5c84311ca23ec6cd834a875701441f7437d81663bb219fc1b70736062c0b942a18b72104214ac51f07d107f62e48410829b02dc013407bab62405a02ec7050e12416a013c015052a01ec10b814d00ba3b1c7b181fd1fb20aac36b80271f720a6632c84c1067d009e24c8fdd0e12009a0fec6af26060eac7dc84990862138c47c405d802a0a5403d814d1ec6085c24e81fd0ba23d8c24e821700a239ec7eb851f09fe23e447e921b11c620c469993d9288e01747c281b50ada3dd471385cb0c0e2f644cb41fd893a014436b824d1fb21abc14c882d11b201747ba81fd05b63ee20fec0e329aa15ac3a681fc8533486c999829709b905360558015052a01ec27f8217000a3b1c24e814d05423ee414c83ab0a550a6632c82a5053223e2150cec71af235f436b85a706f90536291808523f235fc1268fd90d5e05347dc847b265a15244c3414d9d8e0eac071407b842e0f041f3902500f6126424e80b31e5501ee059807a804f014473d84ff286a14b4a22955105aa23e44b086332436238c013866b29fe38b4a49407b80a239ec01b8005057e0a940a6807b1aa23cac6a68f4b1dda1e4c2368631264209ac7a882390e12184496d83e51d923bdc79181b503461eba03dc6d700f61c248d586d7054242b203dccdf00f61dbc8448dbb06f905360288e7b029a35447958d4d1e961e4c26a8f2307ca1c247a844d5834e0d1a0a6c6d709aa1c240288e7b0dae13fc0a690f3036e34cc42188452436208441888f90a5646ac45294d50c7207f20a6c2bf033e035469384d309ae13640c0933328de04444cb88d9068e05348d244d589fe115c2968cdf11f623e43b792c5243616e469993d9036a504c8678dd306f90f9e81283c101661b5c0548da11b3a40ac76c853906f90f0610b83c1204a0f9a1f4c5c90d6e10421f3d4db0dae09346d38051234e126473d91e529223b2401388fb11f206d40db8821243643bc91085cb04f2504c854846b0aae11b21e0c0a929b6412a14ac015042e167c14a83c11ec63f6c7ee93cd280a066a1e0c217204a0f041f483e7279a486c47c819b23550fa68d483e901663d3a1f4c051093239ec8f382a1215613541f4856b27b218e44218845104220c40fe94d4868f0a941a343c1a0564134059849916b623f441888f911c623ec41086a309fe115c76c84ef00965354a23805d291211b42a9811b026a18e417789112bee3fea14ac0150b3e0a547ec80150b3e0a5432982c1054a0f0482f8247850a091c33f8c84878314940624295a04a085c14a91eb2096469c9e883c08b3f02a429280a31fb5164e0558f4e89071c248f7441b89f613e48d341fd8c1a1264150934d03fa04ec9ec891107110f862c98f2e81ff1a8c27f870509322d6c47f895528d256c440f80fe8543014424c934b027a20bc41692b5296220844b0846a840f09e44af8b090cd506fe308860d23e90526308860d22e5038e025849d09fe10c40138e8711f623e409e882111c65354236927d0905005610b82070292038c2cf85df000a06fc1f08d7f1f4e014427f84570bca3e1400a82a105a6106c7eb85a71ced106e0198c19097a106c23885a885430a8491045e58d4e3e9c11e8d7f0066306425e8249036e4fa47ba92d91fae18dc2b382d30b5106fe7d38ec7093a06fc2e843e19f4e3ee403e849907c2546c7eb45df840e05247d38a7901c5176e9738a2b0b53147c37e86ff0cf21a043ed93a50b6617c42db43e382b603540d08a5281c7167c1038149042e3d8c75f8fa71ec613fc22b849d00960f8c2d48fdb0bb6225c11e95a12892038c16983971f0a55ac7eb860d14463a1c2ef813d09b24dec7ba45df91f2238ca2986652535176e24e88fb0ba356cc7ee407f8d4e225c03f88b68b53149406543e39f4e3ee41f185a78e123f722cfc20702923f622cac0ab2031164e055902e8ae702ac82b45458c1a263a23fc9a10c050f8e27f849928ed0f0624c84ff1b4e14aa0a4c0b302910b9610a82e4829b147c2e581a3010600d406a941306620254a2681db09b20534940430d85da0d620a4c47f0106085c002830d07c60f046a98f2b09f2))) (q (ReplayFast.packedGroup 6 0x47e43298ba700620b2c3ca83fd15f64c84a0c83350f7e020439d85970b461542013c47d00e207cc01341c78b963aba0c6c5bd09cd050e730836a81c34c7c2cc847a80e301c40e4814d01c2169c4b740e1845a050c038849d0392038423e8217029a13fc22b88fb11f24b147eb85b90a3e34d20a1c14d028601c424e81c909fe115c0c692c5038e524447c921b11c64f642f09492838f17642ea81c684ab229c2c492e70fae16b20e4c14d1fb2095400a82c101c21abc03881c9093208b4209814d0ca64bdc366946f1b1e04443cc882d11b251b4a6a82890aa64c841348fd726b61d7cadd4255802a0b0407086af00e2072424c822d029a3fa4236863125ee363c47c84310c163f72038c47d00e2085a0e4c5df01c200540a693111f71050e23e8143042d03fe3eb811081c305347ed80e1120a177c23e8217029a02f40e4856b1ec603fc7dc41c988fa085c05e8015054a05340e480150cb200fc25e847709a618143518705029a13fc22b8b5b11f2238c2b5804b19be511c332856d0d36166c12a828f20ee3d8a147c14d1fad09560a682551ec5072624e8ec681c305347ed80150d7611f410b824d08ae0db4038849d009608b40e485ff29ae0c44039837b087a236447c94d508da52443a6834b283a0382116c28f04590db61a88014862b194c57d42d5802252520fec6b303f90a3e23e828d815e085a10ac64908e5072e76580ab1ecd071e1c493d8831b13fc42188e511f63f8208ad64f1ff503e62c9904c80531cfc9ec4015805205347d380f908fa00a400a81c7039608540c6804b093a07cc22b8617022a0a3210ac383031904563c9825129aa11b441688f90e9a04520e5c1c7005208540e585ff08260a34007c65109ee12f423b8013001e29ac2b286af09ca0f444c3428d829a3f6a0e5c1cb01f200a41b642518a3e36ba10ac1cb070603e20e4c49d105a20c421e8ccc838f03e423e8029002a07cc0a681cb05aa3f5c025849d09fe115c7f4846d04a2486c4718215051e48849ec94cf288e10c40e481c70ede09e42f088fb11fa22dc41886e300e6259414692f284a312747f4846d29aa1d340258457105a23e408ad4d700e610c4146825106960386005811501c214fc42f42d5839600a40a68fd701f200a40a682d506da3ee40a68fdb0d5e261c483849d09fe29ac31185650c1649a4295831511f10db60a6836d0c461c247ec436d809612740a6845719be25bc3b788f9042a09b47ec42d584aa05347ab42b9897a16da147d21b11c60db49ec4255893a13fc22b8cdf12de23e490d88e324424f64a2386e30bba1784a01422d829a3d8a0e5c47d005200540c6c14d028702bc7b1411b872e05fa07cc47d00520054038c14d017a3b1a019c49909fe20d441c88e310622374a67962b29ae11ac236827706f618843a68922805300a40198f0f00660234014849918222cf447d8c6b086100ce23e8217005212645b64029806600a407c818d011a012c24e84ff106a20e459e88e3106223eca67944700e201cc2968a230a56046c0a182770c220a3ca1288890c2649542a08574831b00a407c804b093a00cc27f808d106a20e459e818d11c620c447d85d3299e511c038807316b6046c0a18277051e072c444418d893a13fc59e88fb0bee288c8b940f9806600a48a784dd097a3c54157818d20fa056c1f98a53030a023c27f80f8831b13fc52080f9967a23ec2fb916c805300cc07c847d042e0f9424e805108ae02340148835167a1dbc10a8e3681f300cc23e83e9042d00ce0c680f9045a063412a808d106a486c14b935900a200cc98184f71dee3d2c22e853c8067023459e88fb09fe00cc2e88f4c8067023441a921b27b206d491082d304ba0de415c8e6300650ae61bc808d106a486c9ac93d9036a20f440e805108ae379c8f590f10d4e172c11e82d505710de6046883524360a5c59e88fb09fe47942fb91e885ab204c1cb935484ab0634116847d042e02f4046883524364f64910883910aa20f4442825d1aa60de453582db1f42154c7768f23047a0b54190811f163609521bcc0bd011a20d490d93d9036a20f440e805109fe115c7a6823d0d4e512440988b3072e05ac06385b903063bda137d2b90df908b60c6826f01f3127411680f884df06347958379234e023423e80bd042e4d6486784c7055e390c2098051029a13fc41e8835103a486c471829724424f648d282d3036a172c22f86af0a3e1bf437f86650cf21f6c24493a50ada0fcc13787af030635141c2445fa57646a21bcc47d017a085c27f808d05ef2cf447d82e58bee46aa0c6c18d05ca117c24e84ff0a72012c24e825d09fe11f41bc82f71d3602bc10b905d215200f460c854925350bde36b804b093a13fc22b82f686f30de4315862fa3d61c1c8f6462b8e0a120a29cc08d009620d441c88e31062533c03986651431117e025849d09fe117c825808d13a620d414488e3163e283a22fc49d09fe14e4aad43f58e0e413a172c18d0a4a0b940f983f5014618ac25e865109ee11dc0098a6b015609746a98f4f25d2148c176845f09ca19f2315c62b05c90a7e290829f055a078a315c0ab09fe3d340468b3d11f617462fb8f5087eb06341fa93031db10fd61fa82e48067147c0198c19097a17421fac4ff2096023459e88fb0bee413a172c47d042e02f41f3418d89fe149417281f3031a) (q (ReplayFast.packedGroup 6 0x24c2098153011e0b6e35789870ca213dc9bd8a6b097a06cc23b801100264d3c27285cf28e24b9a047c01502a6023c04982db05c6063c16542e385da077c0b942db802a46040a99573011e024441a88e3031e0a62165d029073a3b5a14cc015233647447a0903f0a0e012c24d93150fc9063e055903e82a7023c00a80af207d023e00a91810126023cab98051012220d490d93d9244206d4169815302e7147c2e593eb132e27da0a9d12926ba4742047c0152302054c047819905b64272047c08f0d5e261c209883524364f6491081b505a60d640afc65109ee29ac25e84770022004c27281598eba4b9c3cf966082a700548cd80bd012e050eaca8074824b183cabc4093802a438c00a8fcf02be147c00a9181024a2bfc0d781530d761b5c049903f05da05ca049c0152302025c04993030189024e357851f28de104c00a8091012620d48898143266658f46c7849705a60564782415f824a06bc00a8fcf002a460457f86bb0dae057c14c82ed0a4605ce9f58b2d002a0b8a092c015015e05cc7e780af002a46040c8812482e700547e78015230205cc0bac015207d05ce0c8815f802a092c8e84153802a3f3c245817502a6147c0d8801523021aec36b8091107a20d440e921b02be40fc17693eb165a05ca0afc01508ae014469990fd02be41ba0a9c015230202bc1658125812220d481f88e324361abc28f946f0826142c028933327b2488424b81b505a61bf49f586650cf219c43ed84890ada185c0a9812482eb122c0d880150dae063c0ba82ed0a464fac5968fcf002a460435d82e3812220f441a881d02e748641cd963d02e62f5c5db84150e1a0c0c4ac8bad113a09d417141438d5e147ca378413002a486c0a193331a663c1424d91128597115c7d28f731ec203241cd823d09a90a66803904104a321bcae64175802a46040ba818f802a460422b8051031e014400a918108ae064412591611492427a125c9910f0505d67b090411fde16fc0ba418f9f4a3f447b985bf031d091e12593ab0d2d08b614a882b245d08960e082248407137c30086fe82eb0e6c0ba415980ae0dba0a1d21b27b206d491082d300a2142c47186af0a3e1bf49f593330cca19e43ed8497091205642b681428403075c4b541c98cf257a20afca4921790536028801526ba34cc87241458e620512087c54d0821038e06a81a1021d00ce043865b0821009e21187c6802b009c046801500661964071804b093a13fc41a883911c620c46d594ce823b59c47a740e38066053424b8015007e047432c847709a6009c302815f00a2038c27f8457054a023434f8f510d4e20d42c4859b0e1241dc3e5890e82bf038c08e802709fe11f40468b3d11f60f9c2e88216829b057c08e814d1e9e17147a8414d82be053408e88f9243614d20afc027011a13fc0af852b0c12053408e883504a21f2a0a6c14d02be51cc384811d1ea1057e12388fa829b04747a68033002a0474292931101f2355c76c40e3802a047401983511e9900ce00a803301c605347208e3d004e0934100414d804e025c46540e38066025c08e802711963caa019c0e3006602bc81540e38066009c071849d09fe11f41f0821681c70534019c027002a1264029815f0066038c46580af030a1264029847d042e1af416583eb057a197a071c499004e057c03a847d051a126401380530066061400a905d07d62084235846d0aa618c40718431144618441f8883f2159038e00a824d11fa20c4071820329ad057e013811d1db24afc08e8431015e11f42f2414d823a3caa019c027011600541268032823b005414c866908fa0cd414c802702be047400a814d03e6072411642f78a3e0d2214cc01505460a6423e82f706690db63c2869e85ef009c0af811d06da13fc17b8a4086db0db4013815f023a13fc8408a95167a23ec2fb908e86db00541518027057a0db40c28379070619645699321017a135c475817d048e06d442193d8870711f419a802702be04741b681931b620de400a8281054600c4b3886a7211a100c01384ff12fd0de61b680ab004e11f405e821703263fc21b6c47d066a0054151822d09820af432c8afb14ce04d4a55831d006209ac11c953b2642588ca7387650aa62e9c1b6828102be009c27f936f011e024c1cb883510722cf490d885511f64f6407b85f7036a5984834422d804e057c08e84ff04590db600a82bd01560a8c0af802709fe0db4260865929ce2beca55855314ce0c7409a808f10722cf442a88fb01ee17dc7fb436d804e057c08e80ab1fda290459e88fb004e057c08e80ab09fe0d2e2fb903084c34c1452041c9832e06140ad81c922f6056c22d843e839312fc2b38a53039228ac13083f2848f20dc013422d85ee023a0afc22d02be19a400a415f848e009c23e815f05960cd605e821682bf11f4013815f048e02f410b80e523d90c462b08474845b009c116824788fa00540af86d705820a8c0188653048e09aa165c19321510a3ea0b86fe82bf057c00a82a3053108b6055822c82bf009c05580cf02be08b646591a682bf0054203815f045909a60c990aa82bf00540c282a3004e02f40af857107f22c4a0afc027017a057c3dd422d845a02ac013904d126646a2116c01505820a8c695801505820a8c0188653116a393c69b828515f6278c20041c98ace056c0854081832e461a038c2ab0c8e) (ReplayFast.packedGroup 6 0x10c68da91931e6e178c7e244219f8601d48c8441f8ac64c8a206c7230e5e1f1a203c9b708421bea201c0cf1ca1100610b911e87fb1f6c21643f9810610421f8c54f024304842c243e587ca491428d86af0cee090a1f2ce4f001d0f861f283db07c247421f5c3e9205a445c0db90d087d3089480181b91ff10e963df83a507f50f9e461839887cb04948eb43e18c1e44a21edc6110c1644ca1e8cd151a261fb467243bf83560f54b304399a6c64f5c1b5438d8022566216dc2db23010e264b88dfe870b2f845eb83b717a10e0e47983831a2e20246744383900620043fd8ce686f31fa44008cea86eb32b463283bf18e10dbe3888c0d18110d262e495b8867f15a4085433583ba2d4a173c06325c50b8e21584270dfd0b6e7e7819921390b3e9fa8fce85972f1c4968bb6856734b49238d110fe6339214ac57f0c0d07d63c381f51a3a0f6c3fd8cf6851b0bac146428f8c1a3c1a146d3eb083e0c22116c4510fa61b32092c7152271003e007801d024a46d20a1c7a90759003e35d80cf001e0a34167814309f61abc041851f0822171ca37822c8287050c00e8295051e3cda14ac00f051a0b3c27d801d051e46fc8e285010c16241c91791930c62231a147c2b3001d0a361468143003a3cdc00782cb09f61abc041851f08220a54163828e85970074146800f09f60b1c9178631237e0e348c9849f2a3602dc10b42b3810613ec957851b0d5e19dc6d24299894e5282147c6cf253a559a146c00f0106146c35784fb058e4abcab38423253d05ce2159430801f04940078172824b146c3578677137e51bc992841305fa12cc4c2869d0f124d8a07dc1c1032e0492007c143001e3c540078fa701f600748ab85e31b52453a07dc00f003a5842007c143001e03ec1468d530a361aec06786af0cee26fc147849706ea51ac1b58789055a208a147cda91e56356403a428d81f6003c147932505a60a32147c00f053203ec147800e853348fc6d4902a851f35642f1428da676304a0e3c043279106462fc849481f7003c0a18ec701f63d8c02293251b520b4c7dc9487093e210c4228821106211b4707946c82a715b42f340fba47e003a048d3c900c64d8c8fe87891045003e0a1801d001e0a6479b96490a461aec06786af05da1f9437f80fb093e054c8df80af0fb6085c8e286110cf20a7c0f1819122fa0b8c1f8809121b627ec41e84cb103a332a0a9c49f0a0227ec306828c81f71abc29182ed0dfe592404286bb019e464c27b932d02a646fc0e380af111611642e390db042e47149178c490c2245f40d7830501f5054eb2486bb019e02bc4838217058a03340a990da83230b14a5f400f828600747e2828f03223cdc8df800f0bc6464a007c6bb019e003a0c8c01d0566140400e86af1e6e40d486d9193008a07141938191073245f2147c28f003a0ace2f18f36851f007435d80cf0d5e39748c988ed058a054a0a1c0ab2752050c0b941d1913219ba0b9c01d2369050e0598143003a455a0a1c01d206a131c00e80bd042e1aec06782af12da05cc14c81d10326424c0a195a9237e010c83541d1858a131c157896d042e1aec067801d011620f441a883b103a486c43d828f238a08f430881d105a60bac173947d05664e940da81b7072e0fcc40790da851f085c30e8715011620ec43d8835243601a461d850529fe396c72b91bf038251f44a6820c82e7007405e8217053205cc0cb917c82e70074046883b10f620f440e82af098e085c8be828f238a08f430884372af608440da81c1026a46fc1f985cb02e6293c0c14299803a3f120e3c087237e071c8c9428f906a486441e881d21b60cfc8be415f864206640af42218a02141481b41cdac7a438a0c7c4d309be4d3c36541758fe6301a0afcb7101e90536318846880e31d8c34f401d80e20074054817480e300741c68015029a266405b80712335053600e838d002a057c8cd801d029a1ef4038c01d09f60b1ca198083245e1d6c20986af0c860f4400a8071093644a48e8853b213901c600e80b300e1053600a9181003a13ec1639433010648bc3ad84130d5e190c1e8863101660534421886b104211b423e849b08a61a44ae68ef482bf02dc00e4071802a3d0200ec0151f9e00740c78413026e4c440af80c5098e01c20c7c18f003a0b0498880150ca6532c45a82a515f6596409b82cb147e56a49d1418f803a063c0e6851f002a460400e82c126221abc32994cb054a55cc8cd809700ea022c24b88350d3e486c206828e839b00740e6818f812e4c440afc015017a024a0a1c2af098e56a40ad805706de227c17f808f865a58b200ec0151f9e057c357808f058a241c20980150286007428f946f031e0b2c17687e52ad64fac33c83a304420a7c18441d1898e0abc357851f28de0b1437e93eb061219e43ed842f08924e94106836b28ce06d4b0d4143811e057c0a1808d106a486c2098097039a0314357851f28de172c16293d9274e0e120e6c0152252103c8e8415f8d5e023c1628907082600540af801d0a3e51bc0c782cb05da1f949f586790fb60a7ca5f81e2803b0b1448381cd003a0a620e6c015031d057e0a1815e829b4f641128015029a44aa0afc01522524d648714143811e0b144838015017a02bc049c1432335023e047809282a71abc4c38651097a0b6c0af81cd03a247f449b81c9141d024e00a8fce811f))))) (q (q (q (ReplayFast.packedGroup 6 0x1427b800f058a128435d80cf05660054178c8ed11ee29ac25e84e10eee2d5c73442b3889a182c35d80cf05661dcc7d04219832e03920e8c5112765024e24f9550800b00148e881d1012618741f08005001e479c3838219230610dc672830519510866002809307c2187400791e70e0e0b1465441d1812644cc002c2f1000a08648c0843701261874307800f061e13ec16384a123aa1f3c67580a9207e07040e88c2a861f0bc40028219230210dc049861d0c1e003c08c87cf1f9e065c18780ab01463d048da851d00c2022c41d887b2af608440da8abb110612cc21482ff2a1a3142187cfcf032e40fc045926501f50a0e1418d15085e26cc214838318960c2210cc2c501260bc4002800f061e13ec059899909420464054861d0c1e1f3c81f8f41213a070416e813d1856332410c8b98861f024c30e82f1000a003c18781190646028c307800f236a0d043f18429090d0d061628cae86473f3c484903e861f1f3c8ea42f1800a024c89441f1858e00dc72782a5116a07c41c387d2859f128465741fb9efa1f743d18410810323fc47c89551236117a002c0810126003c30e8341000a182c16781fb07490b3e280860b042e0c3c89b41fb8f9e345414187e325f657643ee89b3086e10cc2158cd50f160e0c0fd8c28800b182c1de83230f9e345414187750fc64becaec87dd136610a4202842b19aa1e2c3d18d13070630a41dd81fb1c9e00120fdc1b903f6266c00a8b97117e165c2d189131a1618fc68340059852001410b84b319fa127c178822502fe0b3c0d180b31dfd0c8e1919136877b182c00291a90f9e34543ba87e325f657643ee89b308561e8c61483eb1c9e0b3c27d82c709410d060498081001e0d0438383a581523f6a1a0c70723521c1c89b870706470d04280860b06450d067a780b31fb50c8ea4e88f9243648cc826430f8a5e054e28e80610f9e140430588f902a638a448d82d30cca2aeca2f849483ef03ec0cb84808103182c049800f0c3a02043e787071a2a0a0c3f192fb2bb21f744d9842906c60d84202842b19aa1cc43978d13198e30a418783bb03ee2aec10b85850cfe10e40de81b91a16343ca9c877104f222f20fbc60b0e0e335468983bb0f9e34542158c290f461dd404480051c9e0b3c1f482250bc60bc40fb80e485e34004a938ed0859f1cbc390835302fe5984ab880d5058a0d041d240818102003c8d480970a02182c007823b01f10206049860b001e0b3c040808b107621ec89b904d01f6461a167c00f23520b142f1807509323d3c8e1805b055e56a4280913704d2022c41a883b243621ec82681c1013e0834169938c82a7147403087070c1614343e788ff11f238a44aa891b0cca4a8424a84cf02a50a4e00a8f3684b700548c94093815e024a11dc49f13f5046600791d481eb0c840cc808d1072215441a9219243620f444280c901de03d408c846704b6220411d886285073454aec8ce4812702dc0494273808a1e02122d343023d024e05e80931f9e3d0400791d5261240fa11bd48d124a170a049c4130126003c11b8273048a0a0c763849f0b8a23ec44b92bb1ec509161228fda850b12cc64542838a061c1c2f187cb1be509ce7d385e31e2909162f18f4e846f003c8d684cb046e14bc47c921b048a3b047ae8e251f7d091600784cb235a37cc11bc00f0e0e46a2117cc4d13e6315a049c0b7012508a65e18c67077a31d210ecd2d0566087440587f91a3d08761598d2d19e61fc467741f18ca60a4a0e6c57d0919024e1a88092822b1e7c1ee87c68127393c16082a52cb2194ca0c88b5001e0734184811518fa024c557928d0fa6462411c8e011fba43cc71091ee8127003c72782c10ca622d40e68115054a0c2457d92f7283202f416b8829012608740f884b30c8d024e00a80931fa907c6259848f046e160c0f8421d850a11620e6c2a515f64c8469b9659089a113c22389e30f8e4a34117824506d608a410e931702664b8c2c48b310d2d045672782c1054a596432992f7283222d400780bd061231f41418aaf251a1f4c7008273054a0c2416981cd18fa5964946824505e6109c3e3872f15f604520e6d181059e07347db8fd31f063f447b08ec50d56115419141cd8116073441a4115802a13744d986990cfe0bc411b8185022a1084218860b1fad10c667e8cdb0fee33fa210cfb9093e3b1a08ad561011620d490d8421022a4082210cacb013e3bdc0e28f4a85070a94160865325ee003c05e82d70506191c24b84b308623f3c0498420886300542184283854a0c2457d84df1f9e024c14184970966108226fc2a5002a0a0c26ec4b308610a0e34c828305e6109c218823785e2123c2cb823689ab337468087f31a09132e30591a482eb300c0ba8be08287050c926808708210bc62c785a5091d04de2698d92803b148c1788556801f007409b800e850b54848cc401d850a0072260d5652c4d127626f8da4840713a41014489893e546a192c74f064911ee0df95548103020489b43f180220fc21bcc80306f111a6741956286931adc1a4445f8a1a1bb21b9c51f06e510f62ae892e880712cc6c6432989660ca2119c76f04650f963bd9094850b0d440074221844246dc2879032803b1aec00e83e5080610f4007865305560b0457d82851a6e00c497b828d279d090e357824288b33f3403a9198887b003c00e83e529b6) (q (ReplayFast.packedGroup 6 0x537a092c5251fb6032c0578f96822b049408a85250826075c0624115822a04960fc8015206a4c248e14115882604541c38125028241348248705209e182c6f941418c56049448781412ce2479a0a0c60b2ce247ba092cf631fb63f5c02286a30e0a3f743e79022822b04940a0811482b31de41af414181ce18ba08ac115024904e682b870720b104de4a38fe2822b0e1c09b8387094e4df498f819b151e154c04688351072486c41888550942087c10986090a4e27c40cc93c7028204e41148115151e15943e38729081a0c2c008937d094e11f40228c13064e51b420a81b5051209d40ac83d703622f8c5d08e8f0af1084e253931f0336063c9be8a8f0aca0d0c1858011022a19441c384a1043e1f1c20687290f3e084c114c3f52099084e04688352436129c0228c1301360b4c0da815907a606c4109859b0b3a1a7c17383011e4d084e1828bce831f194425392f7118623da092c12501ce47ac82591e5008a0b7435586eb0f9e47b2092c387024a04de8f58fd9123a412a092c345070e04dc092930f26fa11a209bc137094e4df498f81b109162a3c08a8565249e0d0c2508385060a08a209bc4f7010e0c2c54786510022159408a87c7081a1ca4359842302b2084c0c741158ca2129c4c38137118604521a2c34503350f6e11289a4845708ac8f2412587b604920e7c1cf1fad066e7b18fdb04e63e9a0a9c19b0e0e054a10ac4f70d664ba410a41c38c9a19840e144278f4e109a1f6cb8900da2eaa1ebc4a9151e19445124143875a1e9c0a143998d76140c36b85190afe11642e58d3d036a1ae43d0809b0bfa486c30486da8623129c18841d7895214644b3857f0c2e230c032849903ae40ec1cc43bf8aa604f419083ed134d029e176835904c612f429180a7077e003400d856125ce30641eb447986b212f400c800d26b6306423c86ff0fae4a921dfc2ed06b2148c0538019001a11d423c8c1909ae1954322929b03062f640be83bf0d0a0f7a265d5cb254a18da250c5252312008c8c144998a32185c4b3857f2556003400b8a351939095628f82a523f21814298825488b3146422c44938826044e28d84a7118619dc08989bf0121117e922845e890f4a643c0448185ba1aac2e587af030206d41cb8d391519117e28d838f080f12cc461438f8cee146c9e4809100320bac20389bf0df613a41c7445b8a364f24259800d1186025426c840288b34be42bf85cb0032181c3d28182889f486c712444b85da2aec0308523032319dc0c886fa888f006c97c4445854a191c27688b48877005491f8fb488670b5c2194329854a0ca2219c2bd190d109e3d48410859f0b3c5ec44258b96350a210d2270f050e1e2808386881748eca6988d88787182c1e144058f7e1b421f8c3a917450fa600a8fa287bb14142808f648787020429742dba7520b6a1dec7c90aaa1f0a1ddc01520690ee6225844506d50cfe15585f2866f0cdc19f43b7802a470a1d2c0151f950e1e282864086f300547e643778b7e3ab2079c00701e50d7e3bb849286bb148c03086771576125437d842b2b390d0611c8266864752cc41a8a9885e3089404d42db802a3d7a167c33115da116a159c2ab0f19053e9218331029e07ba141c6a127d1094e1af835d00ce1092090c5b70b6a151c0904235802a3ed2118d3a91fcd08be00a91c08457183489a41f9802a3f120e7c60d1f2d052e0d28a58828f457c190909c82631bf41719276823f00941f841198aa6181208ac6b10d66167a067c00504ba003c10f86512606008c27b81190f9e033c1f08e751e8202dc1a88a6b097a18dc0738fcf22be4ba42b2847705b60d0c84e91812612261c3e38011064240fc3ce879f17a6073c0d840cf800a008c08c87cf001e087c32880cf1a1a045416282c12302047c180954318a2333c129915e823f0874675875327021f1c667879f076e335a08ac023000a003c08c87cf09ee0b3a073c25d0ca23e8425e80e18eee1dcc34a40cf9c9e1b3416281190f9e34546868d1b02be1fec1808d1922be31449c08253199d008e3058005001e04c40708651043e18740678d150f9e008c0a586cc819f0014070861d001e04c430586bb019e039c38380238ca2182c27b92ff06a229ac25e8637004606cc2a992df08ee2714359879f0846004408f818f17aa3ec41cd8f8881cf003c002821f0ca2261c366822f03f1038630586bb019e001400781470f9e1c1c10f8d15022a003c002821f01c2039a08ac005045e261a073c23519e608ac60380e707860ee46688cd90ebe0452117c65114d612f42cd92e90eee1a520a5c30507a1051e0a38131000a003c0a5421f9efa26cc4c3414b8582182c0a541f9860a057e1bc8a1f19d1052e32880b714d618dc2a98fdb023f4c0c28089fb011a20f441c888510aa461c8b58f4f2156047c036815e828f00140a380150d76033c00782f0828f001427b800f094204c447686510d661b343e3875313d504c6305800f058a0c8c09881470f9e18741414147800a003c16286bb019e3a8c47b41318646001400782c50c160acc3e7828301c20ed427b82c5094211343e7860b0506039e67981f3045608c410f8c07173630c41bb840b022e10ec46988610296051c06f80e701d2334468481310b3207e426a806d045d0c8e002800f002a1c1c16286bb019e23b447b84bd09c20c3e4618e688567) (ReplayFast.packedGroup 6 0x3f1403081911575084e1098525022e003c016845508263d8c0fc8fd91fae011435393e908be3e12109c117248a07e208bc213022e00b41228255047600548e184650a4a4f1400291ee847702bc1318015042e140cb06823a84c7140c05793c5093e14941f089fa84ab00548f591c10a0602bc9e2822b893e08ac4fd42458426045c122802c849300147f342459fb200547e2806108ca149497c8178842700b424f80751fb600b424f8075042600b2114c1b51d11087e16082a5062a4be2109cf63008a140c24f82dd013a486c47c866682f300147ee4117805a045c3db81f8822f00b408b83c50f6e3f6a08bc02d0f6e105c10981171ece40146c58d87049a127c12f852c822f00b43db84170e0a1a8c24f8b5b11fe2554a3488f9243623ec4e395510c6618e4a2284551af23d8c022817900ee47eca438c8106f61b0c20a811705be1e3cae44213805a1edc24f8fdb2b623e9a053c789057100b601680a71e5508160e08af0814f00b4053829283fb3b0c48e8ed4835b3b0cb388ed48337066c54c40a7805a104c0538113016e06b46e58f4c835b3d3c7838c6b094e254c3188944814f104c01680a682d70b7438286a30a0a2d6ca1a88fb11f2000c44b921b102a0aec0b5809e814f044c7638f4f014e06b476c80af1e0e1da40e1c0e51ea106b67638f4f031f140c48e40a7814e4df47a640a79e9e14940538ed9019602bc78340a7ace23b1a016c0a7005a063c12d8413035a0eec176835904c506b69f08413002a424c00a8e5d008a02dc10b813d04ca436c19d907b22fa46fc0ca8544831f1494016800f0926469c0538413005a124c05b9115015240ac28282e511f2486c9d9845f219d00e601c84f90a36129c18889531186070a0b6d01721fe43048a48505008a03c60c581b7040a5002016c02d0152029a016c0a702da096c1dd8015238600b497f91c0805b005438280b7042e00b48498265027a436c62d833b092e45f44a994bd032a18c42a98a970452455a016c02d092e03c20b6c0a70826087c20d816d0a4a40ac8d491a7058e02dc88a81ad0f7a422409e818f0a0a46a469e86a105ba38945068849108e125c4aa887b2a0e530c332800d08b21ba44ae81b50a4e084a0d6c0b7222a141486793b3108621ac0d691a510ee42244cc95cd22f506b628280b7222a433c9d9884710f6210c44b81b7048a453c9a281fd05ae06b20fec0830a3207f41638e432b96192c25988b5054a191c3ac9336848b4454163852525f200344ae8185048a069c84491ab027a1dac1054245a19e18948bd421f82da390c81591a9008a1c1405b91151cee469410f914f006e0afc12284b3054a4be422c801b03c2099cb3983811b81091681591150a0a433c9d9921b11f20b9210fc273235105b60b6821f1b96412a10fc21f1b9647aa10fd025008a372c3c0916882db129c4a9863109f200e423a8553276205b48268ff1016e402409e821f1ff60cec81081950452409480b4229864259a442d80f6843f4ec47f8813d209a18c425384750aa63e2c42c89492cd105b625389530c6213e401c8475016e087c19d816d226e461c114902522d508a69d890ab032a0efa0b6d0250e0a01140b68e77094e254c27c878122ce19141cc416da04a05b210fc0b709f24ec410f913721560994878421fa04a02dc02284f902da087c13287812181087e02293b10f0241f20b6c0450f0243fa084c1b726ce4eca078c61f16b5029e0848015014e087c91f9192814f042410f80150a4a003c15891c1082604240b6821f0562005405391bf015e085c2808015019b08a404640a7819a0054b2480af05da148c0ef956b0b96480c00c817d048a06cc1d380a6819b0054b2480af042e0bb4291854321b6022c0668839107646fc42a887b048a424c09e80c901e2154c00a82ed0a4611e48e292030c224efa122c03d09963064313421f82da0424209821f002a464c292800f234e146c33b84b3039a230c04889bf0d422b643c286950c6213bc9fb421f82da0424209821f002a044c81a8217011a141400a8525001e4704114cb3d11f617dc8e2421f802a044c81a80450a0a0054292800f2382023441e8949103a471438485db121e46fc304825522ae219492b823d0c621ed440294490c6e45f41cb9093089a28a4579824921b5084e0c2820a82db0424109843b0212084c7ae8413002a3ed428d8525001e3ef422f8677248a12cc7c0848d1f763f042df856d038a1c240b6421388260452092c7091f99045608981f88213042408a91a90a4a02bc88a80cb234e063c00a93c5232504560848413024a46a408a902a83af2cf447d834a822b075c7dc8015022a44542929193031e12cc72192f92356006400680e5030a214421f87af289a33120ebcfb922f644540cb80e52355049620981090249066e9118624824b40ac7dc801523261494092819b2112063c00a9193235231fc86793072c8d066e7218c4f031f00148d54125a3520456b3891a682130454084812482a700547e44125824a07e400a80af042e0d4425e80e714d64dfc8ab917d0aa6424c0a0c08d027a0912092c22f0a4a00548e180cb015e4482084c1150826042425494a1024a0f5c181818e824b02bc5af91eb226a47940a991ec821304940a08b5f2ac2479c0468b3d11f647bc3058108828304942928b5f015e023459e88fb07c2))) (q (ReplayFast.packedGroup 6 0x3bda08ec0271db1046e05480f8822f0a3c7a540f5804e03d47a640f9802a009c04980f50a4a018479d8217019606b207ac015004e3cdc07a8525001e009c7a740f5804e1494232811d00c201ec4cc80930a06009c22a80f5092e5314a61800d008609ec07c837d1db23bdc10f940101920fbc78a40f580c201ec0498503004e115407c93c501ea14ac47d88f9112e486c76c86ab05ba2a344599487036a06dc2dc80031dee0aec0d1811a81eb024c01380f481f3009c78340f598d63c1a030c0271d8e104c016802700f6024c07a812908aa018408b8f071aa63d2c76c8f4d051e3aac77b838f1e9e1c1438e8ead261e3c542dc8185059e1da2030c061012e14940168027012603d40948f071e9a032c9e480f882531194292811d800a3d4207ac09300f6009c0168129092e531407a8ec71e9a3b64922811c81eb14940948497298a003c07a4129825215fc292800f02da3c1c7638f4f0a06062c3b489e70a1201d20c5d4ed00e905b6292800f1e0e3b1c77b8f4f0312070a094cdcf1d8d045e2828116812702dc04941178a023b6a049c027005a045c292800f0125045e01380af01eb3d3c07a8ec681e34eec92e407b80f6009c016841301e2045c00a8f3708be3c1c7a780a91db2062c0948f4b051e07040b68ae91e9905b67a581c11e9e2a344218897257607c478a41299db23d3c00a8f371aa604a47a6857f08b24be42599341036a07840ed800d003605b48fe8f15057e099c47882f3061104a600a8f37025200542438f36831702a476c8f070f7a3d34382818b1e9606460e08a9d2981062e0cf80d5006a005479b8d53010e172ca0a8331036a076c0b68f15057e2344138836b065e0d04240416d8e0a1a8c28180151e6e28e44a192f900864b7208bc0f100f6009c20980151e6e117c7638f231e0e3d3c10c8f5081e301ec013816d1dee3c8c1cd8f07022e14940548ed90a0a06dc0c58f4f001e3d34078800300020f1a0c5c6ab05ba2a34421886b112e05be86c816e82db009c03d811702da3c8c7838ef71d8e09447a5416d80f61494062807b004e00b4292816d001e3b1c7a68293132a014a0b6c521022e00547918ef71d8e3cdc7a7808b00c20e6c710964f106a001c1698e10822f3c8c783818b1ded01ee05b807b004e00b4049cec700aa3d3203dc0b70a4a009c016846500f6024c2928027015e003c7a780f592123b6203dc02700f602bc292800f01ea005463f8f3c81eb140c00a8c7f03f9024e0028ecc80f7009c77b80271d8e009c31680af00f6022c41a8f4b13223b6203dc0271dee00b40138093092e005405781f300f6045c7618ed51e3e3ba422280f51e21045e016807b004e149404980af001e07cc08b8ecb1dba3c9477880f5043e3c6208bc0271d8e009c08b8129843e3c5208bc02703363c8a03dc0270a4a0054057800f00f63b0c76a89091e79024e05780751d8d01fe0e2888680f7104c28c8407189d01e63bb871f0e561dcc331869680ef18341c84049843604a2013c1170152009a023c4130651009e00a8525004e003c08b802d093e11542098047206a412c02490490a02117c7fd904f0b7e1c2430585288093011c00a8dc4808f005424f8413008a012405b80770a0a0054292800f093e011c89a91c1215204f49da94b11cd643bc3048228808f127c03c8047248a005472b8e5b04be56cc8e24049808a005424f8413009202dc03bc077012601ec73d8329237d01ee022809308260ca410b40778a0a127c292800f008a01ec31d8047062e5542024c0150a4a003cadf8077082602dc01a8049057e01e400a82a500fe491486d407f808a141424f84552766210c410846d0c6209ac11c807e80f3491410b404980ee02dc00a849f00920b0c0d38079008e116c8ab4079a9b243fa03bc505093e50540da884123f604d442193ed05dd0126024816d008f141424f863b2476011c46c88dd243623f41204049808a141424f845521fe01e485e4027804e045c01680772092012482584650a4a00148274049893e413405b90090912288c47d882108d61d3447e883111fe255447c8da11b3a00540c884550e0a18cc913818d0b76258c49889031272084c024866d0cba413a109d34b0ab501de016849f004e011408b80b700ee084c03d84fb058e09cc04994cb268a22d4477875f05ae1acc3e34093a1fe39ec8b3407ba26a39ec8f24077a26e39ec8f34027805a045c00a80b700f601dc0139035043e412a013c083012613ec9a288b50ca6393c16b875f06fe009a049c2a5057e005424f91eb23824be457d863108da113c46c407780ee413482583f5058e005481a849f050901de00a85d30322127c11590ff22d6455c259857f22da1c1ca22809300ee33ec3a6813d284108ae02285d30322127c22a8273226e47bc308949d1c360ebc25190aa80f7064403d824d057e0a94115823b209a1c140498631203d08ee15282bf093e084c97c8afb0c62120caa84213808a370a03dc49f042601ec8264213893e08ec8b58e1d1c32084a11dc49f2b623a74750848304d908ae00a849f238640d472b8e5b0427097c5ad41918a0a140c8264117805a045c0c8849f0a4a003c03a87b7015e084c115850123c9084e3db8525001e127c03a8015089647020c8c1170426064400a82ed015e3f14030867706ba29d437d83352c6d064600a852305da) (q (ReplayFast.packedGroup 6 0x2cf447d80cd01020174520883b10f620d490d8193004e01ec9e98099076a000c28294ff275203b430681c126ba356ca3e820d009e47ac74a8e99027e0b84072924881db064c00191f101ca47ca04cc027015600540019185032e022c59e88fb013240e49e980cda752414409c94c08133000c8c2802700f6026415793a918c242cc10c90b48133009c9e993a90a0a065c0458835243653fc41d887b107a22140018069019a0c84076860d03ee07044e78eb11d660262076c00323e208648f940cd804e000c07c81f722e90266a3e957b129a523a040c05d004e02ac001904b004e02cc013800302a64f4c7ef860d0006009c02d93c91fc64f4c7ef84b50a0a04dc0408fe480f7000c117405d804e0134055800300ba01d424b80a5201a085c282805b27a64f2489d914105ba450c03bc0270e0e0f0a030c32101ee03bc233812680bb009c0598003004e02f47cd404d8006024c8d34003809a026403d8055004e02ac001806105560eec9d493d318c20e1c02e80770bae3fca03bc19300ee4c3a030c115004e4ea403d80ab27a60e1c0268099002a000c1578c6101da018431d80cd20b503b6026809900f6000c01380690e0a1c741e080ed0b2904560268099002a01ec01380ab0006404c31d903d019b023459e88fb107a252438494cd0bed0266013804d00f6015410b805b0156000c9e993c9201e0e1c382808d167a23ec03b852e80f7009c055807b004e4f4c0498003009a05b4052900303ae023203dc003002a024c01380ab204d000e00180270132016cb1c802701324ea4001805b009a0334029849726ca04d4282811500f624240468b3d11f617dc08e81c10c1a356c85b411d921247d208ac0272752016c02a89090239000e013809900b601342828069019a0abc9d48115024a1c74046863b1d3a20d441d8b3d243621ec47d94ff0bee4f4cad4812923ea3ad485b81c120d6064c0014129809a015423d4125822a009c04c804d2752141403d808d167a23ec2fb91770292537a08ac0270132013406693a900aa016c08a871d023b44f42ed9144822b009c9d48462819b009c04c804d0a0a024c06693a9022a023459e88fb0bee0474a6f91b2823b024c30691ae822b04542ed8093014a447208ac093004e02f488b40cd804e4f4c04cc04d02d6015406640618132406a026c0270166009c08a80ab025205fc0c580611ec6009c018860d05020abc1ee845500d2070400a811d076a0814263812500b64ea40ac82b318c23a746c581351ef61a9c2688f891fce1c242fb8e7711f623e4480804d009e4b140c6921b10fa16ec04f820f05a60b644a68439076254741a793cf117e245c1d1899b0aee311c2c88c44824b00546bb8fcb024a0704306802705020abc73b94c10086240451f887d026a05540b1820f113e06462178e12823b009c102811d0e1208c408e870906f1047600a81c10c1a009c73b94c100862404b1c8a3f10fa04d4105811d27523ec40ca8f7a80c305fc0c58027022a02ac03480611eb6066c31d860d1289018608a8027015605fc0d681910c7604a41ee81c3275201847f341c3822a009c055817f035a064431d8129002a0f740308fcc835b062c102817e83370b6c0e54191804e0fa49d48fa8831704a47eb417f8252009c05583dd02fe029410b8f59275212dc7ce8705039e3e7c040c52f05ba020203fc5bf00fd05fe01380bd1f31045609480931f76024c0528f910c1a009c0558f5d022a07049d48ae91f7d05b604985010a0a40b2094c027016604a20b5c09304b504a601393d303f104767d681951ee1046e052802727a6085a08bc0431b990456049823481f34f4c8b7409381f2009c9d4809281f3005404980f90a4a003c8e040f9804e024c9d4802701560eec01380932752029408a80cd802a14140668216800751f4106800301f1045601380b3004e149413e81150127009c055809307760edc08b8093002a470401380b32ce23f1208bd303004d03d62248b808127009c055807b070e029407a80932012247489b4093804e4c0c03d80a5012647ac01380ab209647940e08dd926da45a207ac0270166029404993031fb1029605e80268127009c07a80931bb245aa049c07b01ea479c89b8093209a07043068ea1004e02cc7ed8e9d070e016c2558069011a20d441d921b10f653fc9ae947d055e000c5338135014a083c31880f9929a484207ac0f5004e12ac02d82af14ce1e5c05240f58e0a009c059807b01263f5c7cb81911ec5029602d84ab146d024e055802680f74f4c013402d8c0a47e49734027804e00b2030c7090bee23ec4e38864804f009c07a806101263c1c07c8f4b002a3cdc03d8f4f022e125c4c28043014a3d4208bc07b004e3d3c03080931e0e03e47a580151e6e071c73d40f9804e005479b807b1bf90186013806101523b62030c02700c20a4a03bc39100ee184482a407b81ea0054049807b004e03e409481a302363cdc78382dd02d6125c08e81171e96537c0e08a9c823b140ca8394c30cca04749dd8e0c82d70b7438286a308aa5374640943511f623e42dc8003112e486c15d8a8d072e06d40bf411d8032010c9b587ae8237046c08e412981ea046c049802708aa047409484971e0e3bdc0b5811706ee3d2a0b5c0151e6e140ca8392f90cca010ca00884912aa0b7470641298236047407a802702d6) (ReplayFast.packedGroup 6 0x117c90d921926c243b21a5c34102fe0d1605d8fd68687363c2714341808e0d0402289cf1d16025c02a8075063642f424d845f22410d06023817f01860cd605d83351f0a16843a1433586363e5c22f853b05b7126c7e2417f82920b6c02a817e85b705240bf822f816e070a0bfc18f008e0c6c034817f092e126c049851b0cee51ac0e688c301220d4c4df861d02ca1adc35a8ad90f0a05a434a417f8a760472023c17f1e56011c0bf8f4c8453130c0bc404782fe011c79b8229066a0b6c0bf8eed045e291a12fc97509ae097c3c1422f948220d404b822f00e90cd616d817f008e3cdc028850b00aa0cd47778ee303821da4193433580aa0144194cf07139e3d2a172c4f512e900a60648187036e00a216dc22902fe09be05d8ec684bf185428b94d3045f125c0bc422980ee05fe0bf80c102d505fe060817e82f3185428b8b3b09ae13640bc417f829205fc02381bf012e01d402a811d092e024c520883524364f640da922105a601444e780550112063c17284130a3e0abc2e581f1036610940be899708fe0fca0f8c5cb06b20abc1708019004a0fcc50093a50746110c1fe417f81820ca20bcc0510a16486c47193d9244206d4169826e80ff063c88780ee809b03240c383aa808f4ea479593a91e9a4ea416d804d00aa146c02384ad1186023441a921b2a3e491415c804305623d2a026c04d0176011a026d3a91d8d011e02393a9027e0134117822902f207c492282b902fe03b4287807e84a3094412f432f80ee0ca605981c28487003c28b824286431ed40cd431789e2362218ac7251cd9093625d851709e214dc33b824c8623045c99d948c8617534c2748d8e84c7136403e8fc508da142c46c882111c6098c998834c8603136409842f78e4a4b4a06cc0d908210bd6287921b1236027c2f582d30f9a0a4a179c6af001e145ca3784f3058a3124146825b0eb64f92171c7db09b2145c29982e3073d0bc60c480ee8237046c9ac816c84cb145c257862881f305fc0a9826501f103fe35b80fe85df132453842e7a752024a172c0ef26b2024a170c17d03060bd41ef4251836e094216fc04504910b6e18d8d3e85b353a4773429781260a5c0c742d783260522167cf3926b23be2163c2c5080908b61528653116a393c16b8afb264208b44f18dc085774d9c8fd416182c203da107c8d908d506660cc820e82630d6409842b9a48a0e3a159c1a1059d0ac628782f0849b129412642a3a48a1162067c5d3019d0a36274849c84ab0954146425b84b650ca08fc5cd298d007e00f811e8527286c007428f8162003a142c701001d0a061e4800e84fb096c22e427b86b20dca0b4c91f02d100ce27b803283c714840f1427586b60bda139c4230f8509b69848f0684d720ac45642698d96312496f4263908623946c042498a22092212fc225031506660f8805502f101860cc807514be4d0c030425b89e6003a12ac517001d002e266800a84a3070407c424d8a2612445ab800d2991092616e922d2575051e0e08146848b12ec32887d0828f06dc7c340f3864203cc12c40038006051a120c00317dd08ee00183cc846b000c50a4231800655ca117c0031a8d08ae00191de8453000c6a5421f80063a0210dc0031ce908660019180842f000c7374213800644ba107c0031d8908360018f94840b000c7c141fd80063f520fcc0031d0907de0018e7c83e3000c7a241d7800646e20e7c00323b1072e00191e0838f000c89641c5800642820e1c0031f9d06fe00191d2835b000c738419b8006475a0c7c00323a1063600191dc8317000c895417f80063d0a0bcc0031e5105b6001919082d7000c8cd4163800646720acc003222505560018e3a82a7000c84f41498006427209fc0031dd504e60018f72826f000c83741298006476a093c00323a904960019130823b000c894411b8006433208bc00320c5045600190e681f3000c87240ef8006438a076c0031de9039600191b6819b000c84840a580063cd204cc00322a9024e00191b48103000c72a407b800646f203bc0031e8101760018f4880b7000c782404f80064582026c0031e25009e001915e8047000c81f40158d46144416e839b186e0272001c027015600542e9804d00061494011904e802b0134824802727a6005481a804d8a4a024c001805d00f6001402d800f009e3a7402680150d76009c03b870b12b60abc75a91cf23ea31840e090b71482064c4e78d5b027e20d441d951d243621eca3e8409041901ee02780150a4a000c007802727a6470a03bc5250006003c0df405d809a005428285250006003c013804f00b6470c9e991e70c1a4c3c1578c6104d1016e0278027000602cc292800f01260e949e98248809f141448e8027000602cc2928093009e4f4c0bc404f804e02cc0fc404d809a0294013821700b61494001800f0126063c97c80052289013608d80a5004e000c0598525012600147cf4003804e013c02e804d0156000c1518081119601dc81c93a918c215cc7fa819301ca416203bc027009a02ac0408075092e013c15180030a0a026403d93a927a6318485990af05ba01dc85a409980ba02040278027013201ec9d493d301d90266013860d0382273c08b8d5a809f020401380ab000601ec027809916963fd204cc02700f6000c28282af2752318448e90b2809f009c02e808100f64f4c05580031482)))) (q (q (ReplayFast.packedGroup 6 0x30c1178029805203a40b58029809e05e401440df89fa04bc20e404782b600ec153926307ee519a01ac15b005e0a74a3387890ece595a014c04f008e00a401a80bb037d00d601a80010176047492280bb012602ec2e980df012b126c28580ef036e34cc4528e6b1086211431c813b1042044201ac001248a172c9cf941503b6078406a819f01760c6c28f821b012600d424d80ff075900a602380bb005100d601a82c3289a025444f8300808f070c02780470c2a098a097c5692a021f2432b411188d624442af40b98eb60ef2038c41d0ad21e14038810c809f013c149804f0172003c28b86af28de011426182810c120c6c201807d025e42f47cc8f930b7e143c11282b10936211c0888921079504be0a3812f03fe3f1a097c147012e07a42879233108a239c09781af08820b6c5cf412f858a096c1218665069a3f1203ec00f098613cc28b86af28de021c20885cd0b9e0a34135882b0ce20c0c1b6404f80fa013c05d811c809f01f405c8001009e04ba0d3c17f051904be05d818f017608640229233108621144358821106204bc0d395cd0229069e02280bb043248cc4218821108a20c4097889710d6070411d965b01dd04be18d80bb006a067c06a845f025d013e000820f034e00d403480bb05860c6c0e781f7012a134c26c840301ca114c6c788d924760d1c027420f800248cc4228831108620840d38035008a02ec161831b012a134c26c946f0806083c0df9233108a239c0e0850f008a115410b809301de126c509834d114a4fa4a70856f04ee08ca107c1a7006a0354097c2fb157d01f67cb80b900fa04bc7eb41ff8936142c8fd88a529162114318828911ce0d2c34c412f825e1104919884303823f647d781ff1f0904be0e1831b0986117c919884511ce07042878fc5093622941a6927b29c101f67cb8fd700fa02e491988430a1e11547ec95eb1f0901f67eb8097000201f40d0825709d22f6419881ef15da0da40978337083e2b6203ec1c30a2e51bc04b8001017248cc42181c10a1e068412b84551fb24b142dc82b905663f1403e88a482ff19c4a7440b981720cba023c20f065d00a60598076800300040bc80468003011c007817f0452422412f80890452214488a80010452011c8d2813d008a14ec014898e84bf08a47dc8293008d08a602381790636011c357800f0a2e51bc201800104be08a404b835e84bf08a402382931ee908a60008229008e003c0bf86af001e145ca37831b0806097c890825f008a273c8df425f812e0e72114c047001e08a40bfc61b02fd08a612f8001008e08a485e80c9052642f47cc85a10ef908a612f8001008e003c09e822904de011c1408609000204f4022800f01763f5c2d0898e84bf097c000827d008d0a4e05d800e84fb003c19a913284bf011c00780bb04bd09be24b84ad0a7646fa12fc047000204f411486af001e13cc28b8087082217342e7804506360bcc4e28fd7131e1bdc7e24229801e145c35783428003000477680470182003a0bcce09001d000600080470186003a014c609092e0a02000c047001e13cc0008615167607b42628f37001e13cc59d84c504fa145c3578229106a3c1c77b8029148216e41fc8ec68003011c007817904de097c140860900020a4c9d49120852702240238193148220d414993a9237d0a4e90d8609001e13cc28b86af03824fcc17a82d30b720a4c2088087156e2702000c3290002003c27985170d5e3c1c7a58a410382589441a8ef705ea021c150426f82f2011c028800f01820ca212fc4c5095a3cda107c0c11d8d05fe261828082f3011c00780b9818209ba023c0470172083a023c0b9008e05fc0b5924509861eec045883502f2464a023c0b9008e083e061816a808f011c0bf80b90f76022c0ddc83524364694919911482ff02e40b580e981763ee205cc37306a205fc0238097017249144ba909709ea126c03a8f7881730d441b9817f008e0dc405c8fd90c3256fc24d825f068206ec074820e86db0db439d437186e60d440bf804706f20ddc04b924506e201d21bcc37305ca0d421bbcf9b027a185492283411f910dce0bf90a906a2011c0bf80bb06e6030c02291e5139e44d21b9c17f1fb10d460bf81be861738e403a845f0bd106ee28f849b061505fe0dd817f008e025c1a8924506bf01d424d909286a305fc1af81bb008e185428f924512ea130c27a8d671ee2126c11480ff0682236409a923b08d60d447b6435f837605221a8c55323f210f20ddc351008e06ec0bf8055012e01d430a85310636126c4ba82e309ae491428f80452242471409e8a41107a20d441c883b1292486c90c883110f64d8403790db05120d6c1ae8631069d0d76261869f03921a621adc1db119d0d4602381bb02fe491404b82fb00e90d3e0c986a725461b1440085ee84c7130c4ba92450a3e3f146bd849b045203fc1a0826311b204d48fc846b0aa610f20ddc17f008e0d3c06182e50ba61b5c7cb924503763f121a7c17f0ba6011c36b81c3248a024c0dd8207816e04720ddc49b0a1604f46db8e6b105e20b40dd88212436238c236846b2442284c1a68633040d0d0628f849b295e0c2c416417f8682429c023817f068236f404b805500ea41c424d8eab2126117c832417f82fe0d0405d8f74869719941a64341808e0d2c1a08e91008a025c02a80752266126c52091bf106a) (q (ReplayFast.packedGroup 6 0xbc01480010006254406080792266143c000800312a200a401780c10972145c278804d00f209740c28dfb1e0e02340f5883505a6486c01989a5002206d402d40798ed2064c022906b214d011e22b9408805f00bc001800104ba03040148951226641c47838e8b217a011c03e9134808f00bc01480030002030425c85171e0e44cc4a890711d1642f42878dfb09e20974113808b036a20d490d932b05a600cc0088b370c8a195487f93712cc10046043801101b6011c23a405b82fa05ec2748ae08067021c25c85171bf613c43e885610aca2b64208817f0df900be00180290066000427884b90a2e14dc30480c112a200bc87690a71e9606dc09e82ef021100ce043800109e212e428b825d00b601e403f8e930066479203fd201246501e6043825d018213c428b8d5300663d3202dc00109e212e428b85370182254401790a723d23d2c520813d008a20f441c883b129220c443d806f05120d3c318805a805f000406089510a1e07041138eed139e01441268f36805300a4017800280671abc99680330b9a173c13487d0805f02ec7cb40298002000c4a88029005e013605d85a0805f000c0008951018202ec0178fd68053000c1a281c10a1e025c014818504ae00040018951097213c428b80c1017614dc7ba8d7f1d8e04f48fd80451086211444b883100de01e40268b6700fe3f643578032809b021c026407f9afe0614008803f1f4e08f4a2483971682060203cc2890972016e3e8859b0d3d00e60d38410805300040018087097213c428b802900723f5c7498e91297a254c026c561008f159456c8b41082100e60008951017600be0e0850f1eea3f74763860f027a0aea014c0c1000704740c78003005201e403b4029800600a4178824b01dd00a60008029259e135c2b38a2b097e056c001803d012e03541f1814f021a06140569263008648049ae4029823a063c0018029005e01e409f402f8382143c0c9822700ed00a608e80030292063c4e7805105cd000e000800327c2070a001c32f038604740008069000603e41ed884310d601fc0a44003800200a419d82190002129ca5e8553029206b40c7813d032a00e4919800302c100a608e802900020cec10c8149031e0a5c09e88430a76214c43f8497297a254c2a98631152e03cc01340298292024c0c7804d01dd000600080c302d600bc9228001018600a4023804500d2003c22a8001005e146c04b80550826087c0e786770616024408a8283137d011e00780010052022405e8198800300bc9228029005e016c023808f000238fc033408f82b2058c03cd33b2465011e0238f2b00b7016c01780010636019e28d84ad1186547c33b92d10122006400681cd05d626fc53e8ad91b0a09943c285910d2a1d8c086405b808e025cb298028808f4ea40174035832e36d2017c3a1005e003c26184f32296186c28b8e090d5e00a40008097018201f401a8b13008e0fac8c98f2b0a16089a023cb13011620d441d887b008e486c0288d8f05620b3c7844035801e130c279914b0c361abc28b946f1c120b1c162828504b609ac12185630d0a1a0412a80710b66228c087402f805e030c2098097000200bc01a805b12ea0b8c26c84d70c2a282429895cb0986145c014807100ce034c2c088cf0bfa41842d781b5025a1f5c3c285530e761f0c33886fd07660bf417c82ff0d3218c43bf81050202318c1fd8b13067a357c8bc407182a205749b9889f24fd019e4ba82e309b2185429884c30a2e079c8fe89d706ba1f5c02c961502d1016e28b861512ea135c1ad80d505c613645048531098603048fe835d0172016434e86790ce24dcc033816918661f5c1a4803b08a2275c0bb810680b31e243408d3a80af227c0984047a2fa47148df80fb224100d601780c3006a03040148f2b0376023201ac02f0052030404b8075018600d424d808d106a46fc90d9233224100d67a58f07081e3cda017c029012e016c0b58029012e01d40008089008e125c01a80c52b96104c017815b055e0fcc03c805709fa016403881ae80b34cfc08393812cad015e15795a900ae01e40ad80f500b2023c44f4059ab52015c02c807902b60fcc017827b021a15a413a8c532cad00d6014809700ea04ec07f8029012e01d424b804708260224000802f02b60abc92f95a900f2006c0218057013608640888231011620d490d809d05a60f843e4861d006a04849c082d106ea0fc4184409b8086025c03a849702b60fcc017841301ea4cec04e809b05a606d412883090342041c1ec88d4808f00a404b804700b702f40b580550bd201d2023c41300520224000812f2b96011c0ac815501be046a023c12f054a104c0148001012e01d424b896d01d2086402385e9011a20f441a881d05f6486401480012b96104c044805b0206037c0764047854a25b4ae5851f23f2056cb1c83f300ae399c39d8ad90fae1bfc17582f9008d04be0148001025e05640b1840f02d904be04b8075025e04ee229813b008a126c83584008277016c20780a4825f025c1528075092e25b4074821901fe47e401d841302b658e492f83f30036010c73381110462022c193883d106a06d4464921b2cc202741cb899705a61bec30e81210d020cfc18e83cf064206fa088c08904a208d419340ff812e142c11040e9854a022415e94f1003658e4062404f830a154c6af40298052) (ReplayFast.packedGroup 6 0x27605d807680e7027405d8072813b01cc04e811d016601dc919884912aa00c4001812705ba02940cd409d816e01ce04e80730062000c0008fdb01421c0c7ee40a180023b1c050803100063f6c28780bf05ba497205fc001000608fc7ed40a18002255c425923301863e5a039c031000600047ed86a30a1e02fc7cb8fdd0382183c38187cf00e63f14a7c80d70cca15b42f64073800200c40018fdb1fba02fc7cb87cf0e06070402882dd014100c603980bb00023f6403980c30062000c0008fdb1f2e03147eb81c126d903167048073813a00c40398843112e000c95d812680e702cc03b8003159e049a018c03101a206fc039809d8002070a039c07304322664062407380020cbc05b8003024e0b742888045013a210c44b886b268a061408e80c50f7a03bc0db8072818b025c0019345059a020c116407387360b74355816e8063034405d803080b7211447380510a16126c2428a130cca15b44218845104220c49a68073026a0312018c0011fb20b0400180011fb6194c704803100b622b445a8e4f1fae3b1c30486b324823f7411b84331f090346013800101763e9a062c5af0512154c0a68698815b130c28a86151676135c0568a830afe4aac02392e10bfa07843ef89370e624b5a056c5810246233a02dc4c300b5029635180ac809325ec2bf80bd03ce01244d5405990860b742888acb00b1027e09e93ad2a25016635582dd0a22210c4a7809d279a027c02180a5036a14642bf84952c9a016205ec519118659ca05cc4cf0b72371c37740a18a2203c4050409b895a541a02cc5190529011e04d84d712e9000648480030172016405e80470a2a000414880c509860c3c4ba84d72386026e26186150a2a15fc4f688930135031618d8e4a817302f40238059052202e404b839d235102e605e8f4e813715fc9a0967326e65802027c107009e0432018c653055613140188afb1c6222b497b86b10da901f60d08bd9066222640f7836707cd00ce2b18032808f2424023405d8c86026a023c047000601148f3805d20d644da02ec0c3024d00068558909017a011c001805d027a01145208839106201bc0c98835243648649b0807d000212b428980b90afe1854a61806300ca031406880d309ae13c42fe842b01aa1e246ff87de81ab12b414492e10d3e154c3188d5f2351034e30a81ec81a3185474490f0818b01f4001805d000212b40c98511044e06d459d84d713d902e6001805d148220d490d8acf0006479c0018045139e017204dc08705b1017602e8909226d0006001805d000244dc000809b00d20174136409b800202f402e8f0680032424000809b00a2000c4e791e68137000c8e1400180fa0a4405c809b000246a204dc09b0172464a05ec0c100f902e605c8b47148220d490d8465000201f40608534817311940008909238502b638192a081370b74130409188ce0c9407b408f800e20e446e883d110a4ebc237407f897a138426c939b08ea1e8415a407d8006242409340798ac23af202ec9090186016202dc4f3285e194c97a40598006049a023c0031e9d00d611580a303ad00be1118212803f062c09480d101c9000e0008003003e00b630d8316803f003c0df80030002007c01685670c2e055c2ae803d16f212f40538c190b5e160402d402d80f200bc04b80010006007c02c8035011209040d8802d248a02f403b8149004e024c0228046805b491425e8219017a185c28f800f007e181432c847709b6135c541825303aa080401682710fae17f43e483210b1616245f48b8b17fa2ec41b7806d00b901660008003003e185c02c803d0ace572c0ab81a5029615745bc810b066e034c1968ad900b7159c01e815716f2185c2ae95cb0a3e4dec31b84d7254a08043eb838880b300bc001801f017a0164922807900ee011401a8149004e024c27580478192011a02cc0970002000c00f80bd007e185c28f84bd248a181432c847709b6135c541825303aa080401682710fae17f42c585890d3619e41dc832b06d5007e0c7801f005e086401a832301dd007e000800300b6052c00c80d30ace00f40ab8b79097a4dec31b88d709a6136400f85b30ee6016203cc03501dd016e01a802f000602f403c805b01dd01e60a98311027d016e017873d031d00d60008003006a147c30b81d30b9651441ad8029150e180c2bd80578fae013612e84bd254a01340e48936809b09748fe92a5231d00d600084bd001e06fc000825d0226000c01a80bd00ee03fc022802f0126009c22b808d107a20d440e921b27b206d411e9227102616a4a2440358006000401f825d155a181432c82a523f234dc2b284770d321a7c97394e91832134c33c87890b46162401a84ed05aa526c38b804d075205dc0998dfe809b53a44fe80572cc100d60ce844d057a0e9c41483fe806715f408f402f838602dc00140298b962e4a008c33b0385000e008800100060a4408e401180520044001802f00020a44178825d067a044c049402f80020a440db80ee80530044000800305220974014821b011a20f441a88c9243600cc0da93d9005d00ce10c800f037e0224212819b072e00d2014c003002202240008291012e00a4062402f8572024a014c0110002000c148800f04ba4f4c25f83e3012606fc16b850b0d4e25fc19e82d3036a07c2008c00100060a44000800304ba070c10d907a8007))) (q (ReplayFast.packedGroup 6 0x5cca1889b30f32480c1b18353001e1f0c00681650f921d743af80e28097006c0cd40498002168c0558597023e0e4c00d802d0826148c01c81650f0a2b6402386ff0fb201c2005c0010016073a023c0010e762b64338929a808b071406680438cea000a01cc00106ae0d8c0ec8992806f00040ec958a806b00045c289928067024c0004031800204740658126805b000404080a3061a07e2013c0350001008e07088f4803702c400040158002077c2e581830a422a1c143829f05c20eb2008c0850003008c00d8001002200c400a80730176020c4a8803700060e74031804700ce016435180490a1a144c06184c308aa20f441a89491c5e22cc04a85b900fa0194746805a8037004400a8951006e00c4039809f09e63824041804901860144001839d00c62304016860900b2016c28687cf0036193c01188351236573c04a803326720172011c09f011a020a00dc09f0106382c00a80730062027c041801112a200dc001839d00c600b402c84f30d563824024805b0f9e143428980c300a2130c22a8e2f116602542dc8087006601f40fd841100ca4ce421b87850ad21a7c183801a8023004400a8291002200dc01380230105009e008809b000602f40288069168e4914031402385ca0052008c011004601a402480270006005405d80c308be020c02d8051012a183c09e8ea6805b1abc201402780c6009c01b8003002a0e7405d80828023009c0118049006e027c0418015000601a402c8031005a13cc01c8045073a018c28984ad013a07b402d80510c1204f40c98a41002220e441d809500ea0184418887b010e019410881fb085e012c0378043091e09fc2be858f0ce6312405f81f4809720e442a8835008a1154145806b049e0244047403980b6027c041800300b200e41ce806280730054279809d03da0144304813d03262904008883b012a21ec108843708660192016c06900020154028813d0326290441e883b1292255443d802d008a0a9402d860f2d260294108806505a60642016c6a30c760352013c049002a008c01680b900d2018c126801500c6144c028800300b2027c09e808300b6009c0628000804f014430787cf0326143401380770d461c0c520883d1076255443d80a50dce08441058279081210e40de88b1127a19b4951402d80460054068804b00d200b402885610aca00c456c80150a2e154c278800310d20254043803880970344025809f0105012e00a80c3002a12e4278804b08ee035c028863100d2016400081930d46034a06bc01509e212e4554804b8aa600fc0018059008a012c03480510282019406b80e70001035e0c9813d02821a8c04688391062215403780f705160c94069c0d31475034600a84f101a2016425c8473297a18c40418a6b00021a8c046883d1292035636080d38e06016a068c06901a200b400a40d1802a13c425c8473297a020c31880030ca2014409e805b0002023441e883b129221ec1a740c98b821e0a04dc015052201cc30a8515000602ec04184c312ea026c26b8a83073a018c023857f25564be42fe842b26c61e2497081450fbd0316122865109862b242cd869f0d2a0c0c3bb88f681834dcc02740bf8846226a04dc09b194902f605780b98186005205bc21d033502d620c83d5028502ce0ae947e815b141c210407384ba0c6c05880728127049c0518092814302a404fc0bb0029027630d81ec813713c401b4081aaca020204bd23f0199002600484cd02e10006000904a812b00047fd408380023d8a03bc0011b4101ce0008d9480d300047f8406580024082031c0012069016e000904e80b30004826405180024022024c001209101160009016806f000481540318002368a013c0011b39008e0008d9e804300140c6401b99da33842338ce2802f005c10684eb026d005e00b8205030e04e200bc4eb0312045a00ac001004500463e7850d0c1e1562005c18b019604a2001c001000602ac06080228007000476c80b100ed000600180010016049c05d8fda8017000400580111f8a00040398fd70006070c06184ad2986005c006857f0c2a14546bf8d7b012e329414884d7255617f421580bd00921e240564011800200547d380111d8e070c0398fd70c2a145401884c3194a0a4426b8fb90936102a00ac00105ba004476381c300e63f5c30a851500621a8c28884c3166e3ee456584551086212402d88b712aa3f1404d857f0cca02e2008c0010182070a005c0bb0022002c000832f002a0b7c01340158432006c049902502d6008424d805100e6063c01886a305ba00549e680ef108621142e5889710620adc6db8397273e0522010c001065d006e15f8037010600c4039818f27a601dc10c86bb03360c843e48703086e0a9497c84b30036099c62a8cf11a0601b40108b90802302ec103400b8176081c000800b00d202d4197400b813a025c0f9800b0632068c28880730002011405d818f0436004416185cb02d60b7402c8249159620840138845006e20c404a849b01264be4151801b00ca018c0f08338812b12c46db81488017002c05d80ee80170284059809d059200dc0398031008a07444218845106202ec0c7800b09f205ac22a82a5013e052404a94f1088e024a04fc8530192061ca05809e801721ac4298045059200dc0db88792a1205240c280c9013e22bc11c800a816702ec01340a185be) (q (ReplayFast.packedGroup 6 0x42f400d8089011a1a9c41a8e73080248fc01140038036009400d8003001e004c09340038006006c0df40038002005c00f81890036022c41a9219000600540dc85bf00120074003923f015a0262003c01f0312022c41a9219002a1ee4b1280070372443c41d887b107a221400d801902d600f42b3800d003e006c31b863104b20c74010401d8002007c0c4808b106a486400b80150372002488785bf003648fc05680cc802b006c006818e8007005c006801b002a00740b5866900050076000801f008648fc07240038006007c0c4808b107221540a981191f65005600b8003003e0624045883b10f6003400d81b9002a006c00b801d02d600fc00f81b90312022c41d887b106a486441e881d001a159cb2d8219066600861f08364803b007cb1280c70312022c41a9219221e06e400d8043003a025c000401d800200ec00f80430102022c41a9219107a20741768413054a0a6cb2d82190666552c70986310886030200cc01f00a6000c045883b10f620f4442863b1eee0964908875100da2064104860f10b9005e00f801b0112008a009c0010036007c044800b0dae032c00c80130022005c08a401180020044253800b053215f45af851d003600c420984f7042a194406c86ca802f000400f801900262d7c044801b0196005c0e740138002006c00f80890196002c009801d039e005c08a401d8036004c010801b003a009600580ee803b007c00bc6ab002d006600d86d70065005e0c480c8802700049e2801b00660036000801b005a104c1768027001a007494d867903c50036000801b082600b4013801305da0a3c00681e3053e017c14d8a010cf2009400b935b05ee0c7a00bc00105da006c0168413004e00340f18679053e1ad435b801302d60a3c00f800b0e761e1434e8697092e18c4029854b0d15003600086b50d6e13a426c801b082600b4013801305da1484005836306c21f6cac981e5003200344b58607134215ec2c685870b1e1cec014869f06060c1c21695d1002e09ec086401782d6007c044800b002e06ac0cd8bdb02ea20245e24029802205ac0168413003e02240058631017e1d8c0278017035600a40cd40138002004cac9801d001a3062009c00105da14840f1829f13260d9c02f8a010262004c60c4027803600b4209835706a61e241568027005612f434e89370ce200d2015c0270aa6006c00f816b2a4a00da013c001055a0bb401583090f120d541ab93c5003600b4209828f003e0224001802702d6023441c883111ba00dc24b805308da071c0eb863127fa52bc022813501660e5413d82d0806f000400f801b02d6023441c88dd0f120d4c1ab93c5082600b400189370c620bec236402780021e241a983570a4212f449b8655006e009c60c915915b100de00084bd0f120d4c1ab82ed00161f5c02695cb26b6006409585f5240500ae00082ad0f120d4c1ab801b082600b42908449071600ac25e869d126e19c432a8035014e16cc2bd85f115b2009a01ac00125ce11c4230402b8036112400f8089060a002c11a835307160ab4001816b0056154c0d783ed2a2d00ae000801b082600b4182844906a60e2c1c0803502d6007c044800b046a0ab43c4835506ae4f141478f21048e00ac00c800d021a06cc0228b89177a03ac5da402b8002006c00f8089051e002c11a8219005a104c17685212406555c01386b7005600dc56c87c52b9606a41654037803e02240058725006e0372015c0010022007c044800b015600ac0208037835e042a01ac001055a1e24176852105520e3457b935b24062b64aab802680530f945ff81671805007e00080b1003d009e00082ed0dfd007e05081c2802b0f840a492250239002e00080af0022000400d800b0a42077c2e593c5003e003c17680a9240655ac00c817d004e05ac27e8427016a00d400a87db00520e8c30387c90b1e07d201ac01b008d009e00081df05da480c00684130b961484543803900f201fc37f801d00ad007e000800b278a009a005c01b0c3a028400f80350016033c0cd40358036007c025403181fa000200fc0010142007c00d83e10c3a104c291800f05da0d6401c820300621bec37f867909b200dc1828034808f01ec0e5804303f900de0008413170a0dac22184192ae217ea01ac01b06a611241c087c90432050c1ba40318002006c1768359240a26dc189803508920e0410c830506e9009e00d8032804700c40df401f8036009c0c7400b8002006c0c68413003e002c8ff84b32942160c002867b0ca200dc01140278002006c016861d0826009c91f91ff096652842c1867b006e1f8c1b58789016d00de000841306a60ba426040278036066c00d802d00920f8430e8413019e009c10e838313660c54a188799008e0d8c3ae85b0804f000400d802d08261e1401389b7006e1f743f0804703ba1cd43964037936e1e2400d802d0b9e00dc9428033006b00043d084130a464a6c3ec86790069009e00880010f0a006c30e80cf07c2009c21884bd015213f402882730a46024a028c15f07a1009e000801b0c3a0f840248051019e000c03684350d1202a417e86fb0062009a028cb97172a1fdc5cc40498002006c02482ed0066000400d861d00920bb421484b32942165c05b404b800206fc05480308093000400d80ab009601442cb80490b565284019405180020f8430e8383043a) (ReplayFast.packedGroup 1 0x405780010036000c002818b001a4f1401740058002000c00d85d3000e071c007802f0022001409240078002007c35d800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41224 : (runProg 6 (evenMask 217) (s41224,get4 s41224 0) p41224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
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
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h24 h38 h46 h52 h72 h85 h88 h108 h110 h116 h120 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41224 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3278,Z7071,(R u1 Z9 1)⟩,⟨Z789,Z4178,Z789,Z789⟩,⟨Z1551,(R Z5183 u120 120),Z1551,Z1551⟩,⟨Z2431,Z6341,Z2431,Z2431⟩⟩,⟨⟨Z191,Z3491,Z7238,Z191⟩,⟨(R u91 Z979 91),Z4370,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1786,(R (R Z5460 u22 22) u120 120),Z1786,Z1786⟩,⟨(R u116 Z2675 116),Z6620,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z503,Z3696,Z7406,Z503⟩,⟨(R u88 Z1238 88),Z4552,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u37 Z1960 37),(R Z5783 u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2857 u120 120),Z6783,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z669,Z3868,(R (R Z7706 u46 46) u110 110),Z669⟩,⟨(R u91 Z1421 91),Z4726,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2203 108),Z6081,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6922,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,(R (R Z7122 u46 46) u110 110),(R u65 Z29 65)⟩,⟨Z813,Z4228,Z813,Z813⟩,⟨(R u91 Z1590 91),(R Z5221 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),Z6381,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z326 u5 5),Z3539,Z7269,(R Z326 u5 5)⟩,⟨(R u88 Z1026 88),Z4434,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5485 u22 22),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2700,(R (R Z6667 u46 46) u110 110),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z541 91),Z3754,(R (R Z7455 u46 46) u110 110),(R u91 Z541 91)⟩,⟨Z1324,(R Z4606 u120 120),Z1324,Z1324⟩,⟨(R u101 Z1999 101),(R Z5871 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2931 121),Z6831,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z703,(R Z4062 u22 22),Z7746,Z703⟩,⟨Z1470,Z5065,Z1470,Z1470⟩,⟨(R u108 Z2264 108),(R (R Z6147 u46 46) u110 110),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3142 121),Z6949,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z87,Z3382,Z7147,Z87⟩,⟨(R u21 (R u1 Z842 1) 21),Z4278,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1631 u24 24),(R Z5325 u22 22),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2563 u52 52),(R (R Z6547 u46 46) u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3595,(R (R Z7314 u46 46) u110 110),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u88 Z1134 88),Z4472,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u116 Z1860 116),(R Z5507 u22 22),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6721,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z579,Z3792,Z7486,Z579⟩,⟨Z1357,Z4646,Z1357,Z1357⟩,⟨(R u57 Z2076 57),Z5992,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2948 57),(R (R Z6857 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z733,(R Z4106 u120 120),(R (R Z7784 u46 46) u110 110),Z733⟩,⟨Z1510,(R Z5095 u22 22),Z1510,Z1510⟩,⟨(R u37 Z2294 37),Z6221,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3202,(R Z7000 u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3434,Z7178,(R u65 Z127 65)⟩,⟨Z924,(R Z4328 u22 22),Z924,Z924⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5431 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,Z6583,Z2587,Z2587⟩⟩,⟨⟨Z463,Z3641,(R Z7369 u128 128),Z463⟩,⟨Z1168,Z4522,Z1168,Z1168⟩,⟨(R u101 Z1896 101),Z5716,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2815,Z6748,Z2815,Z2815⟩⟩,⟨⟨(R u108 Z610 108),Z3832,Z7541,(R u108 Z610 108)⟩,⟨(R u91 Z1387 91),Z4688,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2145 108),(R Z6027 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2980 121),Z6893,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z766,Z4140,(R Z7816 u128 128),Z766⟩,⟨Z1535,(R Z5144 u120 120),Z1535,Z1535⟩,⟨Z2395,Z6293,Z2395,Z2395⟩,⟨(R Z3260 u128 128),(R Z7030 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3282,(R (R Z7076 u46 46) u110 110),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z4186,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),Z5190,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2435,(R Z6348 u128 128),Z2435,Z2435⟩⟩,⟨⟨Z247,Z3508,(R (R Z7251 u46 46) u110 110),Z247⟩,⟨Z989,Z4384,Z989,Z989⟩,⟨Z1791,(R Z5467 u22 22),Z1791,Z1791⟩,⟨(R u116 Z2682 116),(R Z6626 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z507,Z3712,Z7434,Z507⟩,⟨(R (R u88 Z1249 88) u120 120),Z4566,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u37 Z1970 37),(R Z5813 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2873,Z6788,Z2873,Z2873⟩⟩,⟨⟨Z673,Z3876,(R (R (R Z7722 u46 46) u110 110) u128 128),Z673⟩,⟨(R u91 Z1425 91),(R Z4906 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2252 108),Z6094,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6930,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,Z7129,(R u65 Z33 65)⟩,⟨(R u72 Z817 72),Z4242,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1597 91),(R Z5294 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),Z6394,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3568,(R (R Z7280 u46 46) u110 110),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u116 Z1030 116),Z4446,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1847 116),(R (R Z5490 u22 22) u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2714 37),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3763,(R (R Z7462 u46 46) u110 110),(R u91 Z550 91)⟩,⟨Z1331,Z4614,Z1331,Z1331⟩,⟨(R Z2032 u38 38),Z5899,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2935 121),Z6840,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z718,Z4072,(R (R Z7757 u46 46) u110 110),Z718⟩,⟨Z1489,Z5072,Z1489,Z1489⟩,⟨(R u108 Z2268 108),(R Z6166 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3150 121),Z6957,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3388,(R (R Z7158 u46 46) u110 110),(R u1 Z91 1)⟩,⟨(R u65 Z872 65),(R Z4298 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u88 Z1643 88),Z5363,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2573,Z6558,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z411 1),Z3603,(R (R Z7347 u46 46) u110 110),(R u1 Z411 1)⟩,⟨Z1138,Z4490,Z1138,Z1138⟩,⟨(R u37 Z1879 37),Z5571,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2797,Z6726,Z2797,Z2797⟩⟩,⟨⟨(R Z589 u44 44),Z3816,(R (R Z7516 u46 46) u110 110),(R Z589 u44 44)⟩,⟨(R u27 Z1368 27),(R Z4660 u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u121 Z2096 121),Z5999,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),(R Z6862 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z744,Z4116,(R Z7790 u128 128),Z744⟩,⟨Z1519,(R Z5101 u22 22),Z1519,Z1519⟩,⟨(R u101 Z2316 101),Z6226,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7006,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3441,(R Z7187 u128 128),Z141⟩,⟨Z931,(R Z4344 u22 22),Z931,Z931⟩,⟨(R Z1733 u38 38),(R Z5443 u22 22),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2613,Z6596,Z2613,Z2613⟩⟩,⟨⟨Z472,Z3651,Z7375,Z472⟩,⟨(R u88 Z1182 88),Z4530,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z1901 101),Z5736,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2829,Z6755,Z2829,Z2829⟩⟩,⟨⟨Z621,Z3839,(R (R Z7554 u46 46) u110 110),Z621⟩,⟨(R u91 Z1392 91),(R Z4696 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2159 108),Z6038,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2999,(R Z6900 u128 128),Z2999,Z2999⟩⟩,⟨⟨Z772,Z4148,(R (R (R Z7836 u46 46) u110 110) u128 128),Z772⟩,⟨Z1539,Z5155,Z1539,Z1539⟩,⟨Z2404,Z6313,Z2404,Z2404⟩,⟨Z3266,Z7038,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3290,(R Z7081 u128 128),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),(R Z4196 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5209 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2455,Z6369,Z2455,Z2455⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3514,Z7257,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R (R Z1012 u24 24) u52 52),(R Z4406 u120 120),(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨Z1814,(R Z5473 u22 22),Z1814,Z1814⟩,⟨(R u116 Z2689 116),(R (R Z6654 u46 46) u110 110),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z511,Z3718,Z7444,Z511⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4580,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z1974 37),(R Z5847 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2915 57),Z6797,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z679,Z3881,Z7733,Z679⟩,⟨(R u91 Z1429 91),(R (R Z4962 u22 22) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2256 108),Z6110,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),Z6936,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,(R Z7136 u128 128),(R u65 Z64 65)⟩,⟨(R u72 Z821 72),Z4252,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1610,(R Z5309 u120 120),Z1610,Z1610⟩,⟨Z2541,(R (R Z6510 u46 46) u110 110),Z2541,Z2541⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3574,Z7285,(R u88 (R u72 Z389 72) 88)⟩,⟨(R u116 Z1035 116),(R Z4456 u120 120),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1851,(R Z5496 u22 22),Z1851,Z1851⟩,⟨(R u101 Z2732 101),(R Z6705 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3776,(R Z7467 u128 128),(R u91 Z558 91)⟩,⟨Z1348,Z4622,Z1348,Z1348⟩,⟨(R (R Z2037 u8 8) u38 38),Z5958,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),Z6846,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z722 u110 110),Z4084,Z7766,(R Z722 u110 110)⟩,⟨(R Z1498 u85 85),Z5086,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2272 108),Z6196,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3167,Z6990,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,Z7164,(R u1 Z101 1)⟩,⟨Z887,Z4308,Z887,Z887⟩,⟨(R Z1655 u128 128),Z5402,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2579 116),Z6570,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z429,Z3615,Z7357,Z429⟩,⟨(R Z1146 u85 85),Z4504,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5649 u120 120),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2803 u120 120),Z6733,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3822,Z7528,(R u108 Z595 108)⟩,⟨(R u91 Z1378 91),Z4668,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2112,(R (R Z6007 u46 46) u110 110),Z2112,Z2112⟩,⟨(R u57 Z2956 57),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z753,Z4124,(R (R Z7803 u46 46) u110 110),Z753⟩,⟨(R Z1526 u22 22),(R Z5123 u120 120),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2325 u110 110),Z6263,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3233,Z7011,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3447,(R (R Z7196 u46 46) u110 110),(R (R Z163 u2 2) u8 8)⟩,⟨Z935,(R (R Z4354 u22 22) u120 120),Z935,Z935⟩,⟨Z1755,(R Z5447 u22 22),Z1755,Z1755⟩,⟨(R u116 Z2621 116),(R (R Z6606 u46 46) u110 110),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z481 u2 2),Z3665,(R (R Z7386 u46 46) u110 110),(R Z481 u2 2)⟩,⟨Z1194,(R Z4538 u120 120),Z1194,Z1194⟩,⟨(R u101 Z1932 101),(R Z5748 u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2847,Z6762,Z2847,Z2847⟩⟩,⟨⟨(R Z640 u5 5),Z3858,Z7559,(R Z640 u5 5)⟩,⟨(R u27 Z1397 27),(R Z4710 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2188,Z6046,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6908,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z776,Z4158,Z7846,Z776⟩,⟨Z1543,Z5165,Z1543,Z1543⟩,⟨Z2414,Z6319,Z2414,Z2414⟩,⟨Z3270,(R (R Z7047 u46 46) u110 110),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,Z7090,(R u65 Z25 65)⟩,⟨(R u72 Z808 72),Z4214,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1580 91),(R Z5215 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2470,(R (R Z6377 u46 46) u110 110),Z2470,Z2470⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3521,Z7263,(R (R Z321 u5 5) u8 8)⟩,⟨Z1018,Z4426,Z1018,Z1018⟩,⟨Z1819,(R Z5479 u22 22),Z1819,Z1819⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z6663 u46 46) u110 110),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u27 Z520 27),Z3724,Z7450,(R u27 Z520 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4588,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1995 101),Z5851,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2925 57),Z6804,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z688,Z3951,(R Z7740 u128 128),Z688⟩,⟨(R u21 Z1449 21),Z5041,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2260 108),Z6134,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3132 121),Z6941,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,Z7142,(R u65 Z68 65)⟩,⟨Z830,Z4266,Z830,Z830⟩,⟨Z1625,(R Z5318 u22 22),Z1625,Z1625⟩,⟨Z2558,Z6538,Z2558,Z2558⟩⟩,⟨⟨(R u72 Z394 72),Z3579,Z7297,(R u72 Z394 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4464,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u108 Z1855 108),(R (R Z5503 u22 22) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2748 u85 85),Z6714,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z567,Z3786,(R (R (R Z7478 u46 46) u110 110) u128 128),Z567⟩,⟨Z1353,(R Z4636 u120 120),Z1353,Z1353⟩,⟨Z2064,Z5974,Z2064,Z2064⟩,⟨(R u121 Z2944 121),Z6851,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z728,Z4095,Z7773,Z728⟩,⟨Z1503,(R Z5091 u22 22),Z1503,Z1503⟩,⟨Z2276,Z6204,Z2276,Z2276⟩,⟨(R Z3179 u46 46),(R (R Z6995 u46 46) u110 110),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,(R Z7171 u128 128),(R u65 Z117 65)⟩,⟨(R (R Z908 u2 2) u22 22),(R Z4318 u22 22),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5421 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2583 116),(R (R Z6578 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3632,Z7362,(R u65 Z443 65)⟩,⟨(R u21 Z1162 21),Z4514,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1892 101),(R Z5704 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2807,(R (R Z6742 u46 46) u110 110),Z2807,Z2807⟩⟩,⟨⟨Z605,Z3826,Z7534,Z605⟩,⟨(R u91 Z1382 91),(R Z4680 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6021,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2976 121),Z6886,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z761,(R Z4132 u22 22),Z7809,Z761⟩,⟨Z1531,Z5138,Z1531,Z1531⟩,⟨Z2386,Z6282,Z2386,Z2386⟩,⟨Z3252,(R (R Z7024 u46 46) u110 110),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3470,Z7206,(R u72 Z178 72)⟩,⟨(R u27 Z954 27),(R Z4362 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1762,(R Z5452 u22 22),Z1762,Z1762⟩,⟨(R u116 Z2627 116),Z6610,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z488,Z3689,Z7401,Z488⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4544,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u101 Z1938 101),Z5752,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2853 u120 120),Z6774,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z657,Z3862,Z7688,Z657⟩,⟨(R u27 Z1401 27),(R Z4718 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2195 u44 44),(R (R Z6077 u46 46) u110 110),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6914,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z781,Z4168,Z781,Z781⟩,⟨Z1547,(R Z5174 u120 120),Z1547,Z1547⟩,⟨Z2427,(R (R Z6327 u46 46) u110 110),Z2427,Z2427⟩,⟨Z3274,Z7058,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3279,Z7072,(R u1 Z10 1)⟩,⟨Z790,Z4180,Z790,Z790⟩,⟨Z1552,(R Z5187 u120 120),Z1552,Z1552⟩,⟨Z2432,Z6342,Z2432,Z2432⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3493,(R (R Z7242 u46 46) u110 110),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z980 91),Z4378,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1787,(R Z5461 u22 22),Z1787,Z1787⟩,⟨(R u116 Z2676 116),Z6623,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z504,Z3707,Z7408,Z504⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4554,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u37 Z1961 37),(R Z5784 u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2861,Z6784,Z2861,Z2861⟩⟩,⟨⟨Z670,Z3873,(R (R Z7718 u46 46) u110 110),Z670⟩,⟨(R u91 Z1422 91),Z4728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2205 108),Z6082,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z6924,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,Z7126,(R u65 Z30 65)⟩,⟨(R u72 Z814 72),Z4230,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1591 91),Z5233,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),Z6382,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u72 Z334 72),Z3563,Z7270,(R u72 Z334 72)⟩,⟨(R u88 Z1027 88),Z4436,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5486 u22 22),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u37 Z2703 37),(R (R Z6668 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3756,Z7458,(R u91 Z544 91)⟩,⟨Z1327,(R Z4608 u120 120),Z1327,Z1327⟩,⟨(R u101 Z2000 101),Z5872,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2932 121),(R (R Z6833 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z705,(R Z4064 u22 22),(R Z7747 u128 128),Z705⟩,⟨Z1476,Z5066,Z1476,Z1476⟩,⟨(R u108 Z2265 108),(R (R Z6148 u46 46) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3143 121),Z6950,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z7149,Z88⟩,⟨(R u21 (R u1 Z849 1) 21),Z4282,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u88 Z1634 88),(R Z5326 u22 22),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u116 Z2568 116),(R (R Z6548 u46 46) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3596,Z7315,(R u88 (R u72 Z399 72) 88)⟩,⟨(R u88 Z1135 88),Z4476,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5508 u22 22),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6722,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z582,Z3810,(R Z7487 u128 128),Z582⟩,⟨Z1358,Z4648,Z1358,Z1358⟩,⟨(R u57 Z2080 57),Z5994,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2949 57),Z6858,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z735,(R Z4108 u120 120),(R (R Z7785 u46 46) u110 110),Z735⟩,⟨Z1512,(R (R Z5098 u22 22) u120 120),Z1512,Z1512⟩,⟨(R u37 Z2296 37),Z6222,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7001,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3436,Z7180,(R u65 Z129 65)⟩,⟨Z927,(R Z4332 u22 22),Z927,Z927⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5432 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z6590,Z2592,Z2592⟩⟩,⟨⟨Z465,Z3642,(R (R Z7371 u46 46) u110 110),Z465⟩,⟨(R Z1173 u24 24),Z4524,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1897 101),Z5724,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2819,Z6749,Z2819,Z2819⟩⟩,⟨⟨(R u108 Z611 108),Z3833,Z7544,(R u108 Z611 108)⟩,⟨(R u91 Z1388 91),Z4690,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2147 108),(R Z6028 u128 128),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2981 121),(R (R Z6895 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z768,Z4142,(R Z7817 u128 128),Z768⟩,⟨Z1536,Z5149,Z1536,Z1536⟩,⟨Z2398,Z6294,Z2398,Z2398⟩,⟨(R Z3262 u128 128),Z7034,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3283,Z7077,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z799 u8 8),Z4188,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),Z5191,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2443,Z6357,Z2443,Z2443⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3509,Z7252,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z992,Z4386,Z992,Z992⟩,⟨Z1811,(R (R Z5469 u22 22) u120 120),Z1811,Z1811⟩,⟨(R u116 Z2683 116),(R Z6627 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z508,Z3713,Z7435,Z508⟩,⟨Z1254,(R Z4574 u120 120),Z1254,Z1254⟩,⟨(R u37 Z1971 37),(R Z5819 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6791,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z674,Z3878,Z7725,Z674⟩,⟨(R u91 Z1426 91),Z4919,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2253 108),Z6095,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3105,(R Z6931 u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R (R Z7131 u46 46) u110 110),(R u65 Z34 65)⟩,⟨(R u72 Z818 72),Z4246,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u91 Z1598 91),Z5297,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2523 121),(R Z6397 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3569,(R (R Z7281 u46 46) u110 110),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u116 Z1031 116),Z4448,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1848,(R Z5491 u22 22),Z1848,Z1848⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6678,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3773,Z7463,(R u91 Z554 91)⟩,⟨Z1344,Z4616,Z1344,Z1344⟩,⟨(R (R Z2033 u8 8) u38 38),Z5923,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),(R (R Z6842 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z719 u110 110),Z4078,(R (R (R Z7758 u46 46) u110 110) u128 128),(R Z719 u110 110)⟩,⟨(R Z1494 u85 85),(R Z5073 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2269 108),(R Z6167 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3155,(R Z6958 u128 128),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3390,(R (R Z7160 u46 46) u110 110),(R u1 Z92 1)⟩,⟨(R Z878 u85 85),(R Z4300 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1644,Z5366,Z1644,Z1644⟩,⟨Z2574,Z6562,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z415 1),Z3604,(R Z7352 u128 128),(R u1 Z415 1)⟩,⟨Z1139,(R Z4498 u120 120),Z1139,Z1139⟩,⟨(R u37 Z1880 37),Z5598,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2800 u120 120),Z6729,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z590 u44 44),Z3817,(R Z7521 u128 128),(R Z590 u44 44)⟩,⟨(R u27 Z1369 27),Z4662,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u121 Z2100 121),Z6000,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),(R (R Z6869 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z747,Z4118,Z7794,Z747⟩,⟨(R Z1521 u22 22),Z5105,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u101 Z2317 101),Z6238,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7007,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨Z151,Z3443,Z7192,Z151⟩,⟨Z932,(R Z4346 u22 22),Z932,Z932⟩,⟨(R (R Z1734 u2 2) u38 38),(R Z5444 u22 22),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R Z2616 u52 52),(R Z6597 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z475,Z3658,(R Z7376 u128 128),Z475⟩,⟨(R u88 Z1183 88),Z4532,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z1902 101),Z5737,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2830,Z6756,Z2830,Z2830⟩⟩,⟨⟨Z634,Z3840,(R (R Z7555 u46 46) u110 110),Z634⟩,⟨(R u91 Z1393 91),Z4704,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2168 u110 110),Z6041,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6902,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z773,Z4150,(R (R Z7840 u46 46) u110 110),Z773⟩,⟨Z1540,Z5156,Z1540,Z1540⟩,⟨Z2406,Z6314,Z2406,Z2406⟩,⟨Z3267,Z7039,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z7086,(R u65 Z22 65)⟩,⟨(R u72 Z805 72),Z4202,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1566 27),(R Z5210 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2458 u44 44) u46 46),Z6370,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩⟩,⟨⟨(R u72 Z287 72),Z3515,(R (R Z7259 u46 46) u110 110),(R u72 Z287 72)⟩,⟨(R Z1013 u52 52),(R Z4408 u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1815,(R Z5474 u22 22),Z1815,Z1815⟩,⟨(R u116 Z2693 116),(R (R Z6656 u46 46) u110 110),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z512,Z3719,Z7445,Z512⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4582,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1985 101),(R Z5848 u120 120),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2917 57),Z6798,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z682,Z3882,(R (R Z7735 u46 46) u110 110),Z682⟩,⟨(R u91 Z1430 91),Z4969,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2257 108),Z6114,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),Z6937,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,Z7137,(R u65 Z65 65)⟩,⟨Z822,(R Z4256 u22 22),Z822,Z822⟩,⟨Z1616,Z5312,Z1616,Z1616⟩,⟨Z2547,Z6513,Z2547,Z2547⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3575,Z7290,(R u88 (R u72 Z391 72) 88)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4458,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5497 u22 22),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 Z2734 101),(R Z6707 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z560,Z3780,(R (R Z7474 u46 46) u110 110),Z560⟩,⟨Z1350,Z4624,Z1350,Z1350⟩,⟨(R u72 Z2052 72),Z5962,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u121 Z2941 121),(R Z6847 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z723 u110 110),Z4086,(R Z7768 u128 128),(R Z723 u110 110)⟩,⟨(R Z1499 u85 85),(R Z5088 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2273 108),Z6198,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3169,(R Z6991 u128 128),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3413,Z7165,(R u1 Z103 1)⟩,⟨Z898,Z4310,Z898,Z898⟩,⟨Z1659,(R Z5412 u120 120),Z1659,Z1659⟩,⟨(R u116 Z2580 116),Z6571,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3616,Z7359,(R u65 Z434 65)⟩,⟨Z1148,Z4506,Z1148,Z1148⟩,⟨(R u101 Z1889 101),Z5651,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2804,Z6734,Z2804,Z2804⟩⟩,⟨⟨(R u108 Z598 108),Z3823,Z7529,(R u108 Z598 108)⟩,⟨(R u91 Z1379 91),Z4670,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2117,(R (R Z6008 u46 46) u110 110),Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R Z6877 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z754,Z4126,(R (R Z7805 u46 46) u110 110),Z754⟩,⟨Z1527,Z5126,Z1527,Z1527⟩,⟨Z2382,(R (R Z6269 u46 46) u110 110),Z2382,Z2382⟩,⟨Z3234,Z7014,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3463,Z7199,(R (R Z164 u2 2) u8 8)⟩,⟨Z936,(R (R Z4356 u22 22) u120 120),Z936,Z936⟩,⟨Z1759,(R Z5448 u22 22),Z1759,Z1759⟩,⟨(R u116 Z2623 116),(R (R Z6607 u46 46) u110 110),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z483 u2 2),Z3666,(R (R (R Z7387 u46 46) u110 110) u128 128),(R Z483 u2 2)⟩,⟨(R Z1200 u85 85),(R Z4539 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1934 101),(R Z5749 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2849,Z6770,Z2849,Z2849⟩⟩,⟨⟨(R Z642 u5 5),Z3859,(R Z7560 u128 128),(R Z642 u5 5)⟩,⟨(R u27 Z1398 27),(R Z4712 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2191 u44 44),Z6064,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6909,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,Z4162,(R Z7847 u128 128),Z777⟩,⟨Z1544,(R Z5168 u120 120),Z1544,Z1544⟩,⟨Z2416,Z6320,Z2416,Z2416⟩,⟨Z3271,Z7048,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,Z7093,(R u65 Z26 65)⟩,⟨Z809,Z4222,Z809,Z809⟩,⟨(R u91 Z1584 91),(R Z5216 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2479 108),(R (R Z6378 u46 46) u110 110),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3524,(R Z7264 u128 128),(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 Z1019 116),Z4428,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1822,(R Z5480 u22 22),Z1822,Z1822⟩,⟨(R u116 Z2697 116),(R (R Z6664 u46 46) u110 110),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3733,Z7451,(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4590,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1996 101),Z5852,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2926 57),(R Z6805 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z698,Z4050,(R (R Z7742 u46 46) u110 110),Z698⟩,⟨(R u21 Z1455 21),(R Z5053 u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2261 108),Z6135,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3136 121),Z6943,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3376,Z7143,(R u65 Z69 65)⟩,⟨(R u1 Z833 1),Z4270,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1627 u24 24),(R Z5320 u22 22),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2560,Z6540,Z2560,Z2560⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3589,Z7299,(R u88 (R u72 Z395 72) 88)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4466,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u116 Z1856 116),(R (R Z5504 u22 22) u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2753,Z6715,Z2753,Z2753⟩⟩,⟨⟨Z570,Z3787,Z7480,Z570⟩,⟨Z1354,Z4638,Z1354,Z1354⟩,⟨(R u57 Z2067 57),Z5976,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z6853,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z729,Z4096,Z7774,Z729⟩,⟨Z1504,(R Z5092 u22 22),Z1504,Z1504⟩,⟨(R u37 Z2287 37),(R (R Z6209 u46 46) u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3181 u46 46),Z6996,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3420,(R Z7172 u128 128),(R u65 Z118 65)⟩,⟨(R (R Z909 u2 2) u22 22),(R Z4320 u22 22),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5424 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2584,(R (R Z6579 u46 46) u110 110),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z450 65),Z3633,(R (R Z7364 u46 46) u110 110),(R u65 Z450 65)⟩,⟨(R u21 Z1163 21),Z4516,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1893 101),Z5710,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2808,Z6743,Z2808,Z2808⟩⟩,⟨⟨(R u108 Z606 108),Z3828,Z7537,(R u108 Z606 108)⟩,⟨(R u91 Z1383 91),Z4682,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6022,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2977 121),Z6887,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z763,Z4134,Z7810,Z763⟩,⟨Z1532,Z5139,Z1532,Z1532⟩,⟨Z2388,Z6286,Z2388,Z2388⟩,⟨Z3257,(R (R Z7025 u46 46) u110 110),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3472,Z7207,(R u72 Z179 72)⟩,⟨(R u91 Z971 91),(R Z4364 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1763,(R Z5453 u22 22),Z1763,Z1763⟩,⟨(R u116 Z2630 116),Z6611,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z497,Z3690,Z7402,Z497⟩,⟨(R u88 Z1232 88),Z4546,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z1941 101),(R Z5764 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2854 u120 120),(R Z6778 u128 128),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z665,Z3863,(R (R Z7691 u46 46) u110 110),Z665⟩,⟨(R u27 Z1402 27),(R Z4720 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2197 108),(R (R Z6078 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3052,Z6915,Z3052,Z3052⟩⟩,⟨⟨Z783,Z4170,Z783,Z783⟩,⟨Z1548,Z5175,Z1548,Z1548⟩,⟨Z2428,(R (R Z6328 u46 46) u110 110),Z2428,Z2428⟩,⟨Z3275,(R (R Z7062 u46 46) u110 110),Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3280,Z7073,(R u1 Z11 1)⟩,⟨Z793,Z4182,Z793,Z793⟩,⟨Z1553,(R Z5188 u120 120),Z1553,Z1553⟩,⟨Z2433,(R Z6345 u128 128),Z2433,Z2433⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3495,Z7248,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z982 91),Z4380,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1788,(R Z5465 u22 22),Z1788,Z1788⟩,⟨(R u116 Z2677 116),Z6624,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z505,Z3708,Z7409,Z505⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4556,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u37 Z1962 37),(R Z5785 u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2862,Z6785,Z2862,Z2862⟩⟩,⟨⟨Z671,Z3874,(R (R Z7720 u46 46) u110 110),Z671⟩,⟨(R u91 Z1423 91),Z4730,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2222,Z6090,Z2222,Z2222⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6926 u46 46) u110 110),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,(R Z7127 u128 128),(R u65 Z31 65)⟩,⟨Z815,(R Z4238 u120 120),Z815,Z815⟩,⟨(R u91 Z1592 91),Z5237,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2511,Z6390,Z2511,Z2511⟩⟩,⟨⟨(R u72 Z335 72),Z3564,(R Z7271 u128 128),(R u72 Z335 72)⟩,⟨(R u116 (R u88 Z1028 88) 116),Z4438,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨Z1845,(R Z5487 u22 22),Z1845,Z1845⟩,⟨(R u37 Z2708 37),(R (R (R Z6669 u46 46) u110 110) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3757,Z7459,(R u91 Z546 91)⟩,⟨Z1329,Z4610,Z1329,Z1329⟩,⟨Z2011,Z5875,Z2011,Z2011⟩,⟨(R u121 Z2933 121),Z6837,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z709,Z4066,(R (R Z7754 u46 46) u110 110),Z709⟩,⟨Z1477,(R Z5069 u120 120),Z1477,Z1477⟩,⟨(R u108 Z2266 108),Z6162,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3144 121),Z6951,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,Z7150,(R u1 Z89 1)⟩,⟨(R u65 Z859 65),Z4286,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1635,Z5355,Z1635,Z1635⟩,⟨(R u116 Z2570 116),Z6550,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u72 Z401 72),Z3598,(R Z7319 u128 128),(R u72 Z401 72)⟩,⟨(R u88 Z1136 88),Z4482,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u108 Z1862 108),Z5532,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6723,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z587 u44 44),Z3811,(R Z7488 u128 128),(R Z587 u44 44)⟩,⟨(R u27 Z1365 27),Z4652,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u57 Z2083 57),Z5997,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2950 57),Z6860,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z739,Z4110,(R (R (R Z7786 u46 46) u110 110) u128 128),Z739⟩,⟨Z1513,(R Z5099 u22 22),Z1513,Z1513⟩,⟨(R Z2299 u46 46),Z6223,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R Z3206 u128 128),(R (R Z7003 u46 46) u110 110),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R (R Z7182 u46 46) u110 110),(R u65 Z130 65)⟩,⟨Z929,(R Z4336 u22 22),Z929,Z929⟩,⟨Z1712,(R Z5436 u22 22),Z1712,Z1712⟩,⟨Z2594,Z6593,Z2594,Z2594⟩⟩,⟨⟨Z469,Z3644,Z7372,Z469⟩,⟨(R u88 Z1180 88),Z4526,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z1898 101),(R Z5734 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,Z6750,Z2824,Z2824⟩⟩,⟨⟨Z612,Z3835,(R Z7545 u128 128),Z612⟩,⟨(R u91 Z1389 91),Z4692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2157 108),Z6030,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2982 121),Z6896,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z770,Z4144,(R (R Z7834 u46 46) u110 110),Z770⟩,⟨Z1537,(R Z5153 u120 120),Z1537,Z1537⟩,⟨Z2401,Z6295,Z2401,Z2401⟩,⟨Z3263,(R Z7035 u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3284,Z7079,(R u65 Z19 65)⟩,⟨(R Z801 u8 8),Z4190,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),Z5192,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2444,Z6358,Z2444,Z2444⟩⟩,⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3510,Z7255,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1003,Z4394,Z1003,Z1003⟩,⟨Z1812,(R Z5471 u22 22),Z1812,Z1812⟩,⟨(R u116 Z2687 116),(R Z6628 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z509,Z3715,(R (R Z7438 u46 46) u110 110),Z509⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4576 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1972 37),Z5842,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6792 u128 128),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z676,Z3879,(R Z7726 u128 128),Z676⟩,⟨(R u91 Z1427 91),(R Z4933 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2254 108),(R Z6098 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3106 57),Z6932,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7132,(R u65 Z62 65)⟩,⟨Z819,Z4248,Z819,Z819⟩,⟨Z1603,Z5305,Z1603,Z1603⟩,⟨(R u121 Z2529 121),(R Z6399 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z386 72),Z3570,(R (R (R Z7282 u46 46) u110 110) u128 128),(R u72 Z386 72)⟩,⟨(R u116 (R u88 Z1033 88) 116),Z4450,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u108 Z1849 108),(R Z5492 u22 22),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6682,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3774,Z7465,(R u91 Z555 91)⟩,⟨Z1345,Z4618,Z1345,Z1345⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z5930 u46 46) u110 110),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2938 121),Z6843,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z720 u110 110),Z4080,Z7761,(R Z720 u110 110)⟩,⟨(R Z1495 u85 85),Z5076,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2270 108),(R Z6168 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,Z6983,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3403,(R (R Z7161 u46 46) u110 110),(R u1 Z99 1)⟩,⟨Z883,Z4302,Z883,Z883⟩,⟨(R u88 Z1646 88),(R Z5369 u120 120),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2577,Z6564,Z2577,Z2577⟩⟩,⟨⟨(R u1 Z417 1),Z3613,Z7354,(R u1 Z417 1)⟩,⟨Z1140,(R Z4500 u120 120),Z1140,Z1140⟩,⟨(R u37 Z1882 37),(R Z5634 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2801 u120 120),(R Z6730 u128 128),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z591 u44 44),Z3818,Z7523,(R Z591 u44 44)⟩,⟨(R u27 Z1376 27),Z4664,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u121 Z2102 121),(R (R Z6005 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2954 57),(R (R Z6871 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z751,Z4120,(R Z7795 u128 128),Z751⟩,⟨(R Z1524 u22 22),Z5117,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u101 Z2320 101),Z6258,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,(R Z7008 u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z161,Z3445,Z7193,Z161⟩,⟨Z933,(R Z4348 u22 22),Z933,Z933⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z5445 u22 22),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R Z2618 u52 52),(R Z6599 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z478,Z3661,(R (R Z7383 u46 46) u110 110),Z478⟩,⟨(R u88 Z1184 88),Z4534,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z1903 101),Z5742,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2831,(R (R Z6758 u46 46) u110 110),Z2831,Z2831⟩⟩,⟨⟨Z637,Z3841,(R (R (R Z7556 u46 46) u110 110) u128 128),Z637⟩,⟨(R u27 Z1395 27),Z4706,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2170,Z6042,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6903,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z774,Z4154,(R (R (R Z7841 u46 46) u110 110) u128 128),Z774⟩,⟨Z1541,(R Z5161 u120 120),Z1541,Z1541⟩,⟨Z2407,Z6317,Z2407,Z2407⟩,⟨Z3268,Z7043,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,Z7087,(R u65 Z23 65)⟩,⟨Z806,Z4210,Z806,Z806⟩,⟨(R u27 Z1570 27),(R Z5213 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2466 108),Z6371,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z298,Z3517,Z7260,Z298⟩,⟨(R (R Z1014 u24 24) u52 52),Z4410,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1817,(R Z5475 u22 22),Z1817,Z1817⟩,⟨(R (R u116 Z2694 116) u120 120),(R (R Z6661 u46 46) u110 110),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u27 Z515 27),Z3721,(R (R Z7447 u46 46) u110 110),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4584,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1986 101),(R Z5849 u120 120),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2918 57),(R (R Z6800 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z683,Z3883,Z7736,Z683⟩,⟨Z1446,Z5005,Z1446,Z1446⟩,⟨(R u108 Z2258 108),Z6130,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3123 57),Z6938,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R (R Z7139 u46 46) u110 110),(R u65 Z66 65)⟩,⟨(R u72 Z823 72),Z4258,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1618,(R Z5315 u22 22),Z1618,Z1618⟩,⟨Z2548,Z6525,Z2548,Z2548⟩⟩,⟨⟨(R u72 Z392 72),Z3577,(R Z7291 u128 128),(R u72 Z392 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4460,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u108 Z1853 108),(R Z5500 u22 22),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2738 101),(R Z6711 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z565,Z3782,(R (R Z7476 u46 46) u110 110),Z565⟩,⟨Z1351,Z4626,Z1351,Z1351⟩,⟨(R u72 Z2055 72),Z5966,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2942 121),Z6848,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z4088,(R (R Z7770 u46 46) u110 110),Z724⟩,⟨Z1500,(R Z5089 u22 22),Z1500,Z1500⟩,⟨(R u108 Z2274 108),Z6201,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3173,Z6992,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3415,(R Z7166 u128 128),(R u1 Z104 1)⟩,⟨(R (R Z904 u2 2) u22 22),Z4312,(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5413 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2581 116),Z6572,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3617,Z7360,(R u65 Z437 65)⟩,⟨(R u21 Z1160 21),Z4508,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1890 101),(R Z5689 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2805 u120 120),Z6739,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u108 Z600 108),Z3824,Z7531,(R u108 Z600 108)⟩,⟨(R u91 Z1380 91),Z4672,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2126,Z6010,Z2126,Z2126⟩,⟨(R u121 Z2974 121),(R Z6882 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z757,Z4128,(R (R Z7806 u46 46) u110 110),Z757⟩,⟨Z1529,Z5131,Z1529,Z1529⟩,⟨Z2383,(R (R Z6270 u46 46) u110 110),Z2383,Z2383⟩,⟨Z3236,(R Z7015 u128 128),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3465,(R Z7201 u128 128),(R (R Z167 u2 2) u8 8)⟩,⟨(R u27 Z941 27),(R Z4358 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1760,(R (R Z5450 u22 22) u120 120),Z1760,Z1760⟩,⟨(R u116 Z2624 116),(R (R Z6608 u46 46) u110 110),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R Z484 u2 2),Z3668,(R Z7391 u128 128),(R Z484 u2 2)⟩,⟨(R u88 Z1228 88),(R Z4540 u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z1935 101),Z5750,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2850,Z6771,Z2850,Z2850⟩⟩,⟨⟨(R Z643 u5 5),Z3860,(R Z7565 u128 128),(R Z643 u5 5)⟩,⟨(R u27 Z1399 27),(R Z4714 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2193 u44 44),Z6066,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6911 u46 46) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z778,Z4164,(R Z7848 u128 128),Z778⟩,⟨Z1545,Z5170,Z1545,Z1545⟩,⟨Z2418,(R (R Z6325 u46 46) u110 110),Z2418,Z2418⟩,⟨Z3272,Z7050,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3326,(R Z7094 u128 128),(R u65 Z27 65)⟩,⟨(R u72 Z811 72),Z4224,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1585 91),(R (R Z5218 u22 22) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z6379 u46 46) u110 110),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3536,(R (R Z7266 u46 46) u110 110),(R (R Z323 u5 5) u8 8)⟩,⟨(R u88 Z1021 88),Z4430,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1825,(R Z5481 u22 22),Z1825,Z1825⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R Z6665 u46 46) u110 110),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3750,(R Z7452 u128 128),(R u27 Z528 27)⟩,⟨Z1307,Z4596,Z1307,Z1307⟩,⟨(R u101 Z1997 101),(R Z5869 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2929 57),Z6829,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z700,Z4052,Z7743,Z700⟩,⟨(R u21 Z1461 21),(R Z5058 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2262 108),(R (R Z6145 u46 46) u110 110),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3137 121),Z6944,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R Z7144 u128 128),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4272,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1628 u24 24),(R (R Z5323 u22 22) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2561,(R (R Z6545 u46 46) u110 110),Z2561,Z2561⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3591,(R (R Z7301 u46 46) u110 110),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u88 Z1132 88),Z4468,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5505 u22 22) u120 120),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2754,Z6716,Z2754,Z2754⟩⟩,⟨⟨Z576,Z3789,Z7481,Z576⟩,⟨Z1355,Z4642,Z1355,Z1355⟩,⟨(R u57 Z2070 57),Z5986,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2946,Z6854,Z2946,Z2946⟩⟩,⟨⟨Z731,Z4098,(R Z7775 u128 128),Z731⟩,⟨Z1506,(R Z5093 u22 22),Z1506,Z1506⟩,⟨(R u37 Z2290 37),(R (R Z6210 u46 46) u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3183 u46 46),Z6998,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3432,Z7173,(R u65 Z125 65)⟩,⟨Z918,(R Z4324 u22 22),Z918,Z918⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5428 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2585,(R (R Z6580 u46 46) u110 110),Z2585,Z2585⟩⟩,⟨⟨Z455,Z3635,Z7365,Z455⟩,⟨(R u21 Z1164 21),Z4518,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1894 101),(R Z5713 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2811,Z6746,Z2811,Z2811⟩⟩,⟨⟨(R u108 Z607 108),Z3829,(R Z7538 u128 128),(R u108 Z607 108)⟩,⟨(R u91 Z1384 91),Z4684,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2141 u44 44),(R Z6025 u128 128),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2978 121),Z6891,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z764,Z4136,(R Z7811 u128 128),Z764⟩,⟨Z1533,Z5141,Z1533,Z1533⟩,⟨Z2389,Z6288,Z2389,Z2389⟩,⟨(R Z3258 u128 128),(R (R (R Z7026 u46 46) u110 110) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3475,(R (R Z7209 u46 46) u110 110),(R u72 Z184 72)⟩,⟨(R u91 Z973 91),(R Z4366 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,(R Z5454 u22 22),Z1765,Z1765⟩,⟨Z2639,Z6612,Z2639,Z2639⟩⟩,⟨⟨Z499,Z3691,Z7403,Z499⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4548,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z1957 u110 110),(R Z5770 u120 120),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R Z2855 u120 120),Z6779,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z666,Z3864,(R (R Z7699 u46 46) u110 110),Z666⟩,⟨(R u27 Z1403 27),Z4722,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2198 108),(R (R Z6079 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z6916 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z784,(R Z4174 u120 120),Z784,Z784⟩,⟨Z1549,Z5176,Z1549,Z1549⟩,⟨Z2429,Z6337,Z2429,Z2429⟩,⟨Z3276,(R Z7067 u128 128),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3281,Z7074,(R u1 Z15 1)⟩,⟨Z796,Z4184,Z796,Z796⟩,⟨(R u27 Z1554 27),(R Z5189 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2434,(R Z6347 u128 128),Z2434,Z2434⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3496,Z7249,(R u101 (R u65 Z238 65) 101)⟩,⟨Z985,Z4382,Z985,Z985⟩,⟨Z1789,(R Z5466 u22 22),Z1789,Z1789⟩,⟨(R u116 Z2681 116),(R Z6625 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z506,Z3710,(R Z7410 u128 128),Z506⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4564,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u37 Z1969 37),(R Z5798 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2867,(R (R Z6787 u46 46) u110 110),Z2867,Z2867⟩⟩,⟨⟨Z672,Z3875,(R (R Z7721 u46 46) u110 110),Z672⟩,⟨(R u91 Z1424 91),Z4732,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2250 108),Z6093,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3094 108),Z6927,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,Z7128,(R u65 Z32 65)⟩,⟨Z816,(R Z4240 u120 120),Z816,Z816⟩,⟨(R u91 Z1596 91),(R Z5264 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z6393,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z352,Z3566,(R (R Z7278 u46 46) u110 110),Z352⟩,⟨Z1029,Z4444,Z1029,Z1029⟩,⟨(R u108 Z1846 108),(R Z5488 u22 22),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3760,(R Z7460 u128 128),(R u91 Z548 91)⟩,⟨Z1330,Z4612,Z1330,Z1330⟩,⟨Z2028,Z5887,Z2028,Z2028⟩,⟨(R u121 Z2934 121),Z6839,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z714,Z4070,(R (R Z7756 u46 46) u110 110),Z714⟩,⟨Z1483,Z5071,Z1483,Z1483⟩,⟨(R u108 Z2267 108),Z6163,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3149 121),(R (R Z6953 u46 46) u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3386,(R Z7151 u128 128),(R u1 Z90 1)⟩,⟨(R u65 Z866 65),Z4290,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u88 Z1640 88),Z5356,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u116 Z2571 116),Z6552,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z406,Z3602,Z7343,Z406⟩,⟨(R u88 Z1137 88),Z4488,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5568 u120 120),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6725 u46 46) u110 110),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z588 u44 44),Z3813,Z7512,(R Z588 u44 44)⟩,⟨(R u27 Z1367 27),(R Z4658 u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 Z2093 121),Z5998,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),Z6861,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z742,Z4114,Z7789,Z742⟩,⟨Z1516,(R Z5100 u22 22),Z1516,Z1516⟩,⟨(R u101 Z2313 101),Z6224,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7004,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3439,Z7186,Z139⟩,⟨Z930,(R Z4342 u22 22),Z930,Z930⟩,⟨Z1726,(R (R Z5439 u22 22) u120 120),Z1726,Z1726⟩,⟨Z2606,Z6594,Z2606,Z2606⟩⟩,⟨⟨Z471,Z3645,Z7374,Z471⟩,⟨(R u88 Z1181 88),Z4528,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z1899 101),Z5735,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2827,Z6754,Z2827,Z2827⟩⟩,⟨⟨Z618,Z3837,(R (R Z7552 u46 46) u110 110),Z618⟩,⟨(R u91 Z1390 91),(R Z4694 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2158 108),Z6034,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2998,Z6899,Z2998,Z2998⟩⟩,⟨⟨Z771,Z4146,(R (R Z7835 u46 46) u110 110),Z771⟩,⟨Z1538,Z5154,Z1538,Z1538⟩,⟨Z2403,Z6305,Z2403,Z2403⟩,⟨Z3265,(R Z7036 u128 128),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3285,Z7080,(R u65 Z20 65)⟩,⟨(R Z802 u8 8),(R Z4194 u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1564 27),(R Z5193 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2445,Z6366,Z2445,Z2445⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3512,(R Z7256 u128 128),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4398,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1813,(R Z5472 u22 22),Z1813,Z1813⟩,⟨(R u116 Z2688 116),(R (R Z6653 u46 46) u110 110),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z510,Z3716,(R Z7443 u128 128),Z510⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4578,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1973 37),(R Z5843 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6796,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z677,Z3880,(R Z7732 u128 128),Z677⟩,⟨(R u91 Z1428 91),(R Z4960 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2255 108),Z6106,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3111 57),Z6935,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z7134,(R u65 Z63 65)⟩,⟨(R u72 Z820 72),Z4250,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1606,(R Z5308 u120 120),Z1606,Z1606⟩,⟨Z2537,(R (R Z6509 u46 46) u110 110),Z2537,Z2537⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3572,Z7284,(R u88 (R u72 Z387 72) 88)⟩,⟨(R u116 (R u88 Z1034 88) 116),(R Z4454 u120 120),(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,⟨(R u116 Z1850 116),(R Z5493 u22 22),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u101 Z2729 101),Z6702,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3775,Z7466,(R u91 Z557 91)⟩,⟨Z1347,Z4620,Z1347,Z1347⟩,⟨(R (R Z2035 u8 8) u38 38),Z5954,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),Z6845,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z721 u110 110),Z4082,(R Z7762 u128 128),(R Z721 u110 110)⟩,⟨Z1496,Z5078,Z1496,Z1496⟩,⟨(R u108 Z2271 108),Z6178,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3160,(R (R Z6986 u46 46) u110 110),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3410,(R (R (R Z7162 u46 46) u110 110) u128 128),(R u1 Z100 1)⟩,⟨Z885,Z4306,Z885,Z885⟩,⟨(R u88 Z1649 88),(R Z5399 u120 120),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u116 Z2578 116),Z6569,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3614,(R (R Z7356 u46 46) u110 110),(R u1 Z424 1)⟩,⟨Z1141,Z4502,Z1141,Z1141⟩,⟨(R u37 Z1885 37),Z5637,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2802 u120 120),Z6731,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z593,Z3820,(R (R Z7525 u46 46) u110 110),Z593⟩,⟨(R u27 Z1377 27),Z4666,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2106 121),(R (R Z6006 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),(R (R Z6872 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z752,Z4122,(R Z7796 u128 128),Z752⟩,⟨(R Z1525 u22 22),Z5120,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u101 Z2322 101),Z6262,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3219,(R (R Z7010 u46 46) u110 110),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3446,Z7194,(R (R Z162 u2 2) u8 8)⟩,⟨Z934,(R Z4352 u22 22),Z934,Z934⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z5446 u22 22),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R Z2619 u52 52),(R (R Z6605 u46 46) u110 110),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z480 u2 2),Z3663,(R (R Z7385 u46 46) u110 110),(R Z480 u2 2)⟩,⟨Z1193,Z4536,Z1193,Z1193⟩,⟨(R u101 Z1904 101),(R Z5747 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2832,Z6759,Z2832,Z2832⟩⟩,⟨⟨(R Z639 u5 5),Z3854,Z7558,(R Z639 u5 5)⟩,⟨(R u27 Z1396 27),Z4708,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2181,Z6043,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6907,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z775,Z4156,(R (R (R Z7842 u46 46) u110 110) u128 128),Z775⟩,⟨Z1542,Z5163,Z1542,Z1542⟩,⟨Z2411,Z6318,Z2411,Z2411⟩,⟨Z3269,Z7045,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,(R (R Z7089 u46 46) u110 110),(R u65 Z24 65)⟩,⟨Z807,Z4212,Z807,Z807⟩,⟨(R u27 Z1571 27),(R Z5214 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2468 108),Z6372,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z300,Z3519,Z7262,Z300⟩,⟨(R (R Z1015 u24 24) u52 52),Z4414,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1818,(R Z5478 u22 22),Z1818,Z1818⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z6662 u46 46) u110 110),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3722,Z7448,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4586,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1987 101),Z5850,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2921 57),Z6801,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z685,Z3891,Z7739,Z685⟩,⟨Z1447,(R Z5038 u120 120),Z1447,Z1447⟩,⟨(R u108 Z2259 108),Z6132,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3124 57),(R (R Z6940 u46 46) u110 110),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,Z7140,(R u65 Z67 65)⟩,⟨Z826,Z4262,Z826,Z826⟩,⟨Z1622,(R Z5317 u22 22),Z1622,Z1622⟩,⟨Z2551,Z6534,Z2551,Z2551⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3578,(R Z7292 u128 128),(R u88 (R u72 Z393 72) 88)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4462,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u116 Z1854 116),(R Z5501 u22 22),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2740 101),(R Z6712 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z566,Z3784,(R (R Z7477 u46 46) u110 110),Z566⟩,⟨Z1352,(R Z4634 u120 120),Z1352,Z1352⟩,⟨(R Z2058 u120 120),Z5969,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2943 121),(R (R Z6850 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z726,Z4090,Z7771,Z726⟩,⟨Z1501,(R Z5090 u22 22),Z1501,Z1501⟩,⟨(R u108 Z2275 108),Z6203,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3176,Z6993,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,Z7170,(R u65 Z116 65)⟩,⟨(R (R Z906 u2 2) u22 22),(R Z4316 u22 22),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5414 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2582 116),(R (R Z6577 u46 46) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3620,(R Z7361 u128 128),(R u65 Z441 65)⟩,⟨(R u21 Z1161 21),Z4512,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1891 101),Z5692,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,Z6740,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z604 108),Z3825,(R (R Z7533 u46 46) u110 110),(R u108 Z604 108)⟩,⟨(R u91 Z1381 91),(R Z4678 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2137,Z6018,Z2137,Z2137⟩,⟨(R u121 Z2975 121),(R Z6883 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z760,(R Z4130 u22 22),(R (R (R Z7807 u46 46) u110 110) u128 128),Z760⟩,⟨Z1530,(R Z5134 u120 120),Z1530,Z1530⟩,⟨Z2385,(R (R Z6272 u46 46) u110 110),Z2385,Z2385⟩,⟨Z3251,(R (R Z7022 u46 46) u110 110),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3469,Z7205,(R u72 Z172 72)⟩,⟨(R u27 Z945 27),(R Z4360 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1761,(R Z5451 u22 22),Z1761,Z1761⟩,⟨(R u116 Z2626 116),Z6609,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z485 u2 2),Z3670,(R Z7396 u128 128),(R Z485 u2 2)⟩,⟨(R u88 Z1229 88),Z4542,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z1937 101),Z5751,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2852,(R (R Z6773 u46 46) u110 110),Z2852,Z2852⟩⟩,⟨⟨Z647,Z3861,(R Z7566 u128 128),Z647⟩,⟨(R u27 Z1400 27),(R Z4716 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2194 u44 44),Z6068,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6912,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z780,Z4166,(R Z7852 u128 128),Z780⟩,⟨Z1546,Z5171,Z1546,Z1546⟩,⟨Z2424,(R (R Z6326 u46 46) u110 110),Z2424,Z2424⟩,⟨Z3273,(R Z7052 u128 128),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,Z7119,(R u65 Z28 65)⟩,⟨(R u72 Z812 72),Z4226,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1586 91),(R Z5219 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2488,(R (R Z6380 u46 46) u110 110),Z2488,Z2488⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3538,Z7267,(R (R Z324 u5 5) u8 8)⟩,⟨(R u116 (R u88 Z1022 88) 116),Z4432,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨Z1831,(R Z5482 u22 22),Z1831,Z1831⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R Z6666 u46 46) u110 110),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3752,Z7453,(R u27 Z531 27)⟩,⟨Z1319,Z4598,Z1319,Z1319⟩,⟨(R u101 Z1998 101),(R Z5870 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2930 121),Z6830,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z702,Z4058,Z7745,Z702⟩,⟨(R u21 Z1467 21),Z5063,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2263 108),(R (R Z6146 u46 46) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3138 121),(R Z6945 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,(R (R Z7146 u46 46) u110 110),(R u65 Z71 65)⟩,⟨(R u1 Z840 1),Z4274,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1629,(R Z5324 u22 22),Z1629,Z1629⟩,⟨(R Z2562 u52 52),(R (R Z6546 u46 46) u110 110),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u72 Z397 72),Z3593,Z7310,(R u72 Z397 72)⟩,⟨(R u88 Z1133 88),Z4470,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1859 108),(R Z5506 u22 22),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2764,Z6717,Z2764,Z2764⟩⟩,⟨⟨Z577,Z3791,(R Z7482 u128 128),Z577⟩,⟨Z1356,Z4644,Z1356,Z1356⟩,⟨(R u57 Z2074 57),Z5990,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2947 57),(R Z6855 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z732,Z4102,(R (R Z7782 u46 46) u110 110),Z732⟩,⟨Z1507,(R Z5094 u22 22),Z1507,Z1507⟩,⟨(R u37 Z2291 37),Z6214,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3193,Z6999,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,Z7177,(R u65 Z126 65)⟩,⟨Z920,(R Z4326 u22 22),Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5429 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,Z6582,Z2586,Z2586⟩⟩,⟨⟨Z459,Z3639,Z7368,Z459⟩,⟨Z1167,Z4520,Z1167,Z1167⟩,⟨(R u101 Z1895 101),Z5715,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2813,(R Z6747 u128 128),Z2813,Z2813⟩⟩,⟨⟨(R u108 Z609 108),Z3830,(R (R Z7540 u46 46) u110 110),(R u108 Z609 108)⟩,⟨(R u91 Z1385 91),Z4686,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2142 u46 46),(R Z6026 u128 128),(R Z2142 u46 46),(R Z2142 u46 46)⟩,⟨(R u121 Z2979 121),Z6892,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z765,Z4138,Z7815,Z765⟩,⟨Z1534,Z5142,Z1534,Z1534⟩,⟨Z2392,(R Z6291 u128 128),Z2392,Z2392⟩,⟨(R Z3259 u128 128),Z7028,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3489,Z7210,(R u72 Z185 72)⟩,⟨(R u91 Z977 91),(R Z4368 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1773,(R Z5457 u22 22),Z1773,Z1773⟩,⟨Z2646,Z6618,Z2646,Z2646⟩⟩,⟨⟨Z501,Z3694,(R (R Z7405 u46 46) u110 110),Z501⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4550,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u37 Z1959 37),Z5773,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2856 u120 120),Z6782,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z668,Z3866,Z7700,Z668⟩,⟨(R u27 Z1404 27),Z4724,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2201 108),(R (R Z6080 u46 46) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z3074 u52 52),Z6918,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z787,(R Z4176 u120 120),Z787,Z787⟩,⟨Z1550,Z5177,Z1550,Z1550⟩,⟨Z2430,Z6339,Z2430,Z2430⟩,⟨Z3277,Z7068,Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41224 ok41224)
