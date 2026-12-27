import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s24502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139937992756) (lf 57349) (lf 57349)) (node (lf 7583834159) (lf 13153894451) (lf 7583834159) (lf 7583834159)) (node (lf 15101255881) (lf 1071978764487606352) (lf 15101255881) (lf 15101255881)) (lf 16980599005)) (node (node (lf 1171595) (lf 1080990367493259366) (lf 1171595) (lf 1171595)) (node (lf 33539064422427) (lf 6051198666989325418510) (lf 33539064422427) (lf 33539064422427)) (lf 140202699579551) (lf 3244301)) (node (node (lf 10404224882845061103626) (lf 1117015863360159840) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1614019) (lf 90170288537626) (lf 1614019) (lf 1614019)) (lf 16846266603) (lf 3424599)) (node (node (lf 125906229436579) (lf 9372062998708729348180) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449862223) (lf 891820483057057834) (lf 7449862223) (lf 7449862223)) (lf 1859795) (lf 1116999920173121560))) (node (node (node (lf 1597575) (lf 1080971125435793466) (lf 1597575) (lf 1597575)) (node (lf 93091568007182266614972436) (lf 16577708126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1117015867253227720) (lf 2089087)) (node (node (lf 1204243) (lf 963857192145567774) (lf 1204243) (lf 1204243)) (node (lf 68723570860085) (lf 103363622961166) (lf 68723570860085) (lf 68723570860085)) (lf 1843421) (lf 3195163)) (node (node (lf 121508719730843) (lf 8264925058224903012382) (lf 121508719730843) (lf 121508719730843)) (node (lf 56630687899719) (lf 8191246166121964421146) (lf 56630687899719) (lf 56630687899719)) (lf 139104127590605) (lf 3457381)) (node (node (lf 11745435815) (lf 846775145766289422) (lf 11745435815) (lf 11745435815)) (node (lf 6107603027) (lf 1071977664975962154) (lf 6107603027) (lf 6107603027)) (lf 16712114405) (lf 131954482839664))) (node (node (node (lf 1613957) (lf 1026930679290298440) (lf 1613957) (lf 1613957)) (node (lf 2023609) (lf 8191093036038052151308) (lf 2023609) (lf 2023609)) (lf 14967070875) (lf 17114833137)) (node (node (lf 99516071190675) (lf 1144006674798854184) (lf 99516071190675) (lf 99516071190675)) (node (lf 1135012671898730652) (lf 8781713106670514438158) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 130307497681093) (lf 3424565)) (node (node (lf 52228882915351) (lf 8412670153098246389800) (lf 52228882915351) (lf 52228882915351)) (node (lf 1646791) (lf 999889283538305060) (lf 1646791) (lf 1646791)) (lf 110621361578709332299202606) (lf 3449251)) (node (node (lf 352269) (lf 135800692228132) (lf 352269) (lf 352269)) (node (lf 12544308438262509764628) (lf 891820483728162884) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2023639) (lf 1080971123556745246))) (node (node (node (lf 13356032135) (lf 1035945575126450262) (lf 13356032135) (lf 13356032135)) (node (lf 4362543129) (lf 8707745985290935238668) (lf 4362543129) (lf 4362543129)) (lf 8265136760400524181660) (lf 16712081601)) (node (node (lf 10671562903) (lf 1144016570403504186) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 8781496937186935144468) (lf 12819325087) (lf 12819325087)) (lf 13208400242012121219110) (lf 3457353)) (node (node (lf 158333969612824) (lf 8855392014166615818286) (lf 158333969612824) (lf 158333969612824)) (node (lf 1794187) (lf 999889283538616356) (lf 1794187) (lf 1794187)) (lf 7584194641) (lf 13087506443)) (node (node (lf 3154436111) (lf 120958292295722) (lf 3154436111) (lf 3154436111)) (node (lf 52232641470535) (lf 13288210502) (lf 52232641470535) (lf 52232641470535)) (lf 16980599003) (lf 1135014319756378152)))) (node (node (node (node (lf 286727) (lf 1026927929504596020) (lf 286727) (lf 286727)) (node (lf 7583834153) (lf 1112518863486812228) (lf 7583834153) (lf 7583834153)) (node (lf 14430052505) (lf 8781650099156684619868) (lf 14430052505) (lf 14430052505)) (lf 139105067049149)) (node (node (lf 13758603405) (lf 1117024662070427760) (lf 13758603405) (lf 13758603405)) (node (lf 138001528627387) (lf 7305604285601620901902) (lf 138001528627387) (lf 138001528627387)) (lf 9371954918371161129118) (lf 3211535)) (node (node (lf 102815008792731) (lf 1117019161895043174) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 891797393312661530) (lf 1613893) (lf 1613893)) (lf 62129722712165) (lf 3195229)) (node (node (lf 810740302977712260) (lf 9372081032898448162936) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 16040714439) (lf 1062957271447273514) (lf 16040714439) (lf 16040714439)) (lf 2007157) (lf 107213659275304))) (node (node (node (lf 1597603) (lf 954870336271843392) (lf 1597603) (lf 1597603)) (node (lf 134702859460773) (lf 78074720927756) (lf 134702859460773) (lf 134702859460773)) (lf 1117015867253129368) (lf 14093884496544902398014)) (node (node (lf 5570256915) (lf 1134993977985957918) (lf 5570256915) (lf 5570256915)) (node (lf 8389140541) (lf 8781532962685419290638) (lf 8389140541) (lf 8389140541)) (lf 15504023779) (lf 3178785)) (node (node (lf 121508719730829) (lf 9150539910550412492830) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489772093634) (lf 999883785980477466) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1135039063399416012) (lf 3162479)) (node (node (lf 15503581351) (lf 990890333842407438) (lf 15503581351) (lf 15503581351)) (node (lf 14295916691) (lf 15972810794) (lf 14295916691) (lf 14295916691)) (lf 16980549813) (lf 139651064234110))) (node (node (node (lf 11074183301) (lf 1135017070347386952) (lf 11074183301) (lf 11074183301)) (node (lf 1564839) (lf 891789696731267084) (lf 1564839) (lf 1564839)) (lf 1810525) (lf 17114800353)) (node (node (lf 117110136316053) (lf 1008901984512376878) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592315) (lf 7231862348601457147924) (lf 4362592315) (lf 4362592315)) (lf 134706081079461) (lf 3408183)) (node (node (lf 122606218076303) (lf 9298167911833444024360) (lf 122606218076303) (lf 122606218076303)) (node (lf 12175328519692063621130) (lf 7305757420083579682852) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140203773485287) (lf 3187075)) (node (node (lf 7315218469) (lf 98417297195044) (lf 7315218469) (lf 7315218469)) (node (lf 121510330785989) (lf 13153992772) (lf 121510330785989) (lf 121510330785989)) (lf 206716307161144) (lf 878297596123529256))) (node (node (node (lf 11342651527) (lf 1144031966183538774) (lf 11342651527) (lf 11342651527)) (node (lf 8120639513) (lf 8781541968785162420236) (lf 8120639513) (lf 8120639513)) (lf 9298167940976408625308) (lf 1144052860462170304)) (node (node (lf 14429642887) (lf 1144024266984898632) (lf 14429642887) (lf 14429642887)) (node (lf 17114325151) (lf 8707754996888236507156) (lf 17114325151) (lf 17114325151)) (lf 1108016365720846502) (lf 3342667)) (node (node (lf 2885984291) (lf 8855446057362144362542) (lf 2885984291) (lf 2885984291)) (node (lf 15906480325) (lf 8781641061171104284708) (lf 15906480325) (lf 15906480325)) (lf 1007715) (lf 878288798956634136)) (node (node (lf 131404458745999) (lf 130853897093162) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248573974) (lf 8707854103567829532742) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114816699) (lf 900827139535339566)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320561684532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482931) (lf 16577511494) (lf 1482931) (lf 1482931)) (node (lf 15101239449) (lf 130856782774366) (lf 15101239449) (lf 15101239449)) (lf 16980484317)) (node (node (lf 9961593097067773902854) (lf 1144050657881211000) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1126004373065261234) (lf 846754799298101262) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 53332690051153) (lf 3326223)) (node (node (lf 8043618172539944263818) (lf 1144046257217454192) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11953940559313576148996) (lf 1062934181702877210) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584194661) (lf 3162463)) (node (node (lf 1026919682161262724) (lf 1112511163147206668) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714383) (lf 1062958370958917674) (lf 16040714383) (lf 16040714383)) (lf 8121131061) (lf 107215269888064))) (node (node (node (lf 2483134469) (lf 1035935129564659776) (lf 2483134469) (lf 2483134469)) (node (lf 9002839869819446395028) (lf 81373255860236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241869851) (lf 17114816703)) (node (node (lf 14161207443) (lf 900812294920405032) (lf 14161207443) (lf 14161207443)) (node (lf 103916399665309) (lf 8781541969884674048014) (lf 103916399665309) (lf 103916399665309)) (lf 15772442787) (lf 3326241)) (node (node (lf 990895282651873420) (lf 7084360464600666636328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466157489704943750) (lf 8781650062872800903194) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826572574827) (lf 3359091)) (node (node (lf 1333096278779019300) (lf 882803943187972116) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8043744303020015894674) (lf 8117459208518689669180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9298276040562678857908) (lf 878304192522305566))) (node (node (node (lf 4764852231) (lf 1026937276360065108) (lf 4764852231) (lf 4764852231)) (node (lf 2023591) (lf 9395585036) (lf 2023591) (lf 2023591)) (lf 1567320846489067610) (lf 17114603713)) (node (node (lf 7822230220957885309074) (lf 1135002774078980142) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8523341883) (lf 8707601874500905631764) (lf 8523341883) (lf 8523341883)) (lf 1099008066820260004) (lf 3547567)) (node (node (lf 999886538786652302) (lf 7379535394676855488558) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1925325) (lf 882795692287361060) (lf 1925325) (lf 1925325)) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 892965) (lf 1112511164757819428) (lf 892965) (lf 892965)) (node (lf 14832803989) (lf 120959433146436) (lf 14832803989) (lf 14832803989)) (lf 2056315) (lf 900827139132686376))) (node (node (node (lf 1646745) (lf 1117015865977405536) (lf 1646745) (lf 1646745)) (node (lf 16711622837) (lf 8191345237617185357836) (lf 16711622837) (lf 16711622837)) (lf 69825498701855) (lf 1135043461647171776)) (node (node (lf 10268893333) (lf 1117009266290393172) (lf 10268893333) (lf 10268893333)) (node (lf 12953575613) (lf 1062930883168305172) (lf 12953575613) (lf 12953575613)) (lf 7449976939) (lf 3260753)) (node (node (lf 1017911383462019235) (lf 9298185929530488422446) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15906480269) (lf 129753378816036) (lf 15906480269) (lf 15906480269)) (lf 2056437) (lf 878307490654584856)) (node (node (lf 130854635823246) (lf 16577429564) (lf 130854635823246) (lf 130854635823246)) (node (lf 14967038151) (lf 8781650087062056714310) (lf 14967038151) (lf 14967038151)) (lf 68727731888189) (lf 1026927929101942830)))) (node (node (node (node (lf 1597573) (lf 954870335869190202) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 129754385449040) (lf 1482805) (lf 1482805)) (lf 16711950537) (lf 139104664527037)) (node (node (lf 13892837519) (lf 756691609286148126) (lf 13892837519) (lf 13892837519)) (node (lf 35738222026805) (lf 990869989521440782) (lf 35738222026805) (lf 35738222026805)) (lf 1585320401457348688) (lf 3375385)) (node (node (lf 103914386186389) (lf 6862945487022662680606) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412634141899923931268) (lf 107762474844186) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057873125) (lf 3342687)) (node (node (lf 6912548903) (lf 16577036300) (lf 6912548903) (lf 6912548903)) (node (lf 1513271052884099144) (lf 655402) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 7852564565) (lf 117660831678550))) (node (node (node (lf 4630814725) (lf 1144021520621748288) (lf 4630814725) (lf 4630814725)) (node (lf 1515699) (lf 84671790792716) (lf 1515699) (lf 1515699)) (lf 16846135515) (lf 140204578824415)) (node (node (lf 46732801155093) (lf 1026913084487008296) (lf 46732801155093) (lf 46732801155093)) (node (lf 139101174472861) (lf 122055320911886) (lf 139101174472861) (lf 139101174472861)) (lf 64328208785445) (lf 3211569)) (node (node (lf 6375596059) (lf 8412553059507934543912) (lf 6375596059) (lf 6375596059)) (node (lf 180324806475844) (lf 882795691481841700) (lf 180324806475844) (lf 180324806475844)) (lf 69826438291503) (lf 3252619)) (node (node (lf 3959808043) (lf 16577101844) (lf 3959808043) (lf 3959808043)) (node (lf 51132995510293) (lf 120958896275516) (lf 51132995510293) (lf 51132995510293)) (lf 974935) (lf 963877533244899358))) (node (node (node (lf 1630343) (lf 1135023667417153620) (lf 1630343) (lf 1630343)) (node (lf 3825639465) (lf 103363488743436) (lf 3825639465) (lf 3825639465)) (lf 123709890928797) (lf 16980517089)) (node (node (lf 1237015) (lf 1008908581582143546) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 1062930883167993876) (lf 12953575599) (lf 12953575599)) (lf 1099008066820014244) (lf 3260741)) (node (node (lf 4362330137) (lf 7379562416274619760686) (lf 4362330137) (lf 4362330137)) (node (lf 1925327) (lf 8117459195324550135844) (lf 1925327) (lf 1925327)) (lf 1974385) (lf 3383707)) (node (node (lf 7315365901) (lf 1112518861339328548) (lf 7315365901) (lf 7315365901)) (node (lf 134705007206597) (lf 8781650085962545086532) (lf 134705007206597) (lf 134705007206597)) (lf 8523833435) (lf 1026927928699289640))) (node (node (node (lf 122891) (lf 1080989267981631588) (lf 122891) (lf 122891)) (node (lf 12416524441) (lf 122055186694156) (lf 12416524441) (lf 12416524441)) (lf 105785658228184424664186958) (lf 3547567)) (node (node (lf 1253525) (lf 1080981568782991446) (lf 1253525) (lf 1253525)) (node (lf 565315) (lf 130851816718356) (lf 565315) (lf 565315)) (lf 7449960491) (lf 3227987)) (node (node (lf 55528894308389) (lf 8855446060660679245876) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465167) (lf 990895278289027114) (lf 5436465167) (lf 5436465167)) (lf 2056439) (lf 1008913529116033048)) (node (node (lf 532527) (lf 135802840023108) (lf 532527) (lf 532527)) (node (lf 15101255893) (lf 14764703824) (lf 15101255893) (lf 15101255893)) (lf 14020088513050675216444) (lf 1135014320159031342))))) (node (node (node (node (node (lf 90117) (lf 954870335466537012) (lf 90117) (lf 90117)) (node (lf 532521) (lf 13154803780) (lf 532521) (lf 532521)) (node (lf 16711950551) (lf 15838576720) (lf 16711950551) (lf 16711950551)) (lf 16980598973)) (node (node (lf 1269899) (lf 1117019164512288870) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550665770) (lf 7305577264003856629774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9371954918371161194702) (lf 3260685)) (node (node (lf 10404368998033136959498) (lf 1135030261869674592) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1630403) (lf 8707601877799440515098) (lf 1630403) (lf 1630403)) (lf 16040943843) (lf 3473751)) (node (node (lf 125906229469349) (lf 8855464099248444571744) (lf 125906229469349) (lf 125906229469349)) (node (lf 6375989263) (lf 990899676335603754) (lf 6375989263) (lf 6375989263)) (lf 1859763) (lf 1135014318682636312))) (node (node (node (lf 1597579) (lf 1116999922454822970) (lf 1597579) (lf 1597579)) (node (lf 103916265447573) (lf 16577822828) (lf 103916265447573) (lf 103916265447573)) (lf 1008923978503880856) (lf 69827243663455)) (node (node (lf 1812111379) (lf 1008893188419354654) (lf 1812111379) (lf 1812111379)) (node (lf 8389107771) (lf 8781496933888400261134) (lf 8389107771) (lf 8389107771)) (lf 1859683) (lf 3244315)) (node (node (lf 103914386137229) (lf 8412499010814847860766) (lf 103914386137229) (lf 103914386137229)) (node (lf 47833655336967) (lf 108861986488346) (lf 47833655336967) (lf 47833655336967)) (lf 9298240007368016167116) (lf 3359079)) (node (node (lf 11342766215) (lf 882803942785318926) (lf 11342766215) (lf 11342766215)) (node (lf 102157552558725185994768402) (lf 14898937898) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712114357) (lf 136352529350776))) (node (node (node (lf 10000375941) (lf 1035937878545055816) (lf 10000375941) (lf 10000375941)) (node (lf 1564851) (lf 90169349013516) (lf 1564851) (lf 1564851)) (lf 14698569883) (lf 17114833121)) (node (node (lf 99516339658901) (lf 837765198671986734) (lf 99516339658901) (lf 99516339658901)) (node (lf 1135011022429913244) (lf 693635711844433940) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 130307497681061) (lf 3473717)) (node (node (lf 52228882915343) (lf 9298113868637915480104) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646789) (lf 11006197796) (lf 1646789) (lf 1646789)) (lf 140203907735783) (lf 3473785)) (node (node (lf 892971) (lf 846775147242684452) (lf 892971) (lf 892971)) (node (lf 14832804051) (lf 108864805060676) (lf 14832804051) (lf 14832804051)) (lf 2039929) (lf 1116999920575774750))) (node (node (node (lf 1253511) (lf 1080981571400237142) (lf 1253511) (lf 1253511)) (node (lf 8120705081) (lf 8781532961585907662860) (lf 8120705081) (lf 8120705081)) (lf 9298167940976811344028) (lf 16711950529)) (node (node (lf 14429659287) (lf 1008911880117026880) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 107762072190996) (lf 17114325179) (lf 17114325179)) (lf 131407143526599) (lf 3490121)) (node (node (lf 158336117096472) (lf 9298113871936450363438) (lf 158336117096472) (lf 158336117096472)) (node (lf 1925259) (lf 11006509092) (lf 1925259) (lf 1925259)) (lf 16175194349) (lf 126456924258315)) (node (node (lf 7449468943) (lf 122057803939882) (lf 7449468943) (lf 7449468943)) (node (lf 52232641372183) (lf 1071965570347958342) (lf 52232641372183) (lf 52232641372183)) (lf 16980598971) (lf 1144021519011135528)))) (node (node (node (node (lf 548871) (lf 1035935128759353396) (lf 548871) (lf 548871)) (node (lf 1369155863667130408) (lf 1112519962998456388) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16711868569) (lf 129757136912476) (lf 16711868569) (lf 16711868569)) (lf 16980549869)) (node (node (lf 918820095354028164) (lf 1135039060579942512) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 138001394393243) (lf 84671925010446) (lf 138001394393243) (lf 138001394393243)) (lf 9371954918370892693662) (lf 3244303)) (node (node (lf 120407060603027) (lf 1135033560404557926) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 84667764391962) (lf 55531042054213) (lf 55531042054213)) (lf 68727060930667) (lf 3244381)) (node (node (lf 1026919682362613922) (lf 1112470481216372748) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13893165199) (lf 1071964470836232234) (lf 13893165199) (lf 13893165199)) (lf 8389599349) (lf 107214061928494))) (node (node (node (lf 7158066364012550996100) (lf 963877535526600768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936804533563976614036) (lf 8707502790911056789516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1117015867118911640) (lf 14093884494345342271550)) (node (node (lf 10134659219) (lf 1144001177240715294) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 8191246159524894654478) (lf 8389107765) (lf 8389107765)) (lf 15369789603) (lf 3211553)) (node (node (lf 846763051944411276) (lf 8855446048566051340318) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7896134315035445444742) (lf 10335420442) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1135037413930598604) (lf 3285391)) (node (node (lf 15503515783) (lf 16577052686) (lf 15503515783) (lf 15503515783)) (node (lf 14698602707) (lf 1071986461069115434) (lf 14698602707) (lf 14698602707)) (lf 16443547861) (lf 878294296917508126))) (node (node (node (lf 13221666949) (lf 1144024269602144328) (lf 13221666949) (lf 13221666949)) (node (lf 1564823) (lf 76971182997516) (lf 1564823) (lf 1564823)) (lf 68725987057749) (lf 17114800321)) (node (node (lf 117110136348821) (lf 1026916383021891630) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523358271) (lf 7305649324896429572116) (lf 8523358271) (lf 8523358271)) (lf 130307497435301) (lf 3522871)) (node (node (lf 122606218043535) (lf 9298185926231953539112) (lf 122606218043535) (lf 122606218043535)) (node (lf 1695949) (lf 8117414159328276348964) (lf 1695949) (lf 1695949)) (lf 140203773452463) (lf 3219847)) (node (node (lf 7315218445) (lf 135800692539428) (lf 7315218445) (lf 7315218445)) (node (lf 117112149942421) (lf 1062957271447371844) (lf 117112149942421) (lf 117112149942421)) (lf 2040053) (lf 878300894658461736))) (node (node (node (lf 1253509) (lf 1026943873429831776) (lf 1253509) (lf 1253509)) (node (lf 12953526453) (lf 990868890010124300) (lf 12953526453) (lf 12953526453)) (lf 1826911) (lf 1144052860462039232)) (node (node (lf 7895918115861830975622) (lf 1008922875233304660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581121) (lf 8781541973183208931348) (lf 1581121) (lf 1581121)) (lf 1108012517094375590) (lf 3178833)) (node (node (lf 2886000675) (lf 9150593962542034059310) (lf 2886000675) (lf 2886000675)) (node (lf 13758931085) (lf 122056797306916) (lf 13758931085) (lf 13758931085)) (lf 1007699) (lf 878294296514854936)) (node (node (lf 104465350049934) (lf 882808893070671932) (lf 104465350049934) (lf 104465350049934)) (node (lf 14967038163) (lf 8781641079862801956934) (lf 14967038163) (lf 14967038163)) (lf 9372081034554964132026) (lf 954870335063883822)))) (node (node (node (node (lf 1106053) (lf 1144021519816441908) (lf 1106053) (lf 1106053)) (node (lf 1532083) (lf 1112519963132674118) (lf 1532083) (lf 1532083)) (node (lf 16711852233) (lf 130857722298476) (lf 16711852233) (lf 16711852233)) (lf 16980484285)) (node (node (lf 9961593105863866925062) (lf 1144052856904466556) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9224227824150620029082) (lf 882783596853936142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6510338141) (lf 3195157)) (node (node (lf 8043618171440365453450) (lf 1135043456009207928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 7231970438291049119770) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8389533805) (lf 3211615)) (node (node (lf 1026919682362613892) (lf 9395658764) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 62128917192777) (lf 1071965570347876394) (lf 62128917192777) (lf 62128917192777)) (lf 8389566565) (lf 109961632899144))) (node (node (node (lf 4630618117) (lf 1080971125838446656) (lf 4630618117) (lf 4630618117)) (node (lf 9002857884217955877012) (lf 8707529812508821061644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6376087579) (lf 17114718431)) (node (node (lf 14161240211) (lf 954855490448949288) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021021) (lf 9530114062) (lf 139100906021021) (lf 139100906021021)) (lf 1876069) (lf 3227943)) (node (node (lf 990895282651824268) (lf 7379535391378320605224) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1646665) (lf 129752707727386) (lf 1646665) (lf 1646665)) (lf 69826572574823) (lf 3391859)) (node (node (lf 11342766245) (lf 81369229582356) (lf 11342766245) (lf 11342766245)) (node (lf 1744981) (lf 108864268189756) (lf 1744981) (lf 1744981)) (lf 991351) (lf 878307491057238046))) (node (node (node (lf 1171591) (lf 1035944475614822484) (lf 1171591) (lf 1171591)) (node (lf 2023575) (lf 1062926485121482764) (lf 2023575) (lf 2023575)) (lf 1567320846287716436) (lf 16980582641)) (node (node (lf 7822230218758660702340) (lf 1144009973333737518) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341871) (lf 8781388850795878055956) (lf 8523341871) (lf 8523341871)) (lf 1062975421309026468) (lf 3178821)) (node (node (lf 999903581552459926) (lf 8264979110216524578862) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1679499) (lf 8117450188125295378468) (lf 1679499) (lf 1679499)) (lf 9372026984762365821102) (lf 3441021)) (node (node (lf 499725) (lf 12013830180) (lf 499725) (lf 499725)) (node (lf 16443416773) (lf 8781641078763290329156) (lf 16443416773) (lf 16443416773)) (lf 8523849851) (lf 954870334661230632))) (node (node (node (lf 1646761) (lf 1135030264486920288) (lf 1646761) (lf 1646761)) (node (lf 12953526441) (lf 120955675049996) (lf 12953526441) (lf 12953526441)) (lf 69825364451415) (lf 3195139)) (node (node (lf 10268893333) (lf 1135023664799907924) (lf 10268893333) (lf 10268893333)) (node (lf 12953559225) (lf 8707854076080038838292) (lf 12953559225) (lf 12953559225)) (lf 7315742763) (lf 3293521)) (node (node (lf 1351717) (lf 9371972905825460846638) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 130852890460196) (lf 5436465223) (lf 5436465223)) (lf 2007267) (lf 900827138058944536)) (node (node (lf 1071961176664227982) (lf 891820490371940420) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967038103) (lf 129755660517446) (lf 14967038103) (lf 14967038103)) (lf 68726792364093) (lf 1035935128356700206)))) (node (node (node (node (lf 1138823) (lf 1008913531397734458) (lf 1138823) (lf 1138823)) (node (lf 33538661720085) (lf 14764703795) (lf 33538661720085) (lf 33538661720085)) (lf 15101141145) (lf 139104664395965)) (node (node (lf 7600842271574514024582) (lf 783713207050420254) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362575931) (lf 9529802766) (lf 4362575931) (lf 4362575931)) (lf 15101321437) (lf 3408153)) (node (node (lf 121506572230805) (lf 8855193846986918133790) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670170696942895236) (lf 8707745992987516633114) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104396091627) (lf 3490145)) (node (node (lf 6912598055) (lf 806225706689396750) (lf 6912598055) (lf 6912598055)) (node (lf 1513271053890756686) (lf 129749620490282) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7852564533) (lf 123155772432480))) (node (node (node (lf 1155205) (lf 954873085252239432) (lf 1155205) (lf 1155205)) (node (lf 1564857) (lf 738667307521572876) (lf 1564857) (lf 1564857)) (lf 14832853147) (lf 140204578824383)) (node (node (lf 10182981044251920580612) (lf 1035920283741765672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139100905971869) (lf 8781650056275731136526) (lf 139100905971869) (lf 139100905971869)) (lf 13134604257418382426180) (lf 3309873)) (node (node (lf 2080563215) (lf 9150422822457658785832) (lf 2080563215) (lf 2080563215)) (node (lf 180325276262468) (lf 891802890870800420) (lf 180325276262468) (lf 180325276262468)) (lf 110621361578709332567834702) (lf 3375481)) (node (node (lf 90068884532267569981440010) (lf 98416625795098) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327135043605) (lf 122058407919676) (lf 64327135043605) (lf 64327135043605)) (lf 2040055) (lf 1008913529518686238))) (node (node (node (lf 10134610055) (lf 1144030866671910996) (lf 10134610055) (lf 10134610055)) (node (lf 3825639449) (lf 882782498147827724) (lf 3825639449) (lf 3825639449)) (lf 139103322218653) (lf 16980517057)) (node (node (lf 2080579607) (lf 1080966175620202554) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 1071938082556952596) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 3342661)) (node (node (lf 6509813785) (lf 8855337970971087274030) (lf 6509813785) (lf 6509813785)) (node (lf 1794243) (lf 108862657576996) (lf 1794243) (lf 1794243)) (lf 62129856946257) (lf 3408255)) (node (node (lf 1433647) (lf 107764152565802) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 129755526299716) (lf 134704470204565) (lf 134704470204565)) (lf 8523833403) (lf 1035935127954047016))) (node (node (node (lf 221195) (lf 1117018065000661092) (lf 221195) (lf 221195)) (node (lf 16711622809) (lf 8781650055176219508748) (lf 16711622809) (lf 16711622809)) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 12416393365) (lf 1144031963566293078) (lf 12416393365) (lf 12416393365)) (node (lf 581699) (lf 7305649328194964455450) (lf 581699) (lf 581699)) (lf 8255266859) (lf 3391829)) (node (node (lf 6778429477) (lf 9150666023434607001652) (lf 6778429477) (lf 6778429477)) (node (lf 6375989319) (lf 12616957994) (lf 6375989319) (lf 6375989319)) (lf 2023635) (lf 1026927927625547800)) (node (node (lf 925743) (lf 990899682174271556) (lf 925743) (lf 925743)) (node (lf 14430150857) (lf 1062970465587003472) (lf 14430150857) (lf 14430150857)) (lf 14020088513050138345532) (lf 1144021519413788718))))) (node (node (node (node (node (lf 155653) (lf 963877534721294388) (lf 155653) (lf 155653)) (node (lf 925737) (lf 16577495108) (lf 925737) (lf 925737)) (node (lf 15101255833) (lf 15972810832) (lf 15101255833) (lf 15101255833)) (lf 139105067180253)) (node (node (lf 1155085) (lf 1135033563021803622) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 81373390077966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8265145767599913156766) (lf 3326221)) (node (node (lf 10404369013426501148682) (lf 1144037461124431968) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1728707) (lf 8781388854094412939290) (lf 1728707) (lf 1728707)) (lf 16846282987) (lf 3490135)) (node (node (lf 125905424130181) (lf 9150666047623862812768) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449731087) (lf 999906875724562474) (lf 7449731087) (lf 7449731087)) (lf 1728691) (lf 1144021517937393688))) (node (node (node (lf 1335443) (lf 1135014320964337722) (lf 1335443) (lf 1335443)) (node (lf 101716973625493) (lf 16577839214) (lf 101716973625493) (lf 101716973625493)) (lf 1117015867253227672) (lf 14093884496544902529118)) (node (node (lf 5570207763) (lf 1026907586928869406) (lf 5570207763) (lf 5570207763)) (node (lf 4362575925) (lf 8191237152325639897102) (lf 4362575925) (lf 4362575925)) (lf 6913040483) (lf 3277083)) (node (node (lf 121506572181645) (lf 9297942726354516951070) (lf 121506572181645) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 8707755000186771390490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1135039063399416036) (lf 3457383)) (node (node (lf 15503532199) (lf 891811142040076302) (lf 15503532199) (lf 15503532199)) (node (lf 14430150867) (lf 1062971565098647594) (lf 14430150867) (lf 14430150867)) (lf 16980549861) (lf 138548935098379))) (node (node (node (lf 11074117765) (lf 1080973874818842696) (lf 11074117765) (lf 11074117765)) (node (lf 1466535) (lf 8781388846397831544844) (lf 1466535) (lf 1466535)) (lf 16846119067) (lf 17114833089)) (node (node (lf 117108525703317) (lf 954858788983832622) (lf 117108525703317) (lf 117108525703317)) (node (lf 1135012671898681500) (lf 8781343814799604269076) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 125909316706469) (lf 3522869)) (node (node (lf 87421577519247) (lf 8412724196293774934056) (lf 87421577519247) (lf 87421577519247)) (node (lf 745551) (lf 1062939679261016100) (lf 745551) (lf 745551)) (lf 132507192058031) (lf 3506553)) (node (node (lf 4093992997) (lf 882803944261713956) (lf 4093992997) (lf 4093992997)) (node (lf 14295916741) (lf 8781541999571487998020) (lf 14295916741) (lf 14295916741)) (lf 206716307161204) (lf 1135014319085289502))) (node (node (node (lf 1384583) (lf 1117010368419266646) (lf 1384583) (lf 1384583)) (node (lf 3825541145) (lf 108861046964236) (lf 3825541145) (lf 3825541145)) (lf 9298167940976811278492) (lf 16175079617)) (node (node (lf 14429642899) (lf 1008916278163537992) (lf 14429642899) (lf 14429642899)) (node (lf 12819226783) (lf 8707745989688981749780) (lf 12819226783) (lf 12819226783)) (lf 131407143297191) (lf 3162443)) (node (node (lf 158336117375006) (lf 9371900848231422787630) (lf 158336117375006) (lf 158336117375006)) (node (lf 8634058124478226382986) (lf 8191345250811324891172) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16175186156) (lf 138551552344075)) (node (node (lf 61026049810447) (lf 1466410) (lf 61026049810447) (lf 61026049810447)) (node (lf 12618104422856248672278) (lf 8191345269503022563398) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816747) (lf 878300895061114926)))) (node (node (node (node (lf 286739) (lf 1080971125033140276) (lf 286739) (lf 286739)) (node (lf 434227) (lf 108863664291910) (lf 434227) (lf 434227)) (node (lf 15101239497) (lf 130856648556636) (lf 15101239497) (lf 15101239497)) (lf 16980549853)) (node (node (lf 1171471) (lf 1144046259834699888) (lf 1171471) (lf 1171471)) (node (lf 138001528610971) (lf 7305649321597894688782) (lf 138001528610971) (lf 138001528610971)) (lf 9371950412022486253726) (lf 3260687)) (node (node (lf 6862900449933387776138) (lf 1117024659453182064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11953940565910847266882) (lf 999883785980166170) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 68726792478821) (lf 3277149)) (node (node (lf 1026913085091496068) (lf 98415686582284) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16040845519) (lf 990900775847247914) (lf 16040845519) (lf 16040845519)) (lf 8121131109) (lf 107214464581684))) (node (node (node (lf 1089541) (lf 1008913531800387648) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424759972) (lf 6936642381429482881036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1794139) (lf 17114816751)) (node (node (lf 10403094675) (lf 783718704608559144) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187765) (lf 108861181181966) (lf 106115557187765) (lf 106115557187765)) (lf 15772475619) (lf 3277089)) (node (node (lf 990878240020267148) (lf 9150611968144450551838) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 1062934181703188506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135039063399366860) (lf 3309935)) (node (node (lf 8486285992611741450374) (lf 806234503185203220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134419) (lf 107764756545596) (lf 14430134419) (lf 14430134419)) (lf 16443547829) (lf 878297595452440606))) (node (node (node (lf 13221798021) (lf 963886881576763476) (lf 13221798021) (lf 13221798021)) (node (lf 2023615) (lf 990868890009813004) (lf 2023615) (lf 2023615)) (lf 12839492374438441861204) (lf 17114734817)) (node (node (lf 6641530511650192507012) (lf 1080959578550435886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228341807) (lf 738671708118220820) (lf 4228341807) (lf 4228341807)) (lf 134705543946405) (lf 3359035)) (node (node (lf 122608365592719) (lf 9298275998224501112872) (lf 122608365592719) (lf 122608365592719)) (node (lf 1679555) (lf 103365099356196) (lf 1679555) (lf 1679555)) (lf 9372026984762366017742) (lf 3375485)) (node (node (lf 499749) (lf 990890335318802468) (lf 499749) (lf 499749)) (node (lf 14832804037) (lf 1071964470836330564) (lf 14832804037) (lf 14832804037)) (lf 16712114361) (lf 878304193193394216))) (node (node (node (lf 1646725) (lf 1035951072684589152) (lf 1646725) (lf 1646725)) (node (lf 12416622761) (lf 999876089399083020) (lf 12416622761) (lf 12416622761)) (lf 69825498701911) (lf 1144052859925168320)) (node (node (lf 1253401) (lf 1026937273742819412) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 999880487445594132) (lf 532543) (lf 532543)) (lf 9076870067985174806694) (lf 3211601)) (node (node (lf 11208532131) (lf 9298167915131978907694) (lf 11208532131) (lf 11208532131)) (node (lf 15906611405) (lf 8707863092075386617892) (lf 15906611405) (lf 15906611405)) (lf 111830139851395718072385586) (lf 878300893584719896)) (node (node (lf 130854635823270) (lf 1112496872717058108) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430134471) (lf 122059079008326) (lf 14430134471) (lf 14430134471)) (lf 2072701) (lf 963877534318641198)))) (node (node (node (node (lf 1204357) (lf 878307492936286266) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 1466448) (lf 1466531) (lf 1466531)) (lf 14295834777) (lf 16980353213)) (node (node (lf 9961593105864873598986) (lf 864776900563173400) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1126004372998078618) (lf 891790796242894862) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6510338129) (lf 3277077)) (node (node (lf 8043618172539877081226) (lf 1144050655263965304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377247941) (lf 882790194729222170) (lf 125908377247941) (lf 125908377247941)) (lf 8389501029) (lf 3277151)) (node (node (lf 1368103) (lf 12013633548) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078771784) (lf 120952453726250) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8389566549) (lf 109964250284104))) (node (node (node (lf 2483200005) (lf 1116999922857476160) (lf 2483200005) (lf 2483200005)) (node (lf 516135) (lf 693631311247785996) (lf 516135) (lf 516135)) (lf 14967087323) (lf 17114718399)) (node (node (lf 7748434236364146507923) (lf 963862689703706664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557138589) (lf 1062927584633421838) (lf 106115557138589) (lf 106115557138589)) (lf 55531981545509) (lf 3457321)) (node (node (lf 1302559) (lf 7822257249148155150376) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 130852219371546) (lf 44535120453701) (lf 44535120453701)) (lf 62129856897071) (lf 3473779)) (node (node (lf 12416524453) (lf 81371847065620) (lf 12416524453) (lf 12416524453)) (node (lf 51132995625029) (lf 8781541995173441486908) (lf 51132995625029) (lf 51132995625029)) (lf 1040503) (lf 900827138461597726))) (node (node (node (lf 1237127) (lf 1080980471888609364) (lf 1237127) (lf 1237127)) (node (lf 9076653869361316282518) (lf 1071933684510441484) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1567320846489067604) (lf 16980582625)) (node (node (lf 7822230220957683957892) (lf 954862087518715956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341855) (lf 891794094777778196) (lf 8523341855) (lf 8523341855)) (lf 1099004218327990436) (lf 3195205)) (node (node (lf 999903581552459918) (lf 8412553062806469427246) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1695939) (lf 107763145932836) (lf 1695939) (lf 1695939)) (lf 9372026984762097385646) (lf 3539325)) (node (node (lf 892989) (lf 16577232932) (lf 892989) (lf 892989)) (node (lf 14295802005) (lf 122058944790596) (lf 14295802005) (lf 14295802005)) (lf 8389615675) (lf 963877533915988008))) (node (node (node (lf 900812294652477572) (lf 1144037463741677664) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 12953526425) (lf 8707854071681992327180) (lf 12953526425) (lf 12953526425)) (lf 69825364418639) (lf 3227907)) (node (node (lf 1253527) (lf 1144030864054665300) (lf 1253527) (lf 1253527)) (node (lf 106115624304824) (lf 122055723565076) (lf 106115624304824) (lf 106115624304824)) (lf 7449960547) (lf 3342673)) (node (node (lf 3557105701) (lf 9298276001523035996206) (lf 3557105701) (lf 3557105701)) (node (lf 6376005711) (lf 882808885621522474) (lf 6376005711) (lf 6376005711)) (lf 2007251) (lf 954870333587488792)) (node (node (lf 1071961176664227982) (lf 1112497972765573188) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 130855172161606) (lf 14430036119) (lf 14430036119)) (lf 14020088513050675347548) (lf 1080971124630487086)))) (node (node (node (node (lf 1204359) (lf 1026927929907249210) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337380) (lf 16577691740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16711950489) (lf 139104127525053)) (node (node (lf 1171597) (lf 900806797362266142) (lf 1171597) (lf 1171597)) (node (lf 68723839311931) (lf 7231970431693979353102) (lf 68723839311931) (lf 68723839311931)) (lf 15101321437) (lf 3490073)) (node (node (lf 103914386186381) (lf 9150341752166807830558) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670172895966150788) (lf 8781532969282489057306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104396091621) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 806234502782550030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513271053890756680) (lf 14764703786) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 7852433461) (lf 123158389817440))) (node (node (node (lf 1220741) (lf 963880284506996808) (lf 1220741) (lf 1220741)) (node (lf 1515687) (lf 7305649320498383061004) (lf 1515687) (lf 1515687)) (lf 14967070931) (lf 9408965512754617893054)) (node (node (lf 10182981059645083369476) (lf 1080956280015552552) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1135012671898730676) (lf 129751902421006) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 13134604257418382426148) (lf 3375413)) (node (node (lf 6375596047) (lf 7822320299542938452008) (lf 6375596047) (lf 6375596047)) (node (lf 13490512069) (lf 90165322530852) (lf 13490512069) (lf 13490512069)) (lf 110620845065368920025317422) (lf 3408249)) (node (node (lf 352293) (lf 882803943590625306) (lf 352293) (lf 352293)) (node (lf 12544308438262509879364) (lf 129754989428796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2089207) (lf 1026927928028200990))) (node (node (node (lf 13355835527) (lf 1008923977362178134) (lf 13355835527) (lf 13355835527)) (node (lf 8120639541) (lf 8117450174931155845132) (lf 8120639541) (lf 8120639541)) (lf 139103053717661) (lf 16980385985)) (node (node (lf 5838675991) (lf 1116994972639232058) (lf 5838675991) (lf 5838675991)) (node (lf 17114341567) (lf 7305757411287486660628) (lf 17114341567) (lf 17114341567)) (lf 61029808365639) (lf 3162439)) (node (node (lf 6510092319) (lf 9298059828740921819182) (lf 6510092319) (lf 6510092319)) (node (lf 1925315) (lf 8781541981979301953572) (lf 1925315) (lf 1925315)) (lf 7584211053) (lf 3441023)) (node (node (lf 3154468879) (lf 108863664209962) (lf 3154468879) (lf 3154468879)) (node (lf 9003002017000365523092) (lf 130855037943876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114833147) (lf 1080971124227833896))) (node (node (node (lf 352267) (lf 1135032463510175844) (lf 352267) (lf 352267)) (node (lf 9150449853405299277976) (lf 129751768203276) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 105785658228184424664121374) (lf 3178765)) (node (node (lf 1515673) (lf 1026943870812586080) (lf 1515673) (lf 1515673)) (node (lf 680003) (lf 738675006653104154) (lf 680003) (lf 680003)) (lf 16040960235) (lf 3359063)) (node (node (lf 99517145063587) (lf 8855446071655795523656) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449731143) (lf 1062952873400696874) (lf 7449731143) (lf 7449731143)) (lf 2056419) (lf 1035935126880305176)) (node (node (lf 4362461225) (lf 1112510067393658948) (lf 4362461225) (lf 4362461225)) (node (lf 16711868629) (lf 14898937936) (lf 16711868629) (lf 16711868629)) (lf 14020088509751603462204) (lf 878304193998700596))))) (node (node (node (node (node (lf 155655) (lf 1008913530995081268) (lf 155655) (lf 155655)) (node (lf 925761) (lf 1062957276212330564) (lf 925761) (lf 925761)) (node (lf 16711868617) (lf 122060555403356) (lf 16711868617) (lf 16711868617)) (lf 139105067180221)) (node (node (lf 147335430619140) (lf 1144040762276560998) (lf 147335430619140) (lf 147335430619140)) (node (lf 94905178115550791936065562) (lf 7231817309306648477710) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9371954918371161194654) (lf 3162383)) (node (node (lf 10404369013426299748362) (lf 1144039660147687524) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1859779) (lf 846761396367867930) (lf 1859779) (lf 1859779)) (lf 1941613) (lf 3178845)) (node (node (lf 125906229436549) (lf 9372063007504822370404) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966972615) (lf 13153894442) (lf 14966972615) (lf 14966972615)) (lf 9224480056518695862450) (lf 107212988186654))) (node (node (node (lf 1597587) (lf 900827140743299136) (lf 1597587) (lf 1597587)) (node (lf 103915996881045) (lf 7305550241306580729868) (lf 103915996881045) (lf 103915996881045)) (lf 1117010369560772760) (lf 14093884496544902529086)) (node (node (lf 1812127763) (lf 1080950782457413662) (lf 1812127763) (lf 1812127763)) (node (lf 68723839311925) (lf 107761669537806) (lf 68723839311925) (lf 68723839311925)) (lf 7181492323) (lf 3326235)) (node (node (lf 121508719730837) (lf 9150485867354883948574) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217785703672605851654) (lf 8781541976481743814682) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1080994218402152652) (lf 3195245)) (node (node (lf 15503515811) (lf 1112497969141694478) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 15838576682) (lf 14698586323) (lf 14698586323)) (lf 16980549845) (lf 138551552606332))) (node (node (node (lf 13221601413) (lf 1117002671837872200) (lf 13221601413) (lf 13221601413)) (node (lf 1466519) (lf 846753699786473484) (lf 1466519) (lf 1466519)) (lf 9224371956933029675162) (lf 17114800369)) (node (node (lf 99516071190661) (lf 963865988238589998) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 6936714443421567451156) (lf 1564735) (lf 1564735)) (lf 134706081079493) (lf 3359031)) (node (node (lf 105014032031887) (lf 9150593959243499175976) (lf 105014032031887) (lf 105014032031887)) (node (lf 876635) (lf 7231970443788607258660) (lf 876635) (lf 876635)) (lf 140203907735727) (lf 3539321)) (node (node (lf 2885984269) (lf 891811143516471332) (lf 2885984269) (lf 2885984269)) (node (lf 14295916693) (lf 999906875724660804) (lf 14295916693) (lf 14295916693)) (lf 1693419988264583224) (lf 1144021518340046878))) (node (node (node (lf 1646727) (lf 1135024766928781398) (lf 1646727) (lf 1646727)) (node (lf 8120639529) (lf 8707754992490189996044) (lf 8120639529) (lf 8120639529)) (lf 9298154428528259072156) (lf 1144052860462170336)) (node (node (lf 14429708439) (lf 1026930676673052744) (lf 14429708439) (lf 14429708439)) (node (lf 17114325167) (lf 108861583835156) (lf 17114325167) (lf 17114325167)) (lf 1108016365720846534) (lf 3195211)) (node (node (lf 158336117375000) (lf 8412724199592309817390) (lf 158336117375000) (lf 158336117375000)) (node (lf 14832738501) (lf 120957285662756) (lf 14832738501) (lf 14832738501)) (lf 1007733) (lf 107212853936152)) (node (node (lf 131403384938639) (lf 2023466) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419007622332438) (lf 120959567364166) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816731) (lf 878307492130979886)))) (node (node (node (node (lf 548883) (lf 1116999922052169780) (lf 548883) (lf 548883)) (node (lf 483379) (lf 13289021510) (lf 483379) (lf 483379)) (node (lf 16711950549) (lf 129757271130206) (lf 16711950549) (lf 16711950549)) (lf 16980549821)) (node (node (lf 9961448981879698046982) (lf 1135043458626453624) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 855787295844221082) (lf 90169483231246) (lf 855787295844221082) (lf 855787295844221082)) (lf 1843297) (lf 3293455)) (node (node (lf 8043492070650799079562) (lf 1135039057962696816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953868501719538221060) (lf 10335109146) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 68727060930661) (lf 3342685)) (node (node (lf 8412526037914533249156) (lf 1112510063635562508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966972559) (lf 13288128554) (lf 14966972559) (lf 14966972559)) (lf 8121131093) (lf 107214867234874))) (node (node (node (lf 1409392645) (lf 1026927930309902400) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 8117234002149041668108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6376104027) (lf 17114816735)) (node (node (lf 14161191059) (lf 837761900137103400) (lf 14161191059) (lf 14161191059)) (node (lf 106115557187741) (lf 8707754993589701623822) (lf 106115557187741) (lf 106115557187741)) (lf 15504007331) (lf 3293473)) (node (node (lf 990895282651873428) (lf 9298275992726942973982) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486466154191170060422) (lf 122056126218266) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1957999) (lf 3482023)) (node (node (lf 1384489) (lf 98416223141908) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 8781532987974186729532) (lf 14698569875) (lf 14698569875)) (lf 16443416757) (lf 878300893987373086))) (node (node (node (lf 1105927) (lf 1008922877850550356) (lf 1105927) (lf 1105927)) (node (lf 1368215) (lf 999876089398771724) (lf 1368215) (lf 1368215)) (lf 1567305453124927572) (lf 17114734785)) (node (node (lf 7822122132367603810436) (lf 1116988375569465390) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228341791) (lf 90169885884436) (lf 4228341791) (lf 4228341791)) (lf 1099008066820260036) (lf 3350935)) (node (node (lf 855771350710796430) (lf 9372062974519473537064) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1794253) (lf 8781496945983028166692) (lf 1794253) (lf 1794253)) (lf 9372026984762366017710) (lf 3391869)) (node (node (lf 303117) (lf 1112510065246175268) (lf 303117) (lf 303117)) (node (lf 16443482325) (lf 8191345268403510935620) (lf 16443482325) (lf 16443482325)) (lf 2039993) (lf 878307491728326696))) (node (node (node (lf 1384601) (lf 1080987068958376032) (lf 1384601) (lf 1384601)) (node (lf 12416622745) (lf 9395896332) (lf 12416622745) (lf 12416622745)) (lf 53332690001951) (lf 1144050660901912768)) (node (node (lf 1261038683667218452) (lf 1080980469271363668) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 532541) (lf 9932767252) (lf 532541) (lf 532541)) (lf 1925227) (lf 3244369)) (node (node (lf 15235063971) (lf 8855464071760653877294) (lf 15235063971) (lf 15235063971)) (node (lf 14832738445) (lf 8781650068370359042084) (lf 14832738445) (lf 14832738445)) (lf 2023669) (lf 878304192119652376)) (node (node (lf 130853629116558) (lf 12617932860) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134423) (lf 8707863110767084290118) (lf 14430134423) (lf 14430134423)) (lf 68727732019293) (lf 1008913530592428078)))) (node (node (node (node (lf 1335429) (lf 900827140340645946) (lf 1335429) (lf 1335429)) (node (lf 1466515) (lf 2023504) (lf 1466515) (lf 1466515)) (lf 16711852185) (lf 139104664527069)) (node (node (lf 11745353871) (lf 9150395792063801491480) (lf 11745353871) (lf 11745353871)) (node (lf 1548349) (lf 78070694625294) (lf 1548349) (lf 1548349)) (lf 6510321745) (lf 3326229)) (node (node (lf 86322065875085) (lf 1144052854287220860) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 8191237158922709663770) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13429788193594314408036) (lf 3318163)) (node (node (lf 3154452519) (lf 9396215820) (lf 3154452519) (lf 3154452519)) (node (lf 1513262256791076936) (lf 122052099571754) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389566517) (lf 116561320050772))) (node (node (node (lf 4630683653) (lf 1135014321366990912) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123072213014) (lf 8117261023746805940236) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 14832853203) (lf 17114587327)) (node (node (lf 1220629) (lf 1008898685977493544) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 120955809267726) (lf 139101174472885) (lf 139101174472885)) (lf 59930162274341) (lf 3195179)) (node (node (lf 2080595983) (lf 8264979106917989695528) (lf 2080595983) (lf 2080595983)) (node (lf 1477224663142154308) (lf 846766893926006820) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 69826572574767) (lf 3506547)) (node (node (lf 101166412513444) (lf 1112511163684077588) (lf 101166412513444) (lf 101166412513444)) (node (lf 64327672045637) (lf 12617121852) (lf 64327672045637) (lf 64327672045637)) (lf 974951) (lf 954870333990141982))) (node (node (node (lf 1368199) (lf 1117009268907638868) (lf 1368199) (lf 1368199)) (node (lf 4362543157) (lf 7305757406889440149516) (lf 4362543157) (lf 4362543157)) (lf 123709890977949) (lf 16980582593)) (node (node (lf 7822230220957885309060) (lf 954865386053599290) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953575611) (lf 9932455956) (lf 12953575611) (lf 12953575611)) (lf 9003074083391570215076) (lf 3227973)) (node (node (lf 999903581552427150) (lf 9150422825756193669166) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1794255) (lf 8707745998485074772004) (lf 1794255) (lf 1794255)) (lf 9372022478413690945710) (lf 3359103)) (node (node (lf 892941) (lf 1062947929356861476) (lf 892941) (lf 892941)) (node (lf 16443416725) (lf 8707863109667572662340) (lf 16443416725) (lf 16443416725)) (lf 8523833451) (lf 1008913530189774888))) (node (node (node (lf 106507) (lf 1035953271707844708) (lf 106507) (lf 106507)) (node (lf 16711688377) (lf 8781641047976964751372) (lf 16711688377) (lf 16711688377)) (lf 69825364418591) (lf 3514795)) (node (node (lf 12416393365) (lf 1008923974744932438) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 129752305074196) (lf 1597507) (lf 1597507)) (lf 8255299691) (lf 3162451)) (node (node (lf 6778331173) (lf 8412580087702768582708) (lf 6778331173) (lf 6778331173)) (node (lf 7449747535) (lf 891816085010481194) (lf 7449747535) (lf 7449747535)) (lf 2007219) (lf 963877532842246168)) (node (node (lf 385065) (lf 107764152664132) (lf 385065) (lf 385065)) (node (lf 9076798001593970114710) (lf 8781713137456840015942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516) (lf 1116999921649516590)))) (node (node (node (node (lf 1335431) (lf 1035935129162006586) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337364) (lf 14899634270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16711753881) (lf 9335178535360133824700)) (node (node (lf 1163404) (lf 954849992890810398) (lf 1163404) (lf 1163404)) (node (lf 4094124085) (lf 7305757407988951777294) (lf 4094124085) (lf 4094124085)) (lf 1843423) (lf 3162395)) (node (node (lf 121506572230797) (lf 6862972508620426952734) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 891797393983979546) (lf 1630279) (lf 1630279)) (lf 132507057823949) (lf 3375461)) (node (node (lf 11342766243) (lf 98415820488718) (lf 11342766243) (lf 11342766243)) (node (lf 5839167571) (lf 1062970465587003434) (lf 5839167571) (lf 5839167571)) (lf 16980582645) (lf 125357413072996))) (node (node (node (lf 1351813) (lf 1008916280780783688) (lf 1351813) (lf 1351813)) (node (lf 1515671) (lf 738667310071709708) (lf 1515671) (lf 1515671)) (lf 16846151899) (lf 17114833145)) (node (node (lf 10182981059645284720644) (lf 1134999475544096808) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9298023808194401697948) (lf 130851414065166) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13134604257418382180388) (lf 3391797)) (node (node (lf 6375858207) (lf 9298059825442386935848) (lf 6375858207) (lf 6375858207)) (node (lf 13490512069) (lf 990882084149346340) (lf 13490512069) (lf 13490512069)) (lf 110621361578709332567638062) (lf 3424633)) (node (node (lf 499755) (lf 16577151002) (lf 499755) (lf 499755)) (node (lf 12544308434414017740820) (lf 130854501072956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023655) (lf 1035935127282958366))) (node (node (node (lf 13355901063) (lf 1026938375871692886) (lf 13355901063) (lf 13355901063)) (node (lf 4362543145) (lf 107761535320076) (lf 4362543145) (lf 4362543145)) (lf 9298167940976811344076) (lf 16712081633)) (node (node (lf 5838725143) (lf 1135009371148746810) (lf 5838725143) (lf 5838725143)) (node (lf 12819325103) (lf 103364025614356) (lf 12819325103) (lf 12819325103)) (lf 61029808136231) (lf 3227975)) (node (node (lf 6510092313) (lf 9371846805035894243374) (lf 6510092313) (lf 6510092313)) (node (lf 1925339) (lf 990882084149657636) (lf 1925339) (lf 1925339)) (lf 7584211025) (lf 3506559)) (node (node (lf 7449468971) (lf 135802974158890) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 999907975236288582) (lf 1761367) (lf 1761367)) (lf 16980599019) (lf 1116999921246863400))) (node (node (node (lf 1155211) (lf 1144039662764933220) (lf 1155211) (lf 1155211)) (node (lf 1531963) (lf 130851279847436) (lf 1531963) (lf 1531963)) (lf 140202833862815) (lf 3195149)) (node (node (lf 1269787) (lf 1080987066341130336) (lf 1269787) (lf 1269787)) (node (lf 811075) (lf 8191093043734633545754) (lf 811075) (lf 811075)) (lf 15906726115) (lf 3408215)) (node (node (lf 125905424130211) (lf 9372062992111659581512) (lf 125905424130211) (lf 125905424130211)) (node (lf 5302181903) (lf 1071960072789655594) (lf 5302181903) (lf 5302181903)) (lf 2056371) (lf 1080971123154092056)) (node (node (lf 7583686697) (lf 1112511166905303108) (lf 7583686697) (lf 7583686697)) (node (lf 14430150809) (lf 1062971565098647632) (lf 14430150809) (lf 14430150809)) (lf 16980599021) (lf 878307492533633076))))))
set_option maxRecDepth 524288 in
private def p24502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x309a2e3c5b30b8d0f9e2dc83e68c5316d4314462b8b6a18aa312c5b50c49189e2da8626850f083c143410180f60402083c07b020d041603d8104864f0bec193410380f6040a04ac07901290876106821c84430834110408f80f2023a048c07901210c9617d8324810f01dc04347298426330a38ecbe306e61cc2367c38d19691a9e36786a68d2f1b3c34b46918d9e1a421a4c74b069100463a580108e0b1c7438246e38e3a1b8a390c72f0e411b8639786e08e231d4439946f98ea21d3a1d1c7390745067639c819c8ceb1ce433a46df8e721b7a359c7490d6519ce3a486728def1d2439446e78e921c422b6c7370ad91b9639a856c87471be41d146b38dee0e8a1a4c6e7069119ce3728348833b1acc0ce40118ce6004233ac675002130be1bf8079185d3256020831898470c0464b448b80fe122a610c2d3192906962df81a49263099c498411181060442086c0830219044e0418112822b020c08a433186060cc2194c3030651307e0408c228137020404d489784c6225a14ac213052918f62de863c821f020c08743b1860a0ec2045c07f01150c5e1808316816b085c05a422f842208ba275c5bf09d5305e2df8c1e89db16fc27644e78b7e139a2cdc59b182d30762df8c1c89d316fc274432f86060cba195c30306550c76180831c86370c0418d431986020c620b8c21502e10fde2e083f68e570c0461047158e561c5267bc38906c931c621c8cf68e5b0e1c63847178e2e1cb2618c04106ce0c041e68343062d015e02a805704a91b2619a803307321bb433f8086846f17cc2284193846e15b461886c88317064c00b818a828b051412a4cf7886e161a5f1cbe306f60df460046d18e761712365c2370da21b2a350c74b0d4133d601280d299e709cc17a4cf18eba315639f85c48e13059c62a87088cff1d2c33f4b7d83ae07045be4cb1810632c2386c70d0e561b62677caf707722f6a676c63503d2154a149c21305c20a4a675c213052533a6356816099cf0e942c347338e6615b2672c043022e02b406a4ce3803e0632670c44f19bf32e437646938e961a4a66ec24b05e91d06336866704ee0bd234fc69f0e921b4a380c7410e01336e0d081ec8523084c1484cd98d3e1d243544cd784f6095265bc633196d3356250846499a71bd4358c6cf0d6133461b28ccf8a0a140c2c34cb3810232ca666c2ef02c9332e13582f497c71cc45f1838117bd1cc61bb837517e11bee39886fa9993009c1b24cc781da033a662c6330aa5330e2f1829099830d9465fc3070b0d32f613a82f49977089406946858d9e1a12640c43506de049424e8c808d5b1cac3564cb98e961c2265bc49f091132d621a8633093a1222659c053013532c60568441021d32be2e085bd091932b62e085bd090532ae06782b501a5321664e80a319091a9639586a48c1f010403a46038c06183c2c34ca980b20cfc1964ca787aa033a652c34d06a6328e10b8215005532862e585868a8f19c42a3866a8d771c5c35d4c9f8dea1c3c1cb8345089d31fe0198c7e993b01dc01780869937125c1ce448b86d6022a243c48b06ae121a64cc35906be121264bc04106860c6a64ac5d30b6a14dc3134c938422030c137822e851f084c1474c918cd2103c33646e98dd20d22647c6d50dd932361cb8c658d0a1b3c37a428f85c20a3a3abcc650ead1c9e3a587269917191c2144285841e0a12644c23f0476053a3acc7590ead321e219814302051b563a586d4990b040c641cc2d0cf931fe63f808699030f442304c7f861e31f634286cf0db531ee36f87390d1531e638887490dd51b063a086c098ef02e410f46cd8eb21b322e4c5b30b9131d617281ea834b06942754c7382aa087a638c3f1090931be1e1858698db0b9c2a381f5834207d2635c2e70aa11bf62d9858f184e171c362cc650df919e633c86c4843f083410f4c698ea21bea62fcc5f01dd319e10882b704d616a41174c518b7e3142632c7590e751ad639786b48e7f1d0439f4c63854a3162630cb4d03a6290a62fc6770e8908ce108823298bb151c0f74c5b842209ac1174c5984ce16cc106859102ea171c10e81558d7e1cf20a8c1510496055262bc1630cfe31563a586aa8e4b03b403a47038e061cbc3924c5388962f42398c7510d3519ee33d87310ad9314625484ea8d7f1d4435f46c78cf61b1c11b47238eb21c8a627c57f04a931362d682308d3b03ac12a46778cee1a72625c2130b7a17a42c3422d842208b2118c2110461312607c8074988f1754141c20f05053116040807f013d07c63ac86fc83df07bc12481f0988705b40d646958e561a52115c211045524c6131825d126131062d3861e89b316fc0d384af09d1134e269857309b130fe2d584ce987b0fc419546d78e721b5a1f4c5b907d130860238c20865b0c0c1964c3b8d0630e6395870c986f13f41b24c35887a161a35bc74b0d6d30ce0f180928dff11041b2409380f2024a1f2c3e50ada1bfc618c7510e651b763a486dc985f014404946878e921a1a616c7490d3d30ae350874b0d1130a622585950bf11c6e38e871a984f0e7c1f24c258b7e069412a4c238722026a0c2c17f030a00aa610c36b0631152e2de854b183f06a4276497784ba098c4bb4c1d834a13a260dc3f701c610aa60cc4a50979305e12b820d02f60a9410e4c15894a13822e2c5b30b89225e12b8261112d) (q (ReplayFast.packedGroup 6 0x2d6c1bb8b7306ea2dac1a7849f1c2907666ce8b6b0a1a0764376867f197237cc521837106de048c08b8b7116ce2d3458084970be610c422841d99b3a2dac2868dbb16ce0db41b7812703b136766ce8e0b9bda2d9a6cecdbb092e10bc3768cc78cfe32e461e8df308a2290c1b881231c162dc261ec50d16d6388c5678c3d160236746638dba9b3b14345b58e23159e30f45808139085e125c1a58333066a2d6c01e805906560f7c23d87130e3232e435086b11aba02846ce4e23885e125c1a583b91b22113c19983350e0e1c3c5ad86e70d0a01646f9832b14860f7c23d8e01813a04f45474c3d8a1a2dac17c834f069630f4056811305c2388c6dd86ed0cfe37cc7008a429c47274c199833516b600f407c805900ea0334195832d04da38861fa8c248a1b143470fc3351c35380e217837506913806217837116e22d0c6cdc07d1b35331e37686d51a3e2b3c37a86b10d4232e433f84931be604e46878d5d1486058c1d980a11c06331a286cded16ce36ec3768cb90cfe125c18482f91be6290c1b88b7109a63804580807b08620d24228850d093e23f2700cded16ce36ec37686d51a3e2b3c37586871b522a3c7008e1d80a2386e6c98b5a9bdb0db46f68b709c330ff419541d994862d340ec8b709c2f01441934ded86de11a66f68a4288c7118c1a784689c2b0fc46834df98cfe1a1c6fc80869c2730e422a4e1180a20c92707c4311a05383638684529c1717cc5a64e098d4e1c3a703c30f0e1a113a702cc650735380e0218047159e347c5aa4e018122353c09a8cb116d537fe19a8dba9bfb1bac1cb4dfb81ee088c0664df9800202426fbc4f3168537d6647830e9be700cc0434df1802637be08f808a9bdb072c5a14deb951e02746f4c0871485379e0cc81b08a5b16342e245258a4a0d442964de58a8a06a42744de3834206da2f0c4410221177e2ef85e106c93566025833d1ab1378604b81569bbf0b4c3134ddd866a0e5a6edc5db050937662e986269baf165413082a718ed375615d8c92852704241494dd386f20e646e080929ba313f42944dcf886a0e341b24dcd8002021a6dcc4a11b711b0e35a86c29b9710ec2304dc9893a341a6e3c043024a022a6e2c3c3079e34ea643c3db190d370e22081171879341e1c68d0687b310c422743c98a0213fc1ec83c90b0d370634886f49b7f19cc3754d01814634026dec137012136ee24b83969b73184422f4db78dbe1bba6dacc65010d36ce66f84549b630e3c2424daf88620d226d6c383027a0252668c30319a136ae22081569b5305246584da78bc633aa69ac37d1a69369625485869b4710fc21e8d7c9b4301441bf80909b3f0fd41954d9d8926343c0b183b3198d366e27983489b330f546b94d9788f60f7c1954cd1871233426cac1e301291ca60898729021d364e02c830306821cca619c385186536461dc8d1f0e1a343a6c7c25d0b8d36360f28c2e9b17093c0f64d89895a0cc26c3c46508c2169c2ef85869b0b028c6ae4d8386661cca68fc0371a3d360637c85f69aff11142218d7d8982131c2c34d7b9a1e35e66a78d778d221c3a347c53d0e2e1a3a6bac3cd1ae70cf418b4d0180f60bec0288137002234026b8c1a7095e05c26b7c49b08bd3586020830106d2325418b84c11a2635846884d6d81fa03d412a4cc18c0a34ec6604cc3886235742498c2d198535ae09c87489ad30e043394d679872113a6b2c26f045d1a5e34b870e9ac70c2c41741e783ce07a412a414d8296053412a4d0f8926343a6b0c44506c9357e0c0802a9abb04e421981029977128422f414781f632ea0a2c1470289356e0258d5986d20f5418b4d05886204dc68281029aaf333c37f4d5381f6354a6a1c3031a853556356868c989300f46244d5381e209526a8c06104a9353e1c1813d01213536056803d07a203e40674d4b87d60ec26a4c4fd0dff020c37f472985c21ca269ecd3d010d351e1b88d45808a022a6a1c4fd19ed31f663e8c849a831a5434141438706050c04a4d3f810602b4066817d82fa00aa69ecc7d062134ee28084ff0b0d34c61b68d309a7306240c684c9045d34de63885870a020d9269ac4f9069134ce180836906c934c6308852a994f012c6534d2186d23482694c3831a5134be05783b09a5b00940c640d7864e31ec61740d181ae00540684d2b8886161a3a5c3b90e9534a60a180909a4f0c6418b83650982131c1d3843f0b0d349630885229a470da419f8d218996325268fc3b9061d347602684cb0639346e17185e90c79346625484e88dcb12f439086e49a2f07746174d1587aa0c72689c50109fe34461e283d30b0d343e217844e8db71b6c686c685010d342e02083d519f1342633f808699fb33f46814d078c66120a682c6a50d1a0242681c0a302053406344809099ff16ac26b4cfd8d3e321237fc38d0dfd33ee18b85ab09a133e61a1831699db01640154cc38e0e113a65ac42f0dd1325e1c5805d03b6026a643c3cb0b0d131626284cd0b0d32161dc831298ff10c4083c0a3020d30f6056810e984f0e241954c1b8716017404d4c158bd20b8c1484be383c630ba3a8c1430e6a1d3e00380908e9701dc63f474980f6321239cc5c118351cde1c88cec8e6b01ec6434733870e30f2398c5b7182913862db84e0861f0be418741bb80fa06ea189c2f906250c3617c830c86230be4188472f8b72) (ReplayFast.packedGroup 6 0x3bfe1a78efd86be14aa702ce05010d3bee00c802903113be605681149def0d2c1ac852a9deb16b41164ef38ae215f426a4ef18b82039c12a4eef8dee1baa776c5a509a93bae2f685249a030dfc6804cfd806e33f269fc0491a7d0fa62c883e89d6f164c75b4df186de37c26ffc3731bfd34d603e8d3482ab09740aa4eb18b263ac26fdc58d0b8d378601e8dfa8e970b946f046b385f21d2a17ec2fd0d650e8e17e83a2990b00dc6424ea584ba3a92736c03f1cd93ba61658e9c9c2f0dfc70b4e9585a23a52731c5911cc5376e1688dda9a9710f46a54d99809636626e3c36f1b8d3a161b78e849d170ad47454ea3856e3a8a72ac0471ca9393e1b58e4e9c5f09bc7174dd58b523752773c3590a513b966a683989d130db47444d4d991e0c4208dc11b1a993b8e2ae853c9dc310bc23d4edf8b5a133a635cc6b0a9930762548c1c9dbb0d046244e6f809239ba63ec03318fa327276dc497089d122e023848a9db30cfc64a450d8a1a36ea6b7c4351add3b5e21785089dab1bb41ca4ed3870e0d92060c0c100553b461ba8491072d3b261ba8ec89d9f10bc2284cbf860a32fa766c3770ab60e62765c2fb085e0dec3394d1580963452725c44f06ea30e47254d75870630ea68ec3691a3935ce0208d7286cf0d9c6ba4dcb86de372a764c495072d39c609e8383092610bc7384d8f86f236ea2aac04301150fa606e8d8f0d8a0fa22a7c55506b2153a0aacea502aa382a763c3710115365e2488cc70e0e365a762c0ad02193b0e1f98484862b0c54267836d07b93b062ea85f89d7f164c2ea850f0bed3abe2c98eae9d7b11bc72b4ebb8b5e03246b24eb9833614d43984eb785523ad628a85f69d67163413385c69d630aac0bd821c9d5f14542ea82a30bed3ab61348e3c9d57098c2e44c5598aa1d4a35ec6cd0d793aa62c585c69d4f165c10f4ea58b220872751c26b1d4316a41164e9f818604aa74ec5d30c513a6e2e385f91d331be439e41439b82050a302c6051cd53a5e30a84649d2b176c3144e9384da16b40c182309d2312cc69e4e8f84e208ba746c2710b4608b2745c5af0196316a744c61d0a5139c6738847a9d0f1a4438c4e858252351230dc61b0b0d3a0e02e802a9d030fd427282549cff161c66783071b9d39f624b839a9cf70d742ab4e7984de08aa728c3f11ca1337e66f84509cef0d740154dbf9b7e0e52671c01319c5007e00f84d9065939d602c832c9ce712a42734e718e321a440484103886204dc082408f826e059435586a90d421a1c04a808f068a001c0814e6f844e06226d4c1191b5139b60d9816d0311024e0ee80929cd7132426185869cd3381464e4e67892239961ba839a9cc7097411046cb841e0b3c3654e6187220174271832c9cbf0ddc2ad839a9993020c222828b1991146e1bf851a89ef13c427b86e49cbb06340c5816f0452161a67cc03b06d633e2708c4931b2f10bc11b4c3b885e1b9c34384931a9e04f40278d968a371b7434380511c2202441ef8c3a88cf0db41af851b08cd34362288d0d0e1d1cce181833d0e65320e64180869cb7184c2924e59886a36e61b68db89caf037c39743c1889616541e04d518ba6189202fc05f1aa139561b583169b97047c6e54e5398060cd45f94e51886a0e1c2414e4f808e0c72726c7390841005e012801701a533d60248cf50321392e3788396991b32340434cf7860633da724c05d07160caa664ccc90225391e1bb855f073139160aa82209c870dfc7084e4186f20e5a71fc61d0c36133a093c12701a138f62c785c69c772a3c55384b7157938e61b78129011538de262804d063938d650b8335142138be0648e2e8ea330b434383830ea138ce2b18dd09a7b00cc69e4e3181ca00aa717c5af046138b6577833515cd38ae37c875a9c531a1c713c3790129389601b830e9c470e6401b8df49c370d7c1a785630a4538562c585f69c1716446c74df78baa17da6f6c6790ea937ae366874c9b3b0dcc1cc4d838b7e16f42a64c2b8092033239ac14308d330ac39a41d983b211a45aa4cc789e20ddc339446986d22dc41b5846883b307645b14c3b826a12123a4c74f02051b2621881028a13327461d844e83b30d3c0ec848f092e12545b38b6b06de290c28486c906ee0dcc5b98e1516b51b2603b86c91c3514261b6856116e107660ec8acf0e92331c5b3850916b630f66ff83350a1b1bb436a8d1e8a131d240ec8acf198e2d9c7118b6b187a1424580805903b22b3c1dc834d1b06290c1b8811d16e22d342f9850d08a9360e17c8d830e95331e3a481d9159e0db41b78b711486327433f86ed18c315841cd47498a122c041bc837506ee2a3c5b58b7302921d243678b668e930de41a281d9159e00dc1dc844f0e1e1a146f5450983b22b3c1a68509068a0de41ba8373151e2dac5ad805d1bda2d9c1dc844f0a1b1c2c36b8d831a3d14260ec8acf0e922dac284843116ce0dbc5218c9d0cfe1bb46ee8e1a8a131d245b5850d03b22b3c07f807b006e0be46308b67025a0ee41b8844f16e21c1c3858c390ce61b5c3788c850a120e6a630c07b06da0dbc5b88a43193a19f46fb86728e9307645678e23086604e45b3874906de290a0ecce0b03b20cd45ad8d9316d60dd42178491198e076419a8b5b1b262dac248842f066601641a5832b07be0dd4389847b187a04e40448b01023231820ecc1d906e6))) (q (ReplayFast.packedGroup 6 0x1bac70b8f031d92391c26d855913c627a4319854e80cf084c10b8d4f01223f94049406591c606f404e8fe3007626741b88067048e0b0c045812300ca27cc4d189bd13f626c41b9857f80a23f62032c245048607ac7f1857f06f2077403289c7139a30f44d6457f8b0615fc2bb8585134a26a44cd895986e630f2033c2450486238c0de809d03d608e417a89af00ce07740df89a080cf3f8c03f8065138e270c19a82ef0fce019c4ac40659fc600ec03f8215042206240328073141e1fa465149af837e27aa4cec8e3037a02747f189bb138a271c4eb899d066a01444d749bb8076160c2bb821504223faa4d7c56103ba374a471c21504223fa402388e300ca0622123c11d048d238e4f780471c72274c0de89e113a606f44f7848b024604747f4804f00a626ec4cf83791fb226ba44ac89502b6238a049c093012204dc4dd49ef93ca06fc4f74feb899e06427f1c07f1fc53fa603f8301008e328a7f3c3d51ca937e63768df90dd53f9609a81150882278a7f1c03b19d93f8665c837900f2125c2188e7d0692142c2284f0786d236ae0208316848f090c1238213042e04346d58f069fbf085410884cb03213f761b68d429faf18cc24f866c991b00bc6464ced842a085c1818cec80db047c7eb406780ce01b46514fdb8b2e3b027ecc0a31a093f5e21d8f06858704a430e82c29fab12545ea4fd38d52058a615c0ad051630aa256c4ad09d13f462d685869f5f0fb47d74d1589963452660c081071e10d424d8cad086a0db41e88f4b1ade185c6604fcf876639527d7c0b31f5d3f362f686669f6f3edc340453b8a7617b431086669b6311040a48db09e1f125c7344dc5894218441b68f0f1b8a148a7e5c36d0c353ee609c8d8508663ee27e4c0ad18553f1e2f984549f8b0a541604fc399a6058a353c6a71b093f06180804119451a9e79b86a70e312b26018802f15913efe7c08b629f7b0cd45fa4fbb860e0d341ae85291dda149a7dcc6a10e2611f27dbc6d706253d067a08a6e9f6b17042124c6598ca37fa7d9c3d11b71186e30e81208c13182430d4c4f8af2313a786c46308be10ec09541c79e1a0cd40e34fb19b56044a7d7c3c307611cb621a872c8e9f04dc3a786c89f5b0abc08a446786220c3c25983b308cd3eae6c98bf29f530dcc6ee4fa79d2214924d2c9a5134e161a7d2c37715753e8e6c98bfc9f433e447cc439d873a0c427cfc61d06da14aa7cec61d08cd3e6e09e8da09dbb016476e4f999c2e390c6d08c2f03361cc43818ebc9f2f0b742a94f959746364c5c74f93842208540c446b396be1acc5664c6598ca37ca7c8cc2f0a6a385a7bac2111ee93e3e3ac86289f1b02b40a34a0f942a0cd45074f8b888e0d927c4c48f0e593e1e36c8695017d3e162d68d649f070164197444d885e11327c0c33516b53dfe2dd85bd0cdd3a061c486710cda173c31a805f06563a041964d2b9a5604526facdf5073103ee07d83d7085531be1e78c6e824310ec09084649e67089c7994ecf89263b3a0c9c2c90325051e02481469907320c6ae4f7d83862e620b6c16d03193dee21d81149ef3169426b4f7783862e8a73fc0f91cfd3dd613582549a1300cc6844f299e52075c7ba4b9183822e427bacf6f1e512d160e781c116893dbe0e08ba699fb10c467e4e0f84460342704cf6f1c12383a7b9c70d1edd3dc61ef81351dc13dbe2188f6d8772113a76acd9b1da93c266cd8a5089ef13d427b4e118b7610a266ccf0919b23d52384c4930e1238427b2cd9115dd0f961db83b507c93d2e1e38f649cff0f447a54e138c02183473f44f380fa13cc7654d1f9a3e0ee470986d89ed7117c7b4c3fd0ccd3d9e27283309e130a047844f65815e352a7b1cc81182135a603e8d689ec312547aa471f98321cc4391871e9ebf19ec39d4cc78aba3012112c0f704490e5666383949b17092c6c54f5d854e05527adc211042a063a078c497180d02ae01e80f10156033a093c0f70446049a7acc00106493d5e0da81b304a930ae08c8112844b08946154f5582723332392c1af0e493d4e2af8c129ea30b7c0f64f2d89f23cb27a7c4810cd53ce601f81b51e71325e09a8c969e9b00940c44f4b844e049a7a4c1e918353d1e17382d90cd53d160e18a509e330e2c78c4f4389262fe27a0c33514c93cfe246840509113cbe79784a10c0218346378dca9e7b0dbc6f74145828a025c6214f3b80f610c473e8cc7998e1baa79cc22503113cde09c843308f53cd60568117019d3cce056811918553cc61dc8d0e9e5f0dbc08f8f2189423c8277cc4411df13cb60ef853c9e570b6c17a4f29813a3c9e52881c314f93c9604e8a6e9e473c843068c709e43119423183cf18e13c7e0408053007e328a6afc1871abd34b600a8d2c9e3b084410a8190826304cc77c81309e370d3c1af85289e3316fc2e0805d0661119e1b6852508ce14aa0e3cb8f038e2d6a78bcd1f0d3e383a78ac33517cd3c4e5b383b9159d052e23f84810849016e02d814b07e603ce05580f301d53c462df83309a6f0db469b4f0f86da148c1af845e9dcf0d2c7734d4d9a9a3b22786cb63038e2e626b4c42f09f235a2785c431085e2ca2784c43302720412161c21104260b0a783c2170426044a782c37715f13c0e19a83989b3b0cd46ce4e65815a0464024822701a934ae2228d2a991f1254732439d991e0e72780c15b0735) (q (ReplayFast.packedGroup 6 0x4e462b8df296d701445a64b6787ee10a25b1c4930a112d6e1e78d6e83d307a460f455586e215522fec5d50bee37ac14245fb82f23d722a7c1a10a9d159e2fd85670bf92d562c88c731c152d367648dc11a9d2d166a78dc1191d2d0e020833f00b201d2580c4b700252b3e1508fda8b9b0c047dd40fb8b9a03ea564c561198d2a3e2b08f5294870bec69a499f85a2267a50cc371138527ee2218fae81e700cc564405580aa03ca4f9c2671d511d2e070874a93cb019450c49dd9eb639724eac35f1b0d274e61d8e710cfa37324e6c62d0a99271e1b989fb17c5266e22081491335271634386dd1f31035e0288633071a154c2a681db09b6035a4dec38300f21a1c339800b1a9d26ee27883811dc526c637689e50dd51cce1b88d148dd331ac0f546e3870a365236dc24b03d51b0e0eb8b448d0b31ec721425984b21b0a340c2e503e5153e1728ef08a931b8c3a2450b86162f4224ec0330db60c4a1e4c0511af5004e0098b6283b31114615407798ae327200bc61119a9004e0098a43002e0f2458081d9007637ba009c3c91602005c08d8acf00262dac24a8c3116aa10ec04189bd03b227544e9807716e23ca4547813d193a32346fc868313760ccc6478e5f0d5a01647d7855916e60594668838919ee0bac25085cb065a15243374077802e30c45aa80331b6a005c6188b550066004c5b583c9160210ec4ea89d3191e15646dc8fb31b8a0ecc56784b31f6e327200bc1d9093a342c5aa854f148600cc03b82f907922c0405680f9007a004c5b58b67092210bc04189bd010e319433e86830cfe2d6c3398c390dda0c0c76e805909de113c2288e6700560ecc2f6850b0ab2005c0678b7104da046477a85228a9f12741e48b01015a03e401e8b6700262dac4de8117019e02741d98a8f09e704f4248842f089e1c1c3878c390d0e1ac4378809502ca0804733449d80262dac5b38491085e26f424e8a4313ba113c3838c390de2399c2af8b731da20ccc2798b551f020e2404e8c3b151d13ce0098b6b092210bc227801316d61c1c61c86870de2399c2a78b5b0d022dc42798b428d0327544e9855f16e60f2458080831ac20e444e68a8e8a9f004c5b58c390de2399c38386e7092201642a7832b0712157c5b9454f80262dac4de83df1c023b8224ecacf00262dac5b38491137a07642a78c8d07663c4c1998dab16a90f261e489b088a70fdc21243c98076004c5b581d907922d3471c8b670116048c56789dd0146330a1e4c01316d612547aa86a90ea227ca00dc4b31c9d004e00989c716e1004e24e8b0100f6271434086d70cfa26f45b1801309de006c5aa82f90ce610c45b38e1f1cb20ecc65b830e8037004c4ea89d300362d9c1e48e588037004c1af84ef093a2c0403d89c50d0630e433e8c2d0d0a26f40ec84310dd20bec0078b5b0d9204d47c4844f076635ca009cb6319022d542298b5b067a114c5ad838703b227544e987330602004c00d8d2688a7127458089c50d0630e433e8c2d03b227544e98ca30666010464a8d0b18620c5c6d184c709822b3c5b383b3078a161c63f843108a609fc2f68cc18c5e17aa651c9c50cfe1bb433e89bd19462a3c66083989947271433f86ed137a02041c78d33086a36ec5b34c8196c6271433f86ed1946364c5ad8c811bfe2d9a660c5590dba1a1c6178e171f22076c26d8b73071a1542640c9d31902330404f4ca3959e364c01b8b63138a19fc37686810dae26f40ec8b5b1f7e3c0c1888559187b12cc29349bb96c62d6c33f86ed0d021b5c33e86dd0d0e26f401b8fbf1bba38941cc8fa1062112765a18c3d19462d8c24e8b67138a19fc376861b13762dca30dc441133512760ec849d0c3530f62208083138a19f4343813502922a3c4de81d9012a36840f28b5b1a862dca4f7c44101060c0c76949c5938a26c64d88a42938b27bc4e28b67000a00044de8c3d160234144f94c3d93de00b40ec808b138a2d9c08b8acf187a2d8a4e2c9ef138a32de01980371486320456749ef93de2d9c0438a4313ee328e5a681bf168527de01d8e3893df37a44de89f713de04740918b01159e028c04e8a8f1c3a34124f7c9f716c611245a689ef159e04bc61ec09d151e26f40ec89d513a6364c5ad8c3d00a22d541808cf91a261bfc5b98c3313f7157c34386eb1cf927de0ec803b011527be0ec80430116045c5808b63092e26f44f789f3813a2a3a4f7c13713d3333435586a913cb1a84343874e93c7020c6b049e1876635ba4eec3b31e2633e45aa49db893a10d4683863307d6384c7b549d7829212224e6cd171685271e0e18b42938b30c45aa49c38c2638ca4dec9c3137a2d6a4e1cd9316d60dd45b149bd86e62d8a4ddc3770abe39f24d8c1c1168526be2af8377073526b608e8d44895f069c25784ea935304dc6d046c3843a1b0c0d849a58092268e11381909343104c70c499f8bb60a0a4cec36d0c2238ca4cdc38d196d03961d680e50169238e2508e968e3f01944fb463d80ba0e2c19640d187a203422c2c38d19890eee1dd871e842b020410a821706063a0a2c1c4fd06da373a2a7c4911dad0b0e046809e848f18f433340938ea61cfc7054065812601944ca4245892e00dc28683b9068a381a049c1c113c9019e0268fde80cb3f8c471806513b62774033809d133d019e19a8373048a090c046805103d6019c34586870dbe) (ReplayFast.packedGroup 6 0x27c037816d00e2094410880570cc2158c3328eff055a0bac0768f9d063a03e421087a501ca044409a81490e1e03cc0438ce90d051c3e5398a5f146229e4249870e8f4b0c74763816d0f4a1e4c77b802b003e004c47381c71137073c52f47a586a60d8c2954793869a0d74295431d86d20c72384cef71c3e3bf424440bf993a350405f470187520f720e3c1c71e810076137801d04920bd2167c47105aa3a72086c89b11860b3c086450b8f3e3114015435f8f261e54015433986aa39ea00ecde900390b1e29b8dde821b231444d88c311a6234446588c90b3211c474e8ee30eba233c3808ebd0816231a00ec8ab1c3200740868e9f06720b1c75d8ddd037e074c0fd81f706be1994231850b149a112c03788be86bf243c15188da867329640e08b7a858f230c15188d08347163c2ca8912821b387416d82c71c3236ac4558ebb04de0434224836f0346375464980c30aea16242d185ad1cf230c40b984a11ade32ec037835f0a5601c421083f7063e1c245dd83390f4a07dc4b882a312a90ce619c889f03ee25d415189568673171439d87430eb21ad437088b106720c2c45288a911b3099c0cb81b0914b229474e8962916317143a186b51152099c0d8819712a20a8c4ae489f92760a8c4a647a592960a8c49c4709863e1e9444f88b111b217140fb87430e7a1b8437c88a508e21c247578924914b257c452896491b32394238897f131223644c048e5924e24bc49488d9861614545ed48b1915214b448e8471129d22a63a1873d0e421b8437c88a90a2a3abc6628933061624d2454c93f128622961858338913f227c2e2873d0df222940fb894b127225042ea82a318512296491847112e5227e4968471130d1e963d2894503ee259a3d2c7a512d607dc4a347a58b8a1cf437c87a503ee252449b82a31d811e964a98eaf12d91c2648f81f71231068e086836f1b8e068a2b9c2671c7904366f480f90219142e46c82a31205043600e810d1c3222ac0388e7904de08bc2d685a30b1205cc75d848b00de142c45788b3117222c445688bf03720a8c1858b748a17142c0fb88ce8a17171413387430e7a1ad437c81b1032e232c4618eaf11a1068e6a28e78821b030c097401d9c3a0b6c455801d06be044408a8c93018616b473c808980de34b200ece1d05b63864455810d06960d3c0888115003a026c044809e821b387416d8dab11563aec175810d1baa324c06185750b4616b473c850b0cce068c6c3806f00e215640d18c2301da108404e8d2d0a5604541ab844107ee15cc38487a5181622760e18b9c8f4b07546078cef18060e0c2794709957a2adc3848ab88ae72edc7418e5d1541142e4558dab1c32387416d810d018639e464985ad1d76308c01f8dd505d603b420286650836128424f85231b0e142c037809d1da6018c696818d0ae6045426c84af177a2eec55083570aae2b2409e891a8ae700fc0c68ce309b2365c0ea8cef1ca624f2285c0ed1da607dc102896f12c20c2c4ad41a38876117a086c7a50cca01c413788ab1c3a0b6c762822f0b5a168c75d810d01660444222824d042239e471b843b18ce17846d581a308120fdc18f806f11d2142c48088eb11fa23942b988b68a1711c444f889d114a22a4225850a91d3245447a88e9120e23042b9c30b1d66152419c41a380e222ac70e82db02220d5c086801d04de3b1411785ad0ae63aec0598445049a084473c8e370876319c2f08ea9018e068c70d84e883470bac07681a29dc7171476bc7571d29068e5dd8ed315ea301c0d18c0e9d5309bc11785a31d7610823d2ce191156387416d811106ae043400e809b04de3b1411785ad0b463aec0598445049a084473c8e37087610b463385e11b56154c29182eb01da199c20d840506563b4c6cb87a51d522eda6cbcc0b17ce2fe455b8c0700a215845a247a58e3a1e9457b8c031ca614323d2c2f90be6068c3d28aef15f2365c57a4ed3975a2f545e8870917b53aa65d98bbf138e2a8274bc16f0b0d3a0e5bc8e7183862ef272ecbbb1cce35d43754e1f86960d3c2444e1d84de0bd270cc26f1c0f0b6417a4e01881228826fcc2db02a537be03083891ecd37ae1a6835b08c137a607c8c669bbb235c15188f29b9b11dc72b48e7916205dc47344d99f060cac1c484d89b8b16ec2de866691f70b6c47d4db5860236ce28e84ce9b5716f416e8f749b2b0b642df81a91ee923ee47d814e9b0f030c099490582663dec09548fb9f62043247bc44b181922ae13782d705e9228e29484ce91430b5c14844098812228447b847712092286238846f11f5102645188a108da22aa0d1c5f3077223ca063c409065a0fda060c0c70181067e0d1819e8d03068404b86809b03176c3668759133e077c6ef4d6186663f3a645cc8b0905353e1958f830712307269ac1370ea23f4a693c50506c934561d98cf88e1f3cc438786b102c533561bc81371a0a024400786890d0e1bac7f04cc7827a1b8a662c4bf097605cc2b4822b052e17da0cfc19f0055330e255802a996f1d643154ca385f235a261bc081072230da646c4971b6636ea29dc4f10a76145a640c63705ca122263dc5911c1631ce6c0873c8b0316042be8446896300a40b885810afa12c47c54c57827a04dc59745558246155261dc3791362363a615cda11b823ea260fc4fd071a34ca5b9c3691ae5274e1c189d296e3)))) (q (q (ReplayFast.packedGroup 6 0x72e2d18e8e830f04240b0c09702a10516084828e8283168c138823081d303a4718411181ba03ba079c2b31b4d02662b585f880370ecc00d406b89223432034c413081a19c2031c4931dc100be0328a14803b0504035802f003a0ad415682b70da2018c04c8c4500d102660c182270b5a0a5c013835b0e9a1c243cb87a30f4e1e3c3c481a30ae6112c4554069803a1b441138069028201ac0768219013203cc1d98999115226e2079c5c100e2108204cc6d1005e06040c38063005601c400e82f104de0adc15682b5005e01ac0a080690da2089c0318181030616b41088251016602642be84c30af6027c04b81e70bc21594123409984a202cc076809f0b0e111408882eb012e051404c814909b603cc32785eb0a32333c2b240f3888a044409a85d101fe12cc14b86670c5a1794664831501e6141c0b081cb0b8a1cec39e86cd0df217dc46f840911a10586478891311ba233c0d1816081e7118c0794161859a17f2079c0f30f4a058435586af0e4e1c5c3808c1117fa157c1bb853a8f4b22dc0fb88c88e0312547a140f394fa2bdc6018c0f092a01da060c301060e1352034c02f0b5a007415a826f00fe00ec0458063069a01a462680c101e501a600e82b50076022c1a680631c72122c03f802f0b5a089c6af8701003a089c15a803b01160ab4031802f00fe0d346af834f00e238e4763809d09160bc40a0806b09660adc076821908420f7c072811102ae364c24086670ab2230c3d281c315ae01a45c347a5913e22943d281c3172922960e18b828f4b0cd43d2489f83862e323d2c3731e061bb437586d50dba3d64188457b8b5a08446d2857a8f3700dc1ce474d860a0c041a6846507b91c263ce879b1abd0d860c381810b5a08446af8361063a12aa368c02f04de03e4626457b84223dd402b81ac895717ac65f40c18956030226bc301069a14a426b448780ae310a0e5c1a30b1623ca0a0c01d052e0ad41788665056e0ab403584110ca2121c0e5890d1222243c2ea81410e7615ea0a0c2d10b66083c36687590812376c74a8627119a03fc235852f1bf207b445381950342050445e82670d8d072e0e5801d052e0adc15682b500d610443328651090e1c2448988f3122e068c36885db05a21b343ac84090c4e23442998d9512151c262ea85130bee068c2c588f0839708143a68759042209bc00e8297056e0ab415a806b08220bc43328651090e072c45f8917184a0b442ed86270a66242a0e5c74d0eb21b3400e8297056e0ab415a806b0822199432884870e1223040e582d11bb2365429988ba8e131d343ac821104de007414b82b7055a0ad4035841105e219943288487184a1c24484891505a214cc6ec47098ea61cfc2bdc58b0b89121e46d88df11c2235c46e85130ba6068c62a85f6839723040e588ac881306e41668282839706e44cf416d8b1e1712079c5550916135a035c0f9003a00bc7498417083a102c3258661056a0adc156829701e601ac10287a481e723bc47f8911121e236c47c85d3185211b40e5406b840a22dc46088af117e22d416885d50a26159c236870880d300dc64283b91f0d00be0178417005e03241d9806901e603b42bd806b081205b40eb8af2881329340e18a7482db0864454406b8af6007401780c900de38bc035816d1b5634b4038841107fe0ecc15a82ad056e03b420482db11f63dd472486670ab228444dc8a1713320dcc78744099b560ad410c8487114a22a420489b7113d22966d58487056a10244c8889e8af7007401780c900de38bc035816d0b5e01a415a848b07ba15ec44fc2f11ee90d8e0ee808e82fb070c5c3402f81f200ba086c1d106c500be137806b00de03cc00e82b5055a0adc017841d0816227c16d82dd05b2121c0be810c805f22c40358c23005e01c403480f3003a0ad415682b7114a022c1a588b9056a230e6058c0319de125c47548b980c601a4079840506562bdc5f98c0317b60cd41228c0a914b29d45308a330772229447648b1803a0bc4035806f116122ce0e881c3167d22c60e8801302da3dd40e189e6913f16ec2d1889f1ee922ae74c8ec083970b4438440bf9e52027a017c0f3003a00bc11386c2805f072c07980ed0432308c0eb8af7005e33bc05f48a9805e02fa0e5c06901e6302c0e58b9c914b23cc46b88f11d5e3a64296489f82da08c20bec1f702f9226660581c917391e9645f88b7089622ca1b1c1c314750d861b18e76863b0d841ad802a82fb230445788bf117222b444c88b50372145423b8ba480d3128403440899e82297a034c01d056a0adc2318e2f007e01a40d9816c80d3007415a82b708c638bc01f8e8501920f0c044836106b610b421d8439086a02d403489dd133226e45108d6b137d022600e82b5056e118c06483c3079a0ffc6d58e2f1d0a0ab4232834b06a2120c2f5817d0112044a0bec03f003a03b405a817d13ba28144cc8a17144226fc24a8b7082fb0d341a98069807e01a40be40f3803a0ad438780f306391c3e01d8ec681e709bc00e82b7055a0ad40798eff1f92044c08882db1eea15bc04482308e1338ac314431d803a0adc0798dab063a08441378ef71dfe0ad43d287090e1e0b647ba85c11c011e9616d8ef10906054a387c09f00c6026a18ec01d056e1994292425181ca02d41d4842081e701bc035816d1c5e007415b852504de092415a806b1d8e) (q (ReplayFast.packedGroup 6 0x20a214dc29b054620da14fc29b053e1ffa18ec15b02b220b2189c7b11036056c3b742ff853e0aac412428d892e1e92132c1ef0fe9091e2af8f02842f1dd43db81591051051e2d284ce82570e3c040843f1a4d041e62386bd1159040606e826918be171a048c08308763f7202ac09114f2132c52f84b3000628c402a8a7301bf321436c8c391e610156265805509862664264899518e212cc00180df18de36e2048c999132a12cc26584c90986000c02a80df1cd6040451c80b30122232c53940918966132c0018a3114be0ee464286d9187202441a28106812302445184107889e125c53741019332265425984cb0992130c001805501be39ac21e8a3114be040409a813714520e3c1f58485091e126c5398f73190904064cc89950966132c26484c30006015406f8e6b1462297c67e8a7306da38fc1e18d6e81bf297c51885010c0e040406f8a73190a1b6461c8f3114f210fc66040df8202181c2808a31133226546388e890bd618bc53c80df147219347e541018c0e14045188a5f04fe0a2c51c832d14e60db4744855901be29e44f080a314be00dc53783130da61b6436b8c2d0d2a1bbc083810101760d1478040df8ab2361435286f1191e29ba02ac055000628c426584b30bda037c3088a7281bf297c1dc8091068a233a02ac0031462132c52f84c3099212cc537809f00aa29cc1dc8c85092e024436c83451acd01560408a6f1332297c4ca805506660224181838b1c920fb469b4055946200dc4cc89951a9a29e424d838f18e20db422f805508c902465378a5f190a143436c80891872364c10b40558256020c6d8844102920e946258d37004e2412024c37b00a204f404880059aaa3332001c9951332000c3028a7305fe3d2c73584cb14be29bc6c98a6509660014514837f01f201244cc89951b1e125c37686eb136230ac36a86870dba28e409a830d185e390c70b80ad1df20ecc0ed83df09b6034c0a3828d00aa060c2438254800b10fc2e88d9314ca11ac07c80b7132e264c1c78a6f092e0dcc6ff86ed0dd61bd435086d50dba1ac4188830d00020014192832707be091c09a80df091a0f9431c84dd14fd091e3648ccd113d000e2658a5f096629e446e8a7305fe000c1d9830d0dae1bbc7688a6e8007027c53c88dd14e60bfc2658a5f09861324029808101f212cc5378d4d000a000c1ba8dbb14ca1bb476e86a10306091a001c4b31a9a00140018001092610bc02480b705f226644cb8993132a0dec6ff86ed0dd61bd465c86a10daa380c36e86b1061a0c9419383b7076a0f7c1f184a7048e089c0c1818114b20bbc6668f5508a2059c09a8477147217c40568d2b0ada0c740158677076203bc62582650fc5091e12380ad1aba28e246ec995133213242618c711f6518161e8836d1e9618146b742ff89960bfc6c9808885ff132c02488dd02fe06d40d9809f06662654040805314de02241818e490c7a03a46128d1905fe07a246ecedd0111085e7988a788167085c0598e6a91b708f41178e6c91af263c68f898a91a706a4628854c91a32fe45778c7d1791233e7068c84919731bc6a546c38d862aa2464c5bb084115f62be83690631231e1838cc2918b1c2455e41f3847608f404b85fd03e611ac2978d50918705dc28a85931d661d0c39e87210df212f42b48eb691830b6465e461f8bc6187a45fc26918be38f2220c441071e275a45ec2af052522ee1328dfa8df70e7c08886fb077d22e615a8c5a916f37b410e48b585c20a5608482948127024c56748b188ba31021cac377072903ce08482e101e522be21a84648663017c19848ad84b63a9a454c7890f1a05e43cf48a7807237d2452cc891e5506a62a681a90aa513ae1b484cb0a4d0bfe53c8493026a0bfc52c8ccd0d561ab427542ff94f20dd42178493026a0bfc23e87130e2a13ae65c86f11a1e0ecc27542ff94f20dd424981350c420bfc35586ed02ca323c63084eb05d6156453e861319210bfe53c8493197210bc22885d31a1e16541d98375052e264c4cb852f026a13ac37586f50dce1ac423d8165073e0b2c6ec875b0df21c442fb82ff1e1113ae53c8375092636ec4528c610666297c7838a7c862f0da418b44af895e13ac183802a914b0e445378a7906ea0c2424b8135132a26646dd8c8f066602242ac8e4900c23ca41ef83f509fa018c389871919721ac439b8f31199a054c12a8a3114b202b408c8de0913f28e452c8f3314611e961bc89b107351d7e0708df88e13070c54d47058baa31ea361c1dd03c62e2a086c6c302191b46361810d14f91b162e08e108287050c73346af89fa0db41c88d83197e31c461b46198c0e186468e84cb07963a5c4d2469f8682138c73a467b8d0e13c4339800b18650ca62e085bf065117f611f823b02ad17862258ace8baf08ec11f810902a515f66d18c1e8af7048c6a2457384ba2d522b5c5ff0c1632fa28bc6070c3232fa1a3c3470a2d0ef62d4822e818f038c063409998d21be404c83bc8a770de40488dc11b1d1466248842f1c9513d623e81db0c42154a143c09718b9072615082870bee072410e44e599c23182196cc7f0d3e3212030c06109ca0cb2231c7590bae19ec27a8626881309a418ac58b1d350ade2c78dcd0d8a171a159c597054e0872147c39f01720efa137c17302a9094623b82d51b9a3a74382875e848f034c025804909a9) (ReplayFast.packedGroup 6 0x1b0c2e487e90e760b4c7c741f39092212c2e9883f03e6210c2eb88470cce099c36185c90fd21cec16987590c520b3c23580e70f69175e330894883e7212c424883f06ba0d6c1a6835509b607cc33083fd108a23d42a6883b0a6623da0f9c8491096174c41f80290032008401388470b16171439d875912320b3c3f487b51e8e039c0f982f508d63a5440b82af06bd11fe424884b0ba60b2441f81af04e611fc422802f0cc223a4423858b0bae25ac39d875912320b3c3f4854f0f6925ae705891f10021dcc071801c8baf211c2c5883d08da33c42e98919130235443f487b50a5e1a0223fc2c906ba0d341aa85590cce0b342d0854d0a462512164c96b04f325cc4c3884704f2212c142826304d20974413877310021974208801d109220ec07180e1107a09443da4285908e21144258285104e197413988490b16174c2e3873b0e7a1d6437c8c210fd20b6417a829712fd0a16103884484f325cc4c388470052006401080270c86194442488270b16098c2e3873b0d9a262411f823b04da09e44008773054e05643da835f08fe175c0a9881701fe17541648284931325cc0378987108e25ac4b98651104e098c3218989107621242c5884506ba0d3418383010b8e1cec3a187230e42263c42089918a5230fa4c7c303060e0694421850f1d7230643f481731bc526263b988270766056421389110f69261e4c386491095261e4c386551091261e4b5835d0c4221141a685ed0b422104291850f130d25ce4b588450fa225cc42386630412209a4c3c8451096252449c88430a66304a4bac5a5005e0aca4b9c96b108a1f444b988270cba1944424884b0b1627cc2e9873b0e7a1d6437c8c2112ea1fa24c0c2d508ee3a724bac2d9109225ac422897512ff144c2fb49758032008414b8cbd00e925ce3e8896b12dd25c6422835d06aa16fc6c18a250a66210a4b7c209108925ae4b7896b0fa125be4b6865f108d25b60d788e90cca196432688271092212c131858b0ba60b2c2e3873b0eb23ba431389190a5e1fa434087b508ee20f420281590ee525ae3328203104d259e42b8965908e0c2c43d49638ee60c2c3bd4957860e36d22edc2110b52161a163c5db05a20c1c18182c70c4e255c3f349618b763ed24afc94f12bb382c2e3858f1005256e13182b688bb032c22e49578a5e14cc60b883092ab20ac236883892a703341ee49518482093417a494f818a25362d3845c9297169c159445d86020c1422e83dc92930c1c181893909cd251e2d28db29217251c485888c928f14dc29c8880928b2a3c5648c0284b31f5c4358807105a06640bc82a704b1250e3f786650fcd2506235847108da1f140738866927f141c63d49298b2224a249ec35d069a14a4114493b90fa2024153882e92730d7400c802300420d540138303035212bc2a6450b8052006401080270a16143c3d0493786ba0c1c36481830b5a135a496c307060a08447e849098ee21ffc41a882b125a20a22ebc47f0bad0dee484837a926b16ec2de866892672224431877f101a24b442a492f83c6077c54b492d81720402494c25d1c8a382a073c3050606039c1fb492786b6009c7958114924b0c1c18085890b16164c267887a924722442368870923f09a42e3491d84d2098441a491b8b2e162c40749198a72377a48bc9110f8524560138029003200841af49138baa0b2414e828292230c1418180e707ee127c7a745a186ba0d3418383010b42228a364c6c90a26144443e490f91160d741a683010a52134c46e8173101a0aac0aa490d908e205c40082a10ae521a62378868921714d444347f38a661fca484c2a7053a1ff2483c29d103d121e1838301090d24162c98eb489570b74255490384b631da480c3710a55136602c84d88d3f0e2434f472d89361cb247fc0431e6901861c4806091fb3dfc74040d786fe035a47dc55b1e7523e61a78f2291eb12847b548e78686278a3e6c35113a91f267de8c0480db01b479742cd860e0c0c0d241b991ea1fda083c76b0f9a1f243e587d3059a06e405c81068f5b1eac0fb87ac8d7b0064010807482f71af43ec817b0f95213e473884e832f065c0cc87f291bf0c0418280cb08b2237a151c2a30f1d23d60fb87de91e70ab41b044ab86ba0d6c12682d7095523c642c830b10f923be0af878291db212c43f830b10b523ae3de830b0f6d23a61838303108606943e848e7861621aa472c87906162152470c301060a237e2d783dc91bb0c1c1808ede915b0c1c18088ac919f0c8444048cb86022f4244fc301113e2d5a456c5a1099d227e0e18b388fb70c045ed46d38a221b4a3d8c3070602133a3d2c0b915c90ed601480190b4a0ed237dc35d06aa1b6616c8f968da705ec5ab4543860e0c0c2a146c990f214544454229860e0c04014801909a6133c11481888d870c1c1818545182d1af60ba817710111a9660a88228d2b0d741a685288c7306f45c3460783822e1a302c7db060200841aa82d905ba0b6c3e487e30672026c29c86c28a87150c27343b7860e0c0c1db88308be30c1c1818877034a1f62159c5bd0bba32fa12bc257056515b605c86fa8a1b112c3ce44a7911e0aa441a44878b421352227c301140511061808a04887f14cc5ee443d97ba2e1c0f28aa687d70d6c1aa8f3e87cb0c743dd815f0f650ede0d287ce876b16a40c7437b8ffe0a8440a43259ac6))) (q (ReplayFast.packedGroup 6 0x135a10fc35b043d12f6061867105cf0b74173435f8b5610aa173c01900420b8e65e8cf300e90a4e061829301c20b8c406851306ba0d3418185291ca50b8e0618290852b162c1318c730b8d0a4e0618811052316b40fcc35d069a0c1c18088a28187193c326829105de07e4061879c843f16ac3a640c3818607e43c6829105ce030c0fc87a304c6172439e86bf06b6190448d8257043e02dc149844b0f2e1d342d588a902be01bc3b342938b921cf437c835e83f30b9c061891b052216f414981f910e2203c25e88230bd20b8c0ae82950f8512f625e887b1d5e1d4c360825702be05e43c0806f0fbd12f6017830706020c142d585871de605cc12b86790eaa057c7608781089203141ee41f985ce030c48d829104c6171c14982e70186246c01782910b7a0c1c18083050e7a1afc37c81f90b56161c2e88ef30bf205cc224825707ba201c062815f0ed907e639e86f90e861c8414882e70186246c32086c50b36202428a85f70ad212f40bd81f90fca151c340815d0f5d166e39e86bf04ae166c320835d069a14ac0bd81f90fe23ca4636459b8e7a1afc2cd46c58d7e21ac2cd880685270b9c061891b01c20a443208307060a0a4c18586c50b62213c4b289771896112c2e488ab0c511b1614880c30c821ed43a9873f0fd2382c36247e99d56203a3dac29105ce030c149837b060200a400c85670a0e134c215806f03111b16438842102ba245a1bdc44b077221c42b988068527200c42b8c63085601bc3e940c385ce0384017829101860dec18a884f0f6a215c131858b0b8e1cec39e86cd0df21b1431485e905251ed607089650b1e098c2e3873b0e7a1b3437c86c5185218a42e8829385620a4c0ae88ea8d8b175448981c30bed18a640c830b10390c562de8307060a16bc065858711c21744318862d089218a413183148c5300a400c887102be1e04717818d19b607e43fb437b85221904061837b06b60d3423280e10192152e3cb830b0f3d030e17382910c8216f41ad834d125a174406184650f46098c1bd879d0b921cf437c8c290f2e032606488e086f71e740af876681870a44173837b0a96030c74985d784061f7a2a5c87108df057c3c0437b8b7a24b42e882630b16171c39e86f90bee141c46e42e785221904439815f0f0601bc10187e0852300bc0708291106e252c0fe83248523038441a8291105e14b439e86bf0df20b9c757881485cf20bc1858829060e0c1462585af0ffe09747584291905a162c2f685bd060e0c142e2873d0d7e1be417385e918960b8c49685ab0ffe20a4225837b052e0a421bdcea506bf07442b342e7906e162c40a82e7053617546148ec11052112447080cb0f210b9e40a85d50ffe0dec49f87ff102a0c1c180837b0bc23a94414817319fd0b260d68d6c847324441ff876883fb169415940e18592038411c82e7104e20fc237815d0f6a01bc3e881fd06bd11fe2358e4c88df20fc23f882686bf0a1c3f442e7904e20fc42582e7108e19ac237835f08ff057c3b9435f907e212c01480190042009c1af847f10750d7e1318029003200840138e3d0e760d7c3ac815d0f6a03cc40b8d811d2a1fa4235874a88df20fc42582e7108e098c017835b060a0d54181846f0a9620ec71e873b03e224546ea88010532205c07984890f6a1ce46e6883c8a9700a400c8021004e11fe4a7835e88df0c1c0148019060a0084013842b0b4e1b142c385e3102e0a64400845d06bd0b9e32988490552194c42482e70eb61be42e98c291076057c20b877285cf3ba4167846b08da0b4e3da80e7107908e60708827059220fc1ae8355108a08e410482010fa21fa4166854d0d0205743da4239847200bc07082c9104e21143388f7f069a0d741838305041208043e887e90b420b9c2918f2903ea18b46504239805e038441382c90c7e211c7bf8307060a0acc2b586030b522004169829903e72ef40e4c1d102a90386070864501c2196c07081ed039208e412182f48393212c42281c903f61fa20e4c0e103da07241398e0683db0d3400c82b90c26022c05f41c981c20c1c00c8305004225c430188c100e9038607081f306aa0b2441f8307060a008418181c90fd2152c0f6863301ce031c3da815b0ee507b60f9834d0c9e03840e487e908de211416e835d03da06844a2893d0a4511be18182dd060a0bd411f823d07ee18cc0f641c983e6193c0fd884481c307cc327884505920c1c18180e11086152c3f481c900de07fc3e842d3982a205a0e4c64b085103860f9864b05920384037842881c307cc32584db059220fc41e82dd005200843e882d308d611bc3da842904ea03840e4874b035a313a169c1f30c961f44164835506b60b4c242862f0852072642481f30c96211c133858b0b8a1cf437c86bf0e761b3401480190042009c070801d0392175423f8816839304d442481f30c9600a400c8021004e072423fc8bd06bd072640088470b16205c4868acf1e2e0722169c8490c96211c2c5883f0b8a1cf437c834d0b7a0d6c1838a1f17fa108424b8c0708ca31bc74585d10bd220042fc82a1102d07ce42482c906b6006401083551096174c23f87d103e6120c41e82d31086175c423858b0b8a1cec3ac891913021fa43da874b00e9175e421884b107e11b41ae83550cc221142a6853318210b4e0f985d7109620fc41e846d1092174c423866704ce) (q (ReplayFast.packedGroup 6 0x90e12184aa82ab07e406480c301c20d741a68307060200a400c83050606145433486670a520a4426784d3187e06240aa827305ea092c16d82d7093e0bfc1fb8813100a200c3d782511021145606480e1060e0c0418185a5099e1454507856a8a2b03841818e3489db237426bc30105c700a400c82e2897b12f43e94477906a20a4415883908ee1eca25ec7df0faa1f8c3d5847792620ada1afc35b004e0d7c08741f98192038423b829706ba0d34180852903f2134c0aac5ad02e60d341ae85290606394c173890f02aa144c40842e785ce223a23fc0230042009c4798efa88ef032418383010b4a184c26743cf8b4a255a168c17b0025088e24483f683e7163408041c98e8a037433b80ee819307cc06485a701c2030c1838301060a00841818a0f1c6a161c2e885e30392207443f887b05a218041ee80b7189203e40d7877b0be209a42e4873b0e8a1d6433b8627123203bc29787f101b61a043de41c983e603242d3830301c2283c18383051c6a161c300830301c207cc0648e35039211641a680190446022c0e98f4084470c042d3830507ba0c0c71a8a0f005200640658191160215ac72941c98606283c2d38307060200a400c83050c12145c1ee8e5313462c02064c0c9018607cc07081c9044608641ae834d00520064181852b03222c047294223860603840648459018607cc111881308ee238406587a884470c0c07080c908b2030c0f981c906ba0d341838021079e203c23b88e11892089c11181a51602220c72985230ac6378c3e485390fed0f3e18180e10192116406181f3079e204423b88e101961e9a23bc35b069a12844718e8b0cd511665db833517650f3e06181f3019207242c685c50e7a1be42e98904839321fc43d887d0b1617142e9873d0df217e42fb84490392202447080cb0f3d0ede1db887510d21f1a1dbc3b70f7611b43dc43b788e211dc42e430b90ea1e140ad87c6857f0abc04542a78fbe15cc3e542a183862dda11ac89310ce11dc3e240c9857e076c07080c3046a19a415086bd060606bc2ac80c903e60fe4250849f054e0bbc41b8835076e20ac3b8820b0b260c8408086b917da2f9c65c8f30857f030c11a82a10d7a0c1c18181a5035e038419c87c905de0edc41c85390fcd0a4e14987f8854f24ec46f879e8543032420881f28527250c15387e4846b032414b81f306ba0d3433285230822030c070830700320084181807504e60bd412482d90df613b43e4894512161fd2064c297018607cc1ad8019060a00841aa83030cd600bc0648235018b09d465e80c505ae12ac49383cf025d032607080c3052e07cc1ad834d00520064181846505260324037818f11523efa149c35b0cd60064182802106aa0c0c11ac07504e60bd412582db09122d9a0f9c29306ba0d3429581f3046a1592149c96701c207cc32d832504c6196406188ed06b60c141aa83030856108439c846b0912152c6ea80f312be3b5c31442358526259c070823510a2163c29781f3018623b418283030cb2196c1928263059610842e387390e7611ac65b429392ce08d4428858f19e207cc06180e111da23c42e982350a5e189c6ef862505960b543f8846b105e23ac332874b085508d629781f3018623b44b380e106160a4c47885d30a5a1cec39187590c4e377c11a87eb0e621b0c429429381c207cc06188ed12ce0a4c32d83248527163429783050606098c16585c70e7619643ac847f0c5507ce07088e503e6081c19241f3818623b407088e5060607cc185829312921f2429988528527030c49c41f383e6030c47680e111ca19741aa835d0526154c0f688c108550a4e06180e1060625243e4853310ed07ce06180e111ca0d741a683550a4607cc2a6894483e7030c4a4416192c61dd2061c0e1018605840f9835d069a148c18182018d92394a0f9c6430402058406185bd01c20c1c182829303e6252c30188e5109e0e4c5db8299182a18a2149c5bd0bba08740b080e1060620241858803141e252a10ec307060a176a100c16101c200bc4a58645064907ce0708303141d05864ba80c306b60c1c18083050526086410e865103e60a8425e8889106a215c2d58c4b057e104422c8781093e0f740ac82011f921f0c0b087f6897b030c14981f3052e05540b9835d069a0c0429484d286bf025c63a42a183e60a5c0618293043a1944150835f106a20cc70585730e7a0ee437c85130acd0d7e061829303e6167414b82071112382c39e86bf12061dfc631806f0fb90a8614b888b111e20dc2b980b90f06082403787e081bf2edc19a85730942127c5d880df177507ce0618293043a19441ae834d0a520a841558bbd03e60b9e289888883e7030c0f9829285c7062426941f3869a0d7429481f28543222c1038836843b0a4c061867105420b9c44785911c161cf435f825d052e087462c87e100de0d7a150c0c30ce20b74149801900420a84438886f05c60a5c3ce82af1036144c38242a18526165c06186710542222412e85c90e7a1afc37c84bd052e08740b9835d069a0c1c00c852909ae02fc2d5808b10aa0abc2f088208543030c14984b301c20e4c28a8547176e0a84352454787260d741a680190a523ca405f85131c72022c091811d17f62cb455a8af1026e33f228ac2930b2e030c705873d0d7e097425e8297043a0d7c037893c86bf05cc1ae830706be) (ReplayFast.packedGroup 6 0xa7c3d1893112ba1cec3ac830b1d2a369c189429f8e021e7212bc0c900e2050c0a0802704663ca4182802f060e07cc301865b00e60d6c1aa848304ae0a7c1db425786b60d5424180271776095c14fc1510226178c620842484af009c00c80cd06b6043c12b85890ae2169c4848ceb03e9095e18083050c3e0f740fa847683e7050c119814106b60d54656824d04a61704794815703e508ce0648029003208cc01780730a3a0634309856b04823a8412b4233846616ec148c02f0ad508ce0a181410cde08be309802f12a215aa0f9c3b7144105e63b387a30f3207cc3cf4143819205e40a18659004e106c00c840d019e319c2d48233045e09b4148423382f2009c0a180c90836006420680cf04660d340458211091e0ccc2f68307060a18543018293096634f446b42938052006414542338b5208441838305046608c41208602851701cc0c6414382f216a4064841b0282117432c865d0caa050c41c8829106a1dc44198ead0e761d640f882c7102a03cc2f187b3043a37342e0882a84fb0aec2d482331d42045c644414388b605e415d865904fa127c01485a90c3e0504064835b060e0c0400c802700e63ca449c84cf031a3a8400985fd022a22640e888c5128a303c6018ba7166607740a1427d842215ac17789f084b720d43b8882b01ba22fa110c5d7106905e606480730836050420c840d080219740bc87ff1006203c3e5858f0cb20824499417984fa009c00c80d3041a088439d873d0e8a1afc33b817904b602e43b8876b0cb208243bf425b90b61dd441487d3109a16d4165891d01ba1b1c32c81991292214a0bcc179123a03bc14580dd109905e63c0876b1cc605e412d877a8517167448e890302220a944154221860e0c0414f859d0526247405c828b0d361afc11081731dda05ea14fce0b10ad0a2e14588350ee220ac12e81108517225c14581110527382c3c0428b9c16219213fc0290032063c100817b158d096e2d28307060200a400c84cf09aa184c69c42579152004a116c5bb0b3e32fa100c29f102a0a943fe41fd860e0c047bc41f58f1a0a643c741c78d6628fa0b0c065139105062de85dd043a0324039802f197e0ed40fe82d081bf0d6c1aa862f0905032618180e10186283c06485bb060e0c1401085cb0b9e161c2e880df0ad6050424381611892060e2dd835d069a00a400c80230042009c2948d390312191c158836082c3030c24381730a0e0c0c070834d059a060c03785a11c66191c33087c902aa05844498885106e1e0c29c81590ff21a043e2416182c2071c409880b0eda14e40ac87e50d021eba0e3c59704ae37b42fb41618ffe1dc42cb825b116e17da0aac155106e0aac3ff415585520a944084141860603840618a0f0b76037c2b5879281bf030c18180e1060e172c1808e53099e037c0a086470d91050606f83070186038418185cb0602133c2dd8a0f060a161c2e780c906ba0d6c014801906aa17ac0aa865f0cc215940a082cd00de155c6f18191056208bc0658325109e057c0b04141860603840618029003200840c68c491f7e05040bd415581be0c1c06180e10606172c18084cf0401037e18180e11e52030c329863f127225243e4890b03de03564a287f48193030c2dd80e1060e0c041828303019203542cf8a0f0b0e15ac300815481ab032406185bb01c20d341838019004e0c0c2e58a0f1e42037c06a81c71e82152c259830106062344716833518fa2f9a0e3c0c90186172c2dd834d060e0c0c0708a0f1e42037c0e38d47090e152a0e3c0c9018616ec070834d060e0c041818a0f0b963c840aac4cf0a96037e1808019060a009c20b89528193032405f80c30b76084418383050b46161c138835d069a037c11681cb02aa060c2ff852a82ab008462440df818616ec1088307060a168c2c3835d069a0c0428b852b0a521984779818304fd03261a680190115030e1838301019205544a381f502aa032425980c301c20d34183830100520064010830305160a4c719807501ea38d40c484e709aa16ac196866b093e101424e874b038e0c0c04e870f02ae0544170811d0372135c17f80de89af1f2c10187fe893b12f41018476865b0064010807501ea00bc1ad8029060a0d54181866508421ce424482db197a35b40d68097013e053c16bc11d1d8d0a4e064828b03ea135a145c0c90b5a07d406180e1060e0c0400c80230042009c1818e3509aa01d462480f506c23e1400e82b104ff1e24101879083eb03240708301060638d40fa892d03063bca0fac0e102aa0324181832d1c6a01bc1a68e33005e156425980c306ba0d6c182849d0a2a32ec213842b091e199424f891107ee1c7411f824b049e06dc73585eb04fe07d43d387910552116213fc27f00420d54181828b1ea20b5c04d833507362c8c55689b117cd07d618187c9026602740fa852d176e24bc149452d86060cd422c81bf171d14561ae835b069a0c1c18083050b560f7406085871e4212840da85eb0a2a19aa24ec3031c6a01bc259835d06b60c1c00c8305004e02dc06980cd076616ac0608173036a161c2f58515093a155422c84a71252204415487fe893b0c0c24e8f408a2b0abc25582f4865b05540648301060e30fc2698303034a030c1ae830506aa1594794806f0366155c213842b093e1b6c1fb42d79c5a2fe41968b2a85231e243c882090f41))))) (q (q (q (ReplayFast.packedGroup 6 0x61e060802306ba0d3406481871d1607e4291807303e507e6060802306ba0d3418383011321061e0608023060e0c040c38695187d061e1a6835d0046148c0c3814b06b61194605879d092e300a0c3c50b02b70304011815b111e104c064415b804603042e180c300e610543f0878304ce056c0c3887d11761d1433b84150f060d741a683fb10ce037407780b711c214ac0f9418780e60c1c1808029060a16ac26a824307ba3ce40bdce6f05e9056e011814b01820d6c1a684651d16204470580c10b86030c1fd802310ce1d1438d87430d6a1cec3ac80c106b6052c1a684651d16204422488730b86030c0bd84150f0601cc3f0855906660ecc1aa864f1126120c4a0815b07d23a5424c87c5104a0dcc453818711b21fe20bdc023018205ec4088e8b0f4d05ee10c817b00460d741a681f58a5207ca0bdc5c300e6030a0a5c0c1081e10340614107884a052c07340c182f6041c06082dd05ea09ac13981f386023bec26982d082f703043288297020e0304011864f0c9607e40bd82af056a07d40f982b50c96193c1ad834d08be07f41738c0a83fb0d6c1a6845f052e07f44068513181507f61808e0b0e7a1afc37c8ea50ace05cc26986c883eb07d4492837b10ae215440188190a26382c2ea8c7283eb008c0f9c88f1022316403987e082f7008c0bd814d829a1e9a0bdc0230f4e0304083864b0c9e008c1ad834d08be1e8c0bd850b181505ee14b830111ba134c137878c829b14343cb41478c9e14a2083c0c10c9e008c34a40c180460d741a680c10cca14a408341439a7a29cc53782451461041e06080230cc6030c7948665129224e420d89451112222c08382648267006401380d30286332a083c88d10aa1dfc44085d312321d5c75640c1819201c4011835b02f607cc4b08073005e0d740838133197e17ac156802306ba0d340148019028e062405f80c10a5504ce011835b069a117c0bd81f3020e090c017833306ba316c4a882f5197e08fc2f5814d00460d741a68019011602fc099852a829b0d6c1828355060604bc084814c83e70d6c00c830506aa009c18180d3028609ac0f9410780460d340bd835d0032041c2d6826b03ea0ad4045852b017d07d61ad830506aa0c0c0f9c2f504960b6c0a6c48908a5041e011835b069a117c0bd866700e60ccc18085b1020e04cc04e814d05c506e611f8cdc829b008c2d884b30ae201cc2ac83330ac607bc450814d0f9607dc3f2414d80460c0c17f8bb715be00dc772837706e62fd2099c4b3004604cc3b387970f4e1e3469e80b9055628b2083c02306b605ec18186670b6210942b78073005e0c141aa82f3020e02fc04f85631ce6053404b81978912362c1fb414d805200841aa809b035a0534073410785e60bc414b8303004616c421284b30ade01cc017855906660d6c014801900420d5404e814704523b1c50c811d1ce607bc0d681b904aa3bc42d980d91d861eb438e810704ce065c0f9895d1dca1d1c01b80390d9624a43fe41f398ae2aca083c1070fc105ee2e580230cc209dc2dd835d06b6090c17a8695017e051c2f5802f197d051e1a68019057d050e00c8027195505063c3879d02b61d9a079c15f0ef9008e0a381430282008c3378f7f01e6044c0bd85ff0ad608740328201176d05ee0a18141028e008c33780c90b3e05ec3d8829282f7050c0a08147004619bc08980c900e603cc0fe8e8d040205ec59b82011ce1044e10985e3045903ce0a3814300463dfc1838305005e180a011c11302860324199835b060e0bdc0148019060a0d542ac802f00e60f3c01182bb031a184c30a860302f632b44ec89cf13a2272c4e0842f06ea124476a40238192050c0f980bf019201cc1e780190052044c0a181f306b60d540a081ff0912063424183fb01e6194c0388f2903ea00bc0a38333069a0c14011802704fa1594069820102f6384c13f8bb7048a2d2a0ffc0c9028607cc3298305060607fc11983f7047e03241e782228467032479480710226050c0a08425076e25340a88117017d07fe064814303e6194c5dd80c900e20f3c0a3811302860c1418181ff084a0fdc11f80c9044701cc0148019031a3a8416841ff8b4e117445885e3040107d62e08579116210920f9c073005e0ccc1ad802900320d54308856b0a3a0904656818d00e23a844b0817b0766273c4e885191395051e0a381ed80e603220a3c113057225441488307060207b40a380290032063400941ed82e607f4751817a82f3248c43241138286050408981790cde032403981ed05b21e843c481ff0f1507b6064823300e601c40a18141022605e433781ed1e520bd411e879d0f421d9c3c481ff0f160d7c0ad88a50f0d05e632b814301921e743c8815f00e21d9a089c653005e08cc0a1814101920d6c1838019060a009c0f9860300e23ca40fa85a9043a255c2f186010226088c05b80cf07f605e2111c35b060a0d5418188e1077a109411f8c89044507d60f9802f02860c1c0fa8deb0c0231ba0fac0c900e20c14017830703e6180c32d814302820d6c1aa830304ae092c14f82e505be32041fb83b7177607d444a87b2853f095c1248141004e0064119802300420c0c25783390ac9095e0648143028201cc32d802704663ca4182802f060e07cc301835b06aa095c14f848907e61ca40a7429f819205040a183fb00e2009c1ad80e7021e) (q (ReplayFast.packedGroup 6 0x30e061865f0f3a041e011835d06b603040618647005e16ec06485cb197e17ac32f8355080e120c1a680cb00060f9408481510a563ca2080c44b106d032e01180c30cbe191c1ad834d06aa032420f840708261e0c3bc878509061ddc65d8775089611b460340c3805e000c01180c1060e0c14061807300e2040433585bd0a86052c0ad81070eea1e043b8877b0ed61df413181790bf61d0c3b686b50b5e379c6258cbf096e1dbc2e880ca820f030c039807102020304011866b0a86056c001891d020e20d441787cf106205e43a186b502ee379a083c0c300e601c408080c1004619ac2a1815b005e000c1f2815f020e21c43ce886d0b16096417783148297030c03880c1004619ac1d9810707ca030c03880c1004619ac1d981070ee21de40ae87688203030c03880230182193420681010eea1e043b887830f0a16540bc82cb0ba61cec39e87590df2376429785650a0e044617785f68203030c01180c109421004206864d091e01c4199855905ee24740888765106e21644478867112616cc0c7858f073e037408082cb0dfa1cec1dc847308ea2fe450d84631b7d044606180c1081a01cc00181111052214442b88c30fa50446060891d018601cc18180710046193420684010942055409a848f00060d741a680290032052c41a887b112221940c38111077214ac0c68f29160205ec5f441878ba61a6c37c8eb68297030c200840d00e203040c7873b03e2061c415825b073e03741f380b7077202e40a58790830f030c03984010006061c3ea88c310bd061e0618071081a063c39e86bf1bae1be439d81f10eb21654250864d091e0ccc2ac82f7073e0374080872f07ce02dc1dc814b0f521d8416585d31bb211cc2fa839517f1052e061807300e2008c326840d080212840aa8135093e123c199855900060d741a68029003214ac0c68f290bfa05440bd8d3d1012052c08e822a82f70c0471d8b0118562fea0aac15502f605640c3418f80463ab40bc8858830f008c0608829105620dc128883882f7000c01180c10f7a1ecc3e287c311861eaa0aac0c10eea1e043b887850eee256c3b4414390aa082441440cb853a0a52045c8590a262152001c3010006134c2e68003090e030c1998307060213542d685ab0b123bcc26984b30046030400c802706061564039856302aa01c4069808b0e3a032c15e82c51a3619ac2008909116a030410184bc81972edc0bd8ade8117000c24380c3066612cc01180c10602134c18384d50b5601c424f85ad0cd6041c013801901a6158c1ad834d197615640a180270032034c1ad8355060602740658aef1e0a022c1cc80390dd62a0428d8aca819700dc0458bf901820ee410b408b86063b941bb837306f22ac2001c02301820c1406580c90006061c017808b093e01c44b0866b0c6618bc7358564830f0324011807306ba0d3429484ec8117000c064833300460304065835b069a32ec259855900e601c40c3809d09da132404584a70536063c05b88ff02a207e433581f3180e2ff455c8c3b165d07e601180c1060e0c146258815055220920f9c0230182193420082350552162c41581010ee1063e14b802306b60d3465d802900320c141818d39047e0fdc212848f031e00dc1ce8bf91b222ff20c7cae715ea0124542408b81920c0c01180730116061c27685630e3a02742ac833301960d6c1a68cbb0966063c0f98bf9176e2ff40918f6483e73b941cc8001006e1bac3438c3303472a840918a84831f30145fa8abf182201445a2418781920ccc2598d3d0307015405f414190ae112c447408b819201c400180cb0282100404580230f2e068c3cc87a30ece0ee4080408b8046032c0648333000601c40a0848f004e0064067855906b60d3465d84b31d22022c0a5ca6b0f3628ba0a0c023018219ac083814080070324199802301960d6c1a68cbb096600641aa80270606172c3d8841f080e10640a585590c8e158c241871d0006033c0a68d471a7a29ac517817b806e3b92001c02306b6052c32385cb01921ec42b180730832101c1aa84830ab2107c2e7833301960d3465d81830006027447f8151076e05ec0c38bfd180e271c55c418786062f945908aab051a2f7a0bdcc0118122aec61d8b30800712cc69e80028297008c2d040cb86020c1c61f85070b560ecc2598023018200a400c83050606032420a8073081a104c3358671005e16f462585590ac632fc0c485d10c5e1c740a580cb07ba11240ad817b102a1dbc41182a9081105ee01180c10536159c3a9873f02f221c4237883482f303042c5891f0b8e098c3b8415b8046030441b88ef10e5052e01180c906660304160830d0dae1bbc1cc8bb705460a6c41240c180460c1c1808029003203040a581870cc2030c039815b0b561354121818904d63a2c0bd821e82b700a40c38661018601cc00c80c102b63a2c0c782d082b7056c0c38661018603041fd814b082a0ccc327802306b60d3423281f302f2162c0fc8bf91b22124c42e81010ef107e60ad81870c9e052c33080c301820fec0bc858b082a0ccc2ac83b306ea12546fa885d0ef200dc08041f382960d6c011834d08ca07cc0c386610186052c1ad864f06aa03041fd8483180d07ce0a5835b030e193c1aa8661018603041fd848317fa056c0c38661018603041fd84150666052c122849710e221743bc858b0201) (ReplayFast.packedGroup 6 0x9c1818bc917862f5403780f906e62b8c7dc8b1900ee045460a835b004e043c08a835d069a0ac40fa407780060c040618093084e0c0c04c80f915c603d404d80c501da127c247813505d2055c03b809d0111031604c800306020c0c4a4893902422f245e1855f0191030e060809b06ba0d6c00c8021004e16ec2e585cf083a100c3248655197e252449c85eb00ea048408481a10d020b7c34e409b8126031406080c301b6172c65f809b0c6212ac336409b860e0c0c04980c506aa030400180db0b9632fc08384e702420c0401080e1021218bc0aa842301ce052c04d843d01a90556014802100de0b22070c093018a030406d85cb197e041c00c802101c235b466d807481c3030404980c501b6172c65f83070606030c08384e70132006401081a100ea1a5407040db8606024c06280c101860c1c01483050042108421586710cce1ce407180fd00de007431b86330c5e09542738cbf035a16c449e88c0818b170446440c38126000c1838301060a0c0c2b58603018a32fc116860d084210ac39c80c30c6604845e48bd102b62f6a061c35b06aa19bc0618488818b0c1418386030ad60d5404c809306b6006401083030bba031406d89391292038421180750242042434081968213242c08487f48243000c1808bdc8213242c3f987fa81c30c0c180800308162f245e18bdb17ba156c06440db86aa0264049800306ba0c04215866f1112036c44888c10aa61fdc29b8bcc818b024c18283030b861084215866f0e720fac061c2751e5502660498305060620ec0618099018a211c2c78279018232fc21080e10e720acc2f1846b10963b8c40b40c5821203842d080c482132114060800301320c04159884b1272252421f884281c320fc049883b06b60d344248cbb08960422062c0030caa2124422835d069a0c0406240998b96211c2c485c5108a030c070873d18d2211c2c480931076000c1828303109202641df83c1073e20fc41e849f080a0fdc3b980d9117d03862b8857700060c0401480190b4a15ac10e88411002064436940999092026407082ab10010386424884500060d741a683010b5a031629188410a1e2f6a04cc00301260d34424873d0df21624422883b06ba02643ca80c50b5a148c42086c9177a3afc1588816818b2124049883b089620fc4238845100202e43b980c50ba6212c328882712de01bc3e840c58a2631ea049c00306ba0d3418080c5108a024c2c485a70b9616ac2d783d71092211c2918841100209742e3850f0e861cf457287210df212fc25d821b0ad217da049c0c5018203841808305197e024c22483dd016e04842078411108e1dcc0aa8269060e0c142ee86511896212441388170b160a742e3873d0f2a1afc46f8ea710010556062812108221dcc207884704d20064010828500e9048607080c5018232fc0018301107e04844a585e31096205c0aa8179178e11b423882d282f311ac06f8e9507fa0ffc3ae88470ee61cfc0bc4155818a03840608cbf0242178c40b894b109620fc04984911d2a1d7439f815501be0ff41ff88470ee605e613485c882ab000c1808bd48243031441f80e1018232fc0498003060204840aa849117a9055607080c5018232fc0908301012620fc0018493178d048606f862f1ed1024e0018301012612845e840938126042600188ca8127031441f8845060e0c0c1e88601020e024c20b83fd09ce1dcc41e80df10860424425864b02be209a084c003060211b42998bd881270314424835b0e9a0c1c18288470ce2199c45c8c4b1002024c40b40c580060c0c18080c51785036e444839310e10316070800306b60c1c1808305004e0c0c06d841708220ffc07c871f021219c43338621024215c406f81070bd20f743a6871d09ce0314064811517922b8c5ea8b1907263ee2090c0e100060c041a680db0e3e03e4084835d02f232fa062c34d0ebe048406240db81b6038400c802100ea050c001835d069a0c040aa85a702f316ac29181778d922f6a0aac3010006280c65f814b17b605544a5860112722f445ee815b8ab6125c437415586060c1c0d280030602041c5ee855b10de03241fe86670c5e3f520a5c35d069a17fc294414380060c045e4410986020c142d383dd0c0232fa06dc4a101b60d341ae8301060a0f742d385ab0a46000c5ed8301060a0f742d385ab0d91041e316893881b7000c180871f01c20f5c65f80b707f2103c1838021060631240d2835d06aa032408388650eee218413485c90e8a19dc07780db0f72273400183010d021fb429a8bdc820f0c84441877d04d207242e440e180061102064c8cf10c5030e422800306ba0c041aa85bf0b7a360c421884b0a66282a060c44f000707b4001402386e63ea46db832680070d341ae80030046030c29183030192030424f8f290d92032e5f98abd181e2dac60140c18196008c060835b069a030c06480e100d232ec1ae80030a461f743f087d70fb21f4c28781068197032c06480e10186008c060835b069a01a465d835d0006148c0a58109018603041dc814282970d341ae80030046030c29186c915ed04263648c0a8197030401180c30ce20324070841f00d2000c0148019031a008c06080c3004e006406780d30ce23a3409180ca820f112c60540cb869a0d7400180230186148c36840c986660322061c0c10196041c061815f0f21))) (q (ReplayFast.packedGroup 6 0x103420080c1197e162448488970b8e1cec06d85b9011616fc1a6835d017202dc06e8523000603243348303004239cc316892d01aa106c180840d0802030465f85891212225c3198c51032a2f545e18a0107c60bb436340db8042035405b80c901ba19a4200830301160d341ae80b90a46103406085bf1ce618b465f8589083624b449982cd01b5037604580b9060e0c0c2b184e681ab022c05b80c90ce2150c335408b8192022c010883101aa21b403880f281ab022c44180c91062098c05b88850b1602e428380d50c9a221c2e385d30e7a1be408840d58116220c064883104c602dc442858b0172141c1ae834d0a4624d433485c70e7a1be406a892d0ba217a448385f681ab022c44180c91062098c00180b7110a162c010841b0efa100443085c70e7a31a4405828f081a214a05bc0c90172022c04980e1106202dc108821310160a6440f40b78116038405b886d0172000c305835b06020d542b582b30b8232b4443886108da27fa05bc08b01c2220c064883104c61d8c05c80030c22008419983010606123c32c841b081a190c440877d0e3e214c443856b0b8227d406a80b713fa21841be853101ba1bf47658dfc81c302e42df82908193032411780b8819303241a6835d028e02e2064c02100e202e418383030192139c2b189488193032405c85070116220c44288870efa202c2c585d3123e1cf437c82ab0bed032618180b90a0e022c183826b0d2a158c33284e711062214443877d10da162c2e9891f0e761cf43ac86f9059e17dc3df82971e5502e6010807300060c045ed8029003202e406440db8faa082441540d980e6008206ac00306ba0c041aa8d83141502de001830113f1022e01080290032022c05b80c300e603260c680c4818f07545a340c58006074444f40c380061f6a05bc00306ba0d3418080b70a55022e001835d06b60d341838301011606bc06180c5018e14a411081f70cca1fdc4388f47019213542d585ad1b720504407817516a5032677d826b06ba0d3429480030c9e0c04502847f05e9031e061808b035e000c1808019060a031a062c08b03320312063c5ff018e3e4c5028e6a818f0f3c2e640c584ce000c18085c90e861ad431c81b08187022c0d784ec8173008403984ec8117008403984ed09b6000c1ae834d0602022c29480b7940628142b540938006184c18089eb13da15aa045c02100060c1c180802f00e60f3c3f087df140a01c42c585c50ed61cf437c808b002613540e685ab0b5a1f4c3e580b9054d022e2838003060a3bec73585d10bee0a5c15487cf0c0a332a03bc14d17a1008603b808b0042024a04dc12911c500862ac8003060e0c0417b830317aa2f2424a809b17b6158c5ee84e7004212845e88e670dd635a45c340218602000c5ea830317860d6c182802106aa009c436832110ba0fdc07380c70f761de409c831d163206e47d6879c81370c0c00183011786323c37586871f362a9c04e809983ae297a049c08b0126050c001830117aa2f4424a84a1107d024e0018301179201dc2ac80190042125c64d883f0dea197c32686650d62211c425882712da098c03a80ed0822101441d883d056e058a045c0030602281403b802f06b600640108355093e026403a8c8b07e6026c244808b05b63d5c31c801281170d6c1aa8003093e026403b8019004201d4645809b09120c041838303034a28140178305011621d4416886d05de2eb4301866b0b9e153c3f783390125022e1ad83550006127c04c80771916026c2448301060e28140178305016e022c1fe89110ad6180c5ed81d51759022e001849f0602281403b802f0856022c414865302022f4205bc003093e0c045028307060a057c1778bad0c0619ac3c183fd0116314c3ba409b893e01dc32786470c82120421583e504721de40ae877081330264001830101da127c1818bc3140a01dc017855906b60d542448483026a0ffc0458bd117920dcc24b8fc31cf9022e1a6808b1add0266001830101f22b8c24f8303178601dc2ac835b069a18cc3208bdd06fa026422f8bd101362a9c04e8bc91e1e297a04dc30300060c045e189c7179102661808003140a01dc01786370a86055424f835b06aa0ffc1438484812714e45ee408b8c02183465f40778126026404d8077080a030c05b87430dc2000c045833a816f05b42e482690ee9022e049809b00ee10141828303093e0fdc06180e701161dfc3ba87690b1e05b439d873d0eb21be405b82070ee102de32e865103721e0c3c282970ba60b542fb855b0c4d022e049809b00ee0c14181849f07ee036406180e704d2172439e87450df219dc07780b70f6e0564414865d0ca206e4045885910b60a5c2e98e14816f02dc06182690b921cf437c809b00ee0c14181849f07ee0314073858f0172032406a80db040e1eca06dc09b00060c14181849f00ee0fdc06280c304d2172439e86f901ce032406a835d069a0c040ac87ff1d26149c417851117b5035632e865103720a5c06a878d0f4e1ea449b85d30bed035614b82af056a1ff440885131bed03263e087a1101a056441982b50371030e18283030136127c061807707ee039c20280930f861e0442b824b00060d741a6830102b21e8c41a865d026606e415a852905ce1e9440740c5813601dc20286bc80ef000c04d80c50c8618840618093084e127c247835b0602) (q (ReplayFast.packedGroup 6 0xb60168186834f0dcc19a80391dc9069624a8cd8831f06f454d402d8026063c016809d032d00b601c80e1005a12540de8ba2805b0cd4250861106de3ea437686f50daa1ac4187802d076632ec6e5842d14862dec5878f551745068624a8c10833306f46188b86831f0dbc094849b031e10d403f80650c2239641d983c3079a06640cfcb87037e2eb20ccc373066a00e4453830f0ab21b5c6e286ef1a7604441c78247157d065e6188aa68253185c5ad402d8c3a38e4094802d08cd063e1b7861d025222ba08cc0f9015a046465340038006063a0cacb450dd61a1c6d081351752186c5d1419383862c3a0c7c18f03230744009418f831e004a099c1331af6303a0c7c1bd174d062624b8c3b1ac226a46bb83d8830f027455e417b813a2ada0bcc3b307b102ae07680aa81ef01041b483431a160c5c51883b31fb235ec07b416d8dd61a1c6c68a5082c70ecc199816282bb0e340a1817881ef29e40aa8a3881570ecc47f405b8156095407b8e0e80070dcc032805b02ba13f4009816d14e6297c1b480410686342c18b8a310766000c51480511fb213cc51c812114f1000e4cc804106860c5c1b48c95098234446858a31006a0ecc24b83730722000c4738a5114f228e403e816902f614620b6ca1902d906165e88ae3154e15fc58c416d80760dc403f801306e601940c2834319f2342c1d98187013a06241b9818d09e605b20c6c1cd177506262be8155135626e42bf89be830f00ec03f8a1d177202742be8ab7180e1254024418586e213f45e88bad092e0bbc2b1809d154e01245ea81550b0a2c640ed808e82f70bec6c280a30d4e1a8c191867482f30e346c18c350221058e2f68c8c82bb016c1b9806502ba29fc539899914be271c2af849700820d0c5148e7d062e1bb41d98cb907b2343c51c8a79071e239a0aec01302ba004c0b189c7037a05d604e8a9a82c7004c0afc1bd1751038604e8abe80b70cd40af852f09fa004c01c816314e625646ff86ed19721b54188830f09660384514856300b629e47758ece80b732e45188a73092e2664032805b093e266c31985851472079c21885cf1f9a11420b1c013007213f419a83710ac6058c6ff86ed0daa30f41884163866a027455b805101af2d3406b8c0682bf057c01c801282bf004c0af83351bfe1bb436a8311061e058c0ba8177837a29420bac17512b206f456b41758aaa03740b7c09d02db0734550416394fe256457c855501c202740b140e19bfe1bac36e8687066a01445a6853b185e385c0708e4282c70734551415f802605760de8b9c80f701ec6d7412b8c3214aa001c003025503a600180e882b7000c0cf4157800630da0aac0031a91053600185828297000c6af414780063c7a0a2c0031a6d050e00185de8283000c6e741338006355a090c0030dfd04560018d3e8227000c0c2411180060d92015c0030055043e1a18d20803b093c00e8e6c821334243768d9d0ab23e9a073c55f01cd041e2348d2881bb0de406e41019e4223e43008c6f08c103ce6c68dc11d99039e0f18dd281c3395c0f087030e61037e34b80bc81af13f42b180d681bb2f8c6e0824681b70ebc73540d98e56103472740d58c66234a067c43513b60e3465640c9886a3722062c42b012610a2061c18d031605bc2d78586818316bc1368230817333ec64a40b78106111466840938b56339a045ce69068a142203bcdc1198d00a624a8e04804f32cc04f40218006069c0d5802a80330cfc7244003803200a4180834d06b60d740018021011616ec03b8589012600bc03984190ca6191c65f85eb0826117c05c8487004e0622049c0770b12000c18080930a0e1ec40608949127202dc43c887f087e21da05bc0c1000624e4049830117ba157405b40c180ee1624010808b0126141c3d8864b0c7e01a405cc077017221f42cc8858817301dc2ca859310a102de03b808b00421664209885481270d741a680930a52030a049c30100061c7c04585bb0ad62f6a03bc08b00060c0403b80930c7e195c32988391066252449c843f1061024e03b808b00060d741a683010172022c010800306b60d34180835508321984323882d106e104c203845f10522554241844b179d01de03b825f04c2022c01080d9083e1daa03bc07705d6024c04586530b760d741a68307060a149c05b86030126008401480190516022c001811306023a341008bac816f000c1808019140e3c7406240938116167c08985bb0f6217fc049821d040101de04585bb0042000c1ae835b069a0c0405b82110b4632fc06084190c8e17ac209845f004f009c1588076804f0d6c0458021080e104c20f835d042216ec2d18cbf0bd6006401381cb019e0d6c1aa848300060c040a283b7177606fc5c240c1816e084404585bb0b4632fc2e882eb0042000c1ad834d060e0c04182830308261064203845f0cda037c0838c4b09ce03042dc8bc314022f745e88bd507c20f8c249886d1036137c26e819281830d6c1a6845f00060c04433884d18a6217205cc529115a05da05bc0210116000c180835d069a01cc77d84870a5603145ed408b8042000c1ae834d060602e406480b70182022c2df80d50836037429186691ce610043168cbf125a10342c48909112e036c0708781101e15b442b40e1811616fc1a6835d017202dc06e8523019219a418180211ce618b449680d50836) (ReplayFast.packedGroup 6 0x11402a8e7f02363ecc2168a43146a291c7b08a4e80ab01541b9833500920db403280030c22128409481491c460ecc7864149800628c2094c6111f3e3bfc28084ff1b720ecc0a48c6e80ab00b40018054808b022402240c9800601240328a29093610d40408f29071e0db40948cad022234ec1e18e588113012400180890612008a044c003063e0224064800302d201445a68a788193000c18f808902d203240244169800628a47948049005a000c02a803482c7000c52f403586da158c01a41499c46262a09dc491089903760018a2901ba297a010c021095d04ce0de8a4e81931b3c064813507be1a146d0411994ee30c453140a5814a0e8a083c119160503ce2b18e5a8197125c7024045800629fa01bce6915a100b60168011839e004a001c0cb000602140168037066a3a140cf40038196004400180451e79031e0e880c681ab10bc2488cdf1ccd02f622a82ab0179033e16b8bba806f30c406540118196000c7428011019e00dc0e18b06819f032c00883730ac20e643758687000626a401b8e850a0e070c067403783aa00460658c3100222ccc04e8a8b019600dc59a80dd163100de03f814d15162dac5974011819630c404e801101aa000c55e8aa701963a141b98037153603cc6ce8df50dda0ecc3508d851cb203de0df8bba81e7157c4ce8abe81ab004406a809d15090046065807f010a0dcc0468051135204dc344868b0d0e1a8436f86eb1c860f7c07980a31b0a340c016842d1d0a039c1cb848f01ee01444d486890d42039c6c280a3037e00445de8baf029a2eea07bc107171203dc6838ba4820f01fc5d1814d175103ce4d486870dd6014406580d500fe02140168e85020e06fc0794107977a3b240738bbb029a2b8207bcbab00222b02079c0d515ad036665c8d1507b1035e0288106802300dc06e805100f20bec68b86890d161b5400886df1c4a0c440b4816b0776385a06acdc70195000e042800281970214024c31f009101361c680d4809300b402680490196035c0c1837301b228a402880f71e4d03661b984970686308c69083b314fa1394218842f1472266c53c40d7819600b4026804914be37fc375868701ae28a468b8a5081af3ca452880551bfe1bb465c89591462125c07c81bf14b2089c7998cf502f228e2065c02d009a29cc024c0cb0092035c0e1805119aa125c29783730ac2064c0ca8c6081af01240e18174819f3ca454840cb913a01261b98065019e014406b804906d6062406c8a231666032c199872b1caa13341d983c50265032e1b980d91b761bac3438d17174d012606780d7092e02340248bdb066a25640658c2b18762bdc09a8dc31665012606780d7092e02341b9837101e60cd409d818502aa26b45ea8049175904ee6a38555022e2eb45c38b1905de0d8a079cd4706e201441b98dbb18762d34375868701e6055408b8af512b22f52079cd17161d035e60580d7021e2f4206bc051066a035a067c37302f602740678abd01b313f42658d211a3a058c48040cf813a05ec55e8aa71a8e25640bb404d805a013406c80cf145229cc53f849702da397a067c0f306d6033c028889d092e335409d855b1cbe1bb43758cb90e4e1a1c6c68b0f135a006c5bd413b86d62cd44d681d5177d033e1b5837305f62afc55b855b11f6125c73e8a8b0dda26b465c87271542006e067801b1f8d03ce384805101e633544e3849700a22f740a48b35066a25646158b4d15f204d46588c1081e72f44606833501e62e7206cc04d005a0dcc06c813b14fa29cc53f8a291a420ccc0b68dba827700b402680d914e629fc52f8a2902da37fa06cc0650276061c0cc849706e6132c6908d1d06660ecc28c8c8d193e36ec2f686910dd6240477f8ef70dba066c0d180510a763634721813517460f7c06c8c98834726ac689419b98222afc06c851a830f04ec0878c0a827704ec0c381999826271c55e41879a8e05240c389c7154d061e4ac89c71a8e05de0d181bf153505265ee8abf066a256461d8af9022e2cd209dcab7181a03745e8404d8186125c026809d14fe29e421789af0dda290c528404d813a3d1402640c3813a29ca026c02d013a0e3c040837305f60194539813b009a29f44cc8a7f0996348468e833314a236ec2af807d09f2077c37686f300f60d2438b8a39085a14fc0a48d330c4201cc280848d074a030a09dc09d14be0274539837305f625646ff86ed14fe28c452884f9037e01ec52c8da91471033e2f98347046d026e129824d029e32ba016c00302ee004a011cc3114bd000e0018023005900d627e8d2480470644032813b1b8e008c4ce8af7002630c401a8bd7092a3e6c34486a11b0a2ccc21d809b00922ef201aca09006a0dbc03f81410936140c2828b8918de05a46e58d011635008e028852f06de01fc0328335169a26740cc8023091e061c2ac8c0f06de01fc067419980a20cd45a68b6d086a0e3424d851b0dd636742ac80ce827704ec009416f9e522af209dc03b1c7205ba016c191000604ec0168013186206f45c4402d805a0374609409b86de026a0c3c33506e6229c6ce81a7138a1baa09dc003005a004c0cc80dd0026008c247833500a22d3401c836f1ec62ea457c8c1102d2184468088af023e2cd2011c33500a22d3401c8c2b1f52008c09d86ed0dd61b5434386dd061e0c446178e43096a066c397870309c1)))) (q (q (ReplayFast.packedGroup 6 0x29613681b68123020c03e80390046005c02981cf16be2b340e38df306661a0c6138c3907e23cc45b04083804629ba03ec0390046005c040807d010602940b08b5f15fa2d44218809116e635645b083b316c62b32052c1cf00f9020e01c8023002e13f41c88083179101f600b80391e32008c0298391010213f44c68a5b06d235cc76c833f1a6600641ff89a1078a0fe46be80610c1e050c2f381b704e619aa01cc08917c2008e0098017013a073c01c8d930046005c01c8f1900fa01940298081014a29e451c8a7306ea125409c8fdd08720d0434f8c2700c231bc1ef8f370d4e1c6451886b11dba33340db812714b102960298081092e29e451c83750272382451883410d3e00f4613806107be3cdc38986a102e23574050802a804700e46c9803900fa005c052802314e2297451b8375092a0cfc00c83df1ab61a9c51740a5892e297c53c8a39067e00641ba83df1ab61a9c51840918082066203ec0171336024400b80d7007201f40e78a7280fb073c06b80530a5e29e41a0869f184e01841ef842f06ea265c4c9849705f229440b8807d030a28c408483b902821c1c38584b9096a1b9c339806308f213ec09f86270eb602943884091802e0e4427e80390106226a01cc08902ed005e0488017013e00ec71c8129176d005e0488bf9002e00e401d80ff0612024402c8ab302ae0dc41c4817502aa2edc5fe813d0926042a095cd9316c100e60488bf901fe024400b838900262acc5378039010e19f40bd8fa281ff024400b809f1fc604ac5e440ab826e0e0c24981831ea9020e041805906d23f040ca8d328123005c04f807f007602ac07f80911c7205345458aa11572069454d40ff815603fc1848017013e00ec02c8ab7032e055e6c98156832f13f41b8807f19ee00ec032838900b205d455083410d3e39d461389ab088611142c3837102aa2ae4009807f0c16386c04985ad1ae233940158a850142037a055c99d0155060e35586a90d421a1c3a440ab81fe027c00b80ab1b260c2401d805902af0dc403f8156821733341a08d750d5102ae00b84fd013e0dc403f8cf7085a01640aa80ab180e04f424a810b1c820ccc61383df03361c643488e2703ba2e72085c09f06e2055400b80ab180e13f403f8cf7085a016437586e7034502ae00b809f09fa0dc403f8cf7085a03fc0ba815506f200ec1c48059092e060c5dd82ef06821a7c73a8c2702161bb437a8cb90d623db476d816701562bd2085c37102aa28840328443088a161c009807f09fa39f42ac860b0a46024c2d68ce51ae22bd4015821b0772042c46a4183892e005c04f80ff02ea0e2402c813d032e363c1998e751aea1aa43838ccd1e62060c56f4197832e1baa0d1c19b07be067e1a08c26832f005c1c4817b868235d207fc017013e03fc0cb806502562a9a07fc017013e01fc01d80ff012238e40a68c3116322eb45ea8c57092a05a63a886a9199903fe1bc809f00ca005c0958bd1092e03fc58c8137143227a45d640ff892e28141b88065071213f407f817502aa05ec5d6813d199a1aa43568d750de20ccc6c7415789fa33dc1c481690a56050c0ab41658dea1ac4375813d092a1d440b282ef1625066e1bc813d092a11ea095c4fd06e201fc67b803b07120654095819987120cfc194857c825713f41b8807f19ee00ec1c48059067e309c0308fe707ea04aa0caced9067e0ca46bf418987be309a0c3c4a111f9061601e8162830700f40c1417b97aa05ec59741839ae2058a0bdc369025e3b6206fc03904363cc41dc80de802f02245f08089002e004c0e78a1914c9005e0448aad011213f45d98b8f03ba027c03f837102422f9c0a68bed034a2c8c21d801682430bbc24b808f164604845f6813d199a3554713417983ba38a43754177839e06f4524417580760b5a0b6c15d02d72d240df8b3a82bb07340de8b7682af05ac22383ab1bdd0506642870d1ed904265398f6d14610416248842f19c2399a058c057016200aa06bc36d0876055a044c15d01ae05b404440d782da035c21d836d0212005e08f801681af0db40b6800309fa035c0a0807f14dd035e0b6800301ae29b401d8e39176e06fc5cb40d782da035c4fb810881af000c0b68bb714de04f4387812500062cac6d086890d4210cc06b810501460a0456b416d810a027c0ae81cf0026051c1b68157087200d42b184c309921aba0aec00302ba05b4084415d82ea000c0ae8bf9002605dc0e68bb682ef000c028837f0076155416b8aef1fb22caa0aec37100fe05d402884fd0006158c2938dd10992130c2f68bf9142a05745fe8d791d9d05d6044800302db07045cc41699de605a20b5c44709620ebc01541698b02111c2ba84d482c7020c056802a82931ba42a8412f810635fc088412b896200ac1d780b4825306fc0e68b3c8213000c53740dd8492314463540c986e213f46a385631c6617fc50c8d830a4e39ac221812e8113000c55980031e4900b614485ea8007000c0eb802c808b07646438e64805b01140168f6f000500b6087802c80ab34741ed83cb1a760da4265812a808b015402280031ede0cd40018611021101563038002809307045d440458006181c0018c6503822e72001c00318620122001c0450006023406e4003809230c40018a2902c6032479480890006015408dc55f14fd0156024802d0006367437686f50d62) (q (ReplayFast.packedGroup 6 0x36644598f83014201ac217813b07be0fe41fe897900de17bc23c82fd130a083470585b51ebd028e24a837518c21bac343836b038635cc1d985611b32028c0ea810516f1028e1b58d7307663b6404e833f00b201fc4d6805f020a309c54c8cc71741025e0e18b8e802f019c0eb80170123000c5324017802e075c03380690122027c020836706ea125463086f30e2e0cfc31e84db00ca1584184805702323cb45264091813e10bc248833f0ac2006431e83df09b6399c3758091038629540328056812739247b88c1a805701641d483a509b200aa044c33f0c7a0164624805707aa3074611406780ce300a02acf19042a0152038c60311f901561c5805d1c9218f44d083f907fe12a402a80c480cf01c403480891592285c6188cf900ce02741d9809280cf0dac6b983c5067e3f9c76c8fe3008e01fc34f806701710226038836b012e35cc1e2833f1fce3b642d58059008e01fc2458089168603d41ff84d91f06309c01584a91a3202d405c811d11b50226038836b012e3b6419f80591a9e01c41b580971db20cfc7f38e931ae630c418f830900d20fe41fe8bf90926022204bc06900e233e41d98c31013a024e5f08bf907922aca048c3810dce1bdc23d8c97137502264c2897d12f20cdc2a48e0a80e707544fb8bb680e3075c0e18a4a80df165c2c5897a80d738bc060807480d33ddc6074067898a01642d58c27016e017e02c83ff01ca044c5a140358682185401a82f305e201c202bc0590686309c1fa83ed07120ca402b83d307fe333c5a180911ead015e1a18389065201846b98c2306a201cc048805e80ab050c1fc86670bca038c088404d96ba073c5344043810a027a017ca49037a28f2016c1ef1199009e21880aa804b019c02a40218b82024a00ec0790cf5005e283810c802b005c2b184fd011200b400e80150c2600840644017802e0274044802d003a00542b186110c2613f402685210bda2f845f68aad17ce2ecc06a81fb0241005e27e802d0ac60134044801d002a005c26586110bda2f845f68bc314ca2f9c217803300d500861b88526803b01945064015805a13f400a838d003a158c31986d911a603cc068849f0085007600a85631fad00562b1802d002e022427e899d0a4a38cc2758f1b1dce12cc1a9837100de360c06e862d1cd602c400e802505ea08f41358c51002a00842a888a1012e028c0988224804b007400b85630a4a38cc1a984fd1dce360c01680dd00de18b473580b106e212cc78d84eb133a02240138069004a19c42008d2f0145009605880af080e00541d840219cda036a00ec0170ac61494719835309fa3b9c6c1802d01ba01bc3168e6b016200fc1b880b30c961944179801d013e0084012802f07521092010cd8301ba00fc02b814b004239b42a88255012e0fbc075401d803a35b2058c03f036a05fc0588f568167005c2b184fd1dce360c292802d1c6601bc3168e6b01ba0dc478d899d004e01a40598401080e19c2059cd2f076202cc0968fc4804f005c01f856309fa3b9c6c18525005a38cc037862d1cd603741b88f1b013e014c03a80e90ce2104420280fd004d03a604f80171cd609ec20b840b004f0ec407a80b303ce054c01340af839609c40578057029503260648a5703822dda06dcc5101b5038e2de85e70b0e0eac1d3842681b713f41a5851f029103260df81d3149100be1d6802e814729945f38bc318fa2b9a037c4fd0696147c469402f81d20fda016c02f188a00b201ac341030d00b627e8017071200b41b6805901ae33dc21c84371cd600d2016c06f01e600b44e1806e8107020c5528137162d020e09e8139150d00b600b806f010600fc02c8ca50a420d3c1c480d709fa0d04030805f184e0fb4735863b0059020e00b8073847608f401f8059194a0d4c1c480d70682020a038c38900c20ca402fc05f1b3e0952037c06f002e3f8c1b8807f1a860e2406480171fc60dc403f80db1c660e2402c80d71a86050c0518e6b030201cc1d58071184d036e1b884fd0ac6149a051c38900b2035c01f8ced0056036c6a1406f8ac60e2402c80d7002e01bc27e809f0102051c048834100c2020e6b6838900b2035c01f8075184e05fc0748f5680e700fc0414015802a3d32037c0730146005c27e85630212038c3058d6500de062a071c38909fa158c6c180170a460d4c01f805919da01c40308c2701c6101407d4109997a1cdc04f40fb8cda19c431a8cd680e7158c07d809f00b201cc61383891cea005c0da84fd028e024471040ff81ca00aa07dc017007e016407d4091871202447a440fb868201d206bc5c11e21028e2b1805909fa0e2406b80910145035e00b838909fa360c02c8edd036606d40398c2707ea00bc12a40d1835207ac2a940a383d2027a048c2e905ca154a041c0af078e034a03ec3b909e5010e27e85630e6e1d0201cc043022e3b1a011c3790d0e1b9c27a8e26802f005c04e8023002e0e4404080391e3201f406b814d01060344019810b02c22bf45b08c830146024456640d180fa30c40118bc881233f7421b83410d3e3b7407c8061028a06dc13680fb08ae034203ec039004601f404181090122042c5af8afd1be619f43418c2d1872364c07f8b608217073c04140ff81fe02846ae4109810601f401c8023012202b40e78b5f1be61a0c61c812b01ff00f468783b306823b7407c80d300c2) (ReplayFast.packedGroup 6 0x15602d801b02e60274017401b80b6028c00d805c809b01a4068804c804b043c51e401b8036016c0128055000601be54f81bf15290156012800300aa021406440558006157c146802500aa01dc0378081037e2b54399803915f502065a4873315b901be001806f14ad01de001815c80ab0ddc001855f1cfa1bac34386ed0d2632e40128497013e01540878b49186633e40008007076602f202ac00302ba009624b837700aa000c4d3855f00ee073c7878a8d004a2a0a03bca27135e05d437680d9151101561bb855f1cfa1bac34380550122032c0008c3280ab157c0ba8003051a2c8a027cad51676277c012401b80b6000c00d8bf703862e4a00dc003092e016c1bb801b155e157c4d7807303c626c437686f30dd62fbc592867f0d261aec34386e3186604d40278001000e021c5338dc315d20d0c67c83b3017603b40ac860f035e082a00dc00300b60154556855b092e397c37687271972006c1b58377000626c404082a1135a01da040c4971cbe0ddc4d88003091605b408e807783862c2202ac05b00a9017603b805b80820194040805d00b630346c9805b180e01cc55b408181fa016e032804101fe01745b983b31b260404040805b010613cc60841018abe125c5b983b31b26016c1cd86ed19720f64020809f1a46041408382d70201041e57f81bd161904065dd81cd037e2d0207fcd9301b503f66058d930a0e036a07dcbd31cce2f62058c0b103c607745d440c594fa303c57b83751cd102060828c1080bb0cf472483ed1ab20da402e838b0102031418c40f59d0a047c5d781a5163903966e38f3d01c903ce2af837701ce00046fa40eb9dde3cb2069c0d317d503a62aa8af881c7038c27b83490a7e14f42ec84a50dc9038e2da85b70a81037600a8c1081b7159400840d7802a29fa06acb9f002a2e82069c003048a2baa062c0c500d9026e04d811f087627ec1b7838707e2126c4f78df1195a36243e6409b86de01fc1c383f1086a026c39680d5022232241748331029e093c256404b80960f546a980ad01ae0c6c06985ad09a1035e1ea8f8c81ab126c72840178b82005a068c3b31a3903362ac8010818b0ca406240c198f20302062c369098e0312063cb411a422e92062cd3b025d02fe00180be81830dd42488ee0817f00545f940b5956200545574005892604f40028cc6816704cc520406f837e01ba02dc37500b502c654d81df157d02be0e98b7c815700545fa40a5812a07740f18a548147000c5f3408b831e004a034c00314d22fac034808b15d502860f181dd172502660018a3c812f07740f18ba08107157c55f407780062fd2038c55f17e901b6195801f01fd01a60018a13009a074c0128bb480b70de47d240378abe2f7201ac0031785008e02c803b00fe3b7407c8117015a056c06681150149007602c819e802f16fc1974011802200d45ed8017013a01b400e80171d0a016c2b08069006a00440118083191e1bd4358849502ca333454e402380b6000c00e801700ca0dbc2b08069006a004408f84950046128401b81ef087a25a2036c06d013a005e01a801680db027c00e89f7006a0044063403580e205bc034801d00b601c44f28f29017e006401a84a100320dbc036803700ed01b608f813d02a212544954035951e125409e8a23006a1a7c5de806d02d22cca03bcc1300e7125403b407180e202fc00e8f2900e6022674281d5154101ce02d801d00d2004424a856109a62c04250898280e301a400e8f2900b602fc250803b0ac2125409e892b1e7a0542037c0031491016e601801d00e602fa01bc05909421a7c1c480d702010076008801d17b60074605801d02de016c0348037003a00641a0805900e232e405f806f06820164248842f027a02244d78c13184e2e9c1ef81dd03363a1c7134089827a1bac37a8d750d620d2c666857b1779016e00e805b02dd01de03b89ae80b701a400e89e5006e02fc00c834100b201c465c805b00df3cc457b405b89220dd4511805b151e304c03b839a80b704f476e834100b20e240308c271aea06dc354823b04e633345de812300de0fe402d4071885e1bb43898e67151e06240cd4037980600760088071003a2f42011c1c3170100760348f7d00e2004401b801d013a022200ec5611cce1bac001842f09220dd40e1801d17022e2c09e89bd071213bc011408983862a4a038c89d1efa01a401b81911e52019c21782f906ea158473386ed1b361a8465c86eb068201c47988a9b0d0e10bc00e8d750e9e0d2c1c489ad0af62b12038c34106ea158473386ed03aa10bc17c8d9b1522158473386eb085e0dd400e8d7507122efa033c003012d015e344809480ab075c00180478386292201bc1d71e89005e04c80118022005c033801980062fca008c011008e0d9c008804706d601fc00b806900ce0dd419e872b1caa16ac1d98c0b00aa13cc55e40119862005c53e80171816019c19f8059002e27940348019151e0e2461383df13a62af402b80108033279404f8e6703a62ef437586e709220dd40e7801907be01c401b8f37020d01c6044806a80df0164613869f07da01c2035c1c114a639a456c4017986201ac00b806700d2158467c83b30386000c0828b8c80d7005c0238367002e019c0348375092a318437586e70dda32e41b58ed91ae616ac1d9833f00b2011c03f85610146134425184a9118e))) (q (q (ReplayFast.packedGroup 6 0x28c479b803d02c628e200dc01b013a157c00d8377000629445328d93068229e431e8c8f09b603aa00dc0010032005c01d8e390006006c6a38125004601ba00dc0010115005e0008a288013002404e802a801300c4000c0250006000400c8015003a00246e385550072008400b8d93182230345df80271669005e0008019002a3ef400b4009803a000400d8019002a00840048d9300462be4608804f1819008e02c8341003201fc01f801513ee3cf4036835706b234c426484c311b613a47c180e5022601d41ff8db8801300640018001002a3ef400489f7176a06fc5c940218032006c00e8d470006000400a8011178a00dc6c98bd9009a03d45c5401d8002007200bcbeb18762c9a004c003003200540694001811a010c001801b007e006402080090abe01cc7ca80011b26301c14681bf019e2cba000c0170006002400c801b008201cc7ca80010abe00fc78a828d037e2c8c16b8bb28013010400b8003011a27dc0398009000200846c980f6804306fc22c40098032019400a8b8f01362e8a000c4f90abe078c17c801b02e60de403c80190a0e391c07980e70dda1bcc00480010d6e0d2438b81bb1dca0e84107859901c5005e00880171b2601cc5ea401b811a010c022801b006a013c00c82c3005e0054074802f00ba006400a802f003600d401082c3008e008c0e68b4f004e2c12023c045003600d4027802f00320054025804715c1013e1bc807c808f00d409e801b092e01140178019002a011c66686a90d0e2b6c0ee8e26809700d400d8045005e0de400c801500fa2b4a01ac019002a00bc01a815f16dd011e1dc80df000e35ea010c2c30036125c01a8045005e000c1bc8019002a2fc409e80a1012a1a243468cb90d5a3cc46668aeb0aaa2ed200dc019002a00bc283801b16d206f406a401b811a008401780350032005408d8c1100961844250813d03de02c400d8151124100d60178034808b00bc00c801500222f72017c55f004300940178021008a013c1bc8019002a0134023839b0dda1bac37a8cb90d620154146805b027a3cc4666805d0aaa05d4562405d803200545df405b81ba006202ac68706f2006400a8c09027a025c04a404f8032005424b84951811013600c801500222f4c24b8019002a00445e98a6317b203ec146803b027a1bd458e86b105ae33345d74021811a010c022802f06f2006400a8021008e00ec71c804b07361bac37a86870d62013409e809503ba33345bf404d807638e40c6404b803200540d04047805e0de400c801514f604f464786eb0d0e0292010c045005e006400a8a4516de00ec71c8495027a323c6698020808b00bc01acd93006900be0468043008e0de400c804500e600bc025804d02ea03c41cd86eb0d0e06f4371813716190136039818c809701cc059802f808a000c1bc80191b2600bc0258175009a0e6c3758687037a1b8c09b8b08809b364c02384970145012e6c98077008900be001802e808b011c1bc8019008a00ec0f18073009601646c9834116ca125c1468e7d15fe1bcc37a82d70d761ac45dd82ef04161c940b3404b8076011c001801916b20a3457d82d702d5011e046804300e6004c020803b1c720634020803b1c72004c0018d9302b901060398040808b02646c98073148101060488d9314f100d600180ab0031007606b8019806a00646c980cd003a303c5d38c8f027a05e200cc01d003100d67948abd003b075c00e403180222a9a012c08d0085006e1b7801a804333345a7401b8876006a00ec021004a0be47948f45019a06447bb8375191e1bb400e8089156e10bc6cd8a9a803b00847a280cd1eee000c09e803100e6070c5c78b9d00820f7c00e8ba8806303347bb8c8f0dea1ac424a81911d0a070c5bd813d199900ae0088a5e804b00440be40219b26019a00dc11f08c9005e01a80118096013c00d8015004a011c010801100a600ac19f8c2707be398400b804d019a00c40328041027202bc0e080451621013e00d8015008e0084042804d092e0334018804b06ea01aa025c047004200440b9802b067e00c40e080c68023013424b801b002a011c0668021010a00c4062802500a600ac19f801b184e005402383f51cc20e44654801700c2019476e81b70476012c0a98c1b0a8a0042026c01b004200c42978c3103820352012c043004300c400d80150042027453e40218006008401240479b2600ae00d8015000600c45f94021806200ac032801b002a14bc515802101690096018802b003614bc01280b48063075c01840418182399a018c561008200c404e801b071232a4271833f002a0134027849714f20dd464786eb0dce011c008404f9b260102026c0311862030a023cde5012500c6018804183ae024404e8003155a00ae046802b0063009400d8065013e00861c48ca909c6016419f8017184e0104010402b805602fc00d402b8036019c1c48ca909c602340128059067e005c613806500820b0c010c07f06d61cac72a84cd0056008405b8fe700bd009600d83891952138c19f8015008202e41b5809e803730c4001805b17ce000c00d809d0062016c0128071092e0132018c003004a016c00d8bf703ae027453440258006009402d80c9013a006a012c00300b600942af804706ee125c06580311cd20704027404783ae2e42012c01b00b60154023809d0049011e04e804714cd) (ReplayFast.packedGroup 4 0xa400d8c570002340c010801d1e62009c087801f037a008a014c0430aba13c428381e3070a002c0148015011a00b201dc507002a036a016c11d0aca00b2007c5651199002e027800b001e3412019c0170386006e01f8017008a0b0c0218d9309f207941c2803b00660be4027801b02ea014a01dc05105f600ec27c838500a60b5c0234053837e0102027c13700f6015a023c047005101160878044809b079427c868f1b19012e6d68c2f1f5600e2021c0150085012617c8cb4802b005401f81c3002d011e03d86891b79011600981bd002d00060008f0a80870004602404180022eda01fc001180500f60008b9a807300045ff403780022fe201ac001179500ce0008bc0806300044da402f80022bb2015c001136500a60008b2a804f000458a402580022b0a011c001161500860008b2c803f000457e401d80022ca200dc001163d00660008b96802f00045cc401180022d82004c00114dd000e55980018006006400a8001009229fa000c0030032005400080e08007002400880330006157c1bb81c100523e52008c0090022181a004c017013a157c00d800906ee000455b8e7d00061bac5568d931572328c54d40178abe006c00483770032005400b805314e6125c0018e7d14ca1bb43758d9306820e2c65c86e714f2392400f8f3107be)) (q (ReplayFast.packedGroup 3 0x351c020800f0016001400c400b838a0102003c00b0036001c0058001007200642aa80528017010c27881e3070a002c0c94007802a001c23580da800f010c0008555000a0102000c0070a0e010c0008041000a006c0df8018801f010c002801b002100360e68040800f0004020804303aa001400d8038800300a402181e3002a023400d8001023a07bc0ba80cd001d0006014801b0086078c14b83850002315c37186890d1a32e43508715003a00ac0188025005e1cd4081849300c6003400380a9014e34d4047847d04c20bb4311801f0d3203ba00fc6e30d16078c1c286cd03e21b1c14183e709be0134102819c803b) (ReplayFast.packedGroup 2 0x17000207040044001813a000c1618005000200dc4fb800c800b004c1618005000200da002ce85008206fc00b4001858600cc01d80070002006c08b80ad0086078c1c28079000a00e401e804b01f213e43488ca7009200d2002c0070002006c08b80430aaa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24502 : (runProg 6 (evenMask 217) (s24502,get4 s24502 0) p24502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h22 h24 h38 h52 h68 h72 h80 h85 h88 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s24502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1210 24),(R (R Z6553 u52 52) u116 116),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u108 Z2254 108),(R Z7810 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4696,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1455,Z7039,Z1455,Z1455⟩,Z2427,Z3375⟩,⟨⟨(R Z639 u14 14),(R Z5175 u14 14),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7316 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u101 Z2734 101),Z3719⟩,⟨⟨Z918,Z5815,Z918,Z918⟩,⟨(R u37 Z1972 37),(R Z7588 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2942 121),Z4112⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1331,(R (R Z6676 u52 52) u116 116),Z1331,Z1331⟩,(R u108 Z2270 108),Z3211⟩,⟨⟨Z406,(R Z5065 u14 14),Z406,Z406⟩,⟨Z1507,(R (R Z7124 u52 52) u116 116),Z1507,Z1507⟩,(R u128 (R u108 Z2473 108) 128),Z3443⟩,⟨⟨Z707,Z5228,Z707,Z707⟩,⟨Z1773,Z7365,Z1773,Z1773⟩,Z2796,Z3780⟩,⟨⟨(R u91 Z967 91),Z6126,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2070 57),(R Z7621 u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2974 121),(R Z4176 u14 14)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4568,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z1382 91),Z6954,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2317 101),(R u128 Z3292 128)⟩,⟨⟨Z488,(R Z5087 u14 14),Z488,Z488⟩,⟨(R Z1550 u86 86),Z7170,(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2573,Z3566⟩,⟨⟨Z737,Z5384,Z737,Z737⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z7496 u85 85),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,Z2831,Z3861⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),(R Z6352 u85 85),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨(R Z2143 u44 44),(R Z7733 u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4240⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1400 27),Z6998,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2377,(R u128 Z3308 128)⟩,⟨⟨(R u91 Z544 91),(R Z5137 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1591 91),Z7246,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2616 u52 52),Z3656⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z5555,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u101 Z1902 101),(R Z7541 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u24 Z2875 24),(R Z3902 u14 14)⟩,⟨⟨(R u24 Z1154 24),(R Z6426 u85 85),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2181,(R (R (R Z7772 u52 52) u104 104) u116 116),Z2181,Z2181⟩,(R u121 Z3137 121),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4448,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1219 24),Z6560,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2258 108),Z7835,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3194⟩,⟨⟨(R u72 Z288 72),Z4712,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1477,Z7059,Z1477,Z1477⟩,Z2432,Z3384⟩,⟨⟨Z647,(R Z5184 u14 14),Z647,Z647⟩,⟨Z1712,(R Z7323 u85 85),Z1712,Z1712⟩,Z2754,Z3743⟩,⟨⟨(R Z930 u86 86),Z5872,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1996 101),(R Z7594 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2946,(R Z4128 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4520,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1351,(R (R Z6897 u52 52) u116 116),Z1351,Z1351⟩,(R u108 Z2274 108),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z424 1),(R Z5071 u14 14),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u22 Z1515 22),Z7135,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u121 Z2516 121),Z3469⟩,⟨⟨Z717,Z5282,Z717,Z717⟩,⟨Z1812,(R Z7372 u104 104),Z1812,Z1812⟩,(R Z2803 u86 86),Z3818⟩,⟨⟨(R u91 Z980 91),Z6146,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2100 121),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2979 121),(R Z4188 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4584,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1387 91),(R Z6962 u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2329,(R u128 Z3296 128)⟩,⟨⟨Z501,(R Z5108 u14 14),Z501,Z501⟩,⟨(R u27 Z1554 27),Z7205,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2585,Z3574⟩,⟨⟨Z765,Z5401,Z765,Z765⟩,⟨(R (R u37 Z1888 37) u38 38),Z7513,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2843,Z3866⟩,⟨⟨(R u22 Z1102 22),(R Z6370 u104 104),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2148,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2148,Z2148⟩,(R (R (R Z3077 u44 44) u52 52) u64 64),Z4260⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4648,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u27 Z1404 27),Z7007,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2381,(R u128 Z3312 128)⟩,⟨⟨(R u91 Z558 91),(R Z5156 u14 14),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1598 91),Z7262,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2642 u116 116),Z3670⟩,⟨⟨(R u1 Z836 1),Z5568,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1937 101),Z7555,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2923 57),Z4056⟩,⟨⟨Z1194,(R Z6442 u85 85),Z1194,Z1194⟩,⟨(R Z2195 u44 44),Z7784,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3144 121),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6588 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2262 108),(R (R Z7844 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z322 u8 8),Z4728,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1495 u85 85),(R Z7096 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2437,Z3390⟩,⟨⟨Z668,(R Z5189 u14 14),Z668,Z668⟩,⟨(R Z1735 u38 38),(R Z7329 u85 85),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u22 Z2766 22),Z3750⟩,⟨⟨(R Z934 u86 86),Z6084,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z2000 101),(R Z7602 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2950 57),(R Z4148 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4536,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1357,(R (R Z6913 u52 52) u116 116),Z1357,Z1357⟩,(R u37 Z2285 37),(R u128 Z3241 128)⟩,⟨⟨(R u65 Z447 65),(R Z5078 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1532,Z7143,Z1532,Z1532⟩,(R u121 Z2532 121),Z3475⟩,⟨⟨(R Z721 u80 80),Z5341,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1817,Z7390,Z1817,Z1817⟩,Z2808,Z3833⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z6194,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z2112,Z7699,Z2112,Z2112⟩,Z2998,Z4208⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4600,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1391 91),(R (R (R Z6967 u52 52) u85 85) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2353 u14 14) u38 38),(R u128 Z3300 128)⟩,⟨⟨Z508,(R Z5113 u14 14),Z508,Z508⟩,⟨(R u27 Z1566 27),Z7212,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2589 u116 116),Z3620⟩,⟨⟨(R Z772 u80 80),Z5522,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 Z1892 101),(R Z7523 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2855,Z3875⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),Z6384,(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u108 Z2156 108),(R (R Z7755 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3105,Z4276⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4664,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u91 Z1424 91),Z7022,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2392,(R u128 Z3316 128)⟩,⟨⟨(R u68 Z593 68),(R Z5162 u14 14),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u128 Z1636 128),(R Z7269 u104 104),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u37 Z2703 37),Z3692⟩,⟨⟨(R Z878 u85 85),Z5575,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1941 101),(R (R Z7561 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2931 121),Z4080⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R (R Z6520 u52 52) u116 116),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2201 108),Z7789,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3168,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4480,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1307,(R Z6618 u104 104),Z1307,Z1307⟩,(R u108 Z2266 108),Z3202⟩,⟨⟨(R u72 Z335 72),(R Z5057 u14 14),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1501,(R Z7101 u85 85),Z1501,Z1501⟩,(R (R Z2456 u44 44) u64 64),Z3432⟩,⟨⟨Z703,Z5196,Z703,Z703⟩,⟨Z1761,(R (R Z7358 u52 52) u116 116),Z1761,Z1761⟩,Z2780,Z3757⟩,⟨⟨(R u27 Z945 27),(R (R Z6088 u52 52) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z2954 57),(R Z4160 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4552,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1378 91),(R (R Z6928 u52 52) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 Z2310 101),Z3251⟩,⟨⟨Z475,(R Z5082 u14 14),Z475,Z475⟩,⟨Z1542,(R (R Z7163 u52 52) u116 116),Z1542,Z1542⟩,Z2561,Z3546⟩,⟨⟨(R u16 Z728 16),Z5357,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z7491 u85 85),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,Z2824,Z3854⟩,⟨⟨(R u22 Z1044 22),(R (R Z6220 u52 52) u116 116),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2135,(R (R Z7719 u52 52) u116 116),Z2135,Z2135⟩,(R u57 (R u27 Z3015 27) 57),Z4224⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4616,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1396 27),(R (R Z6988 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2368,(R u128 Z3304 128)⟩,⟨⟨Z512,(R Z5131 u14 14),Z512,Z512⟩,⟨(R u91 Z1584 91),(R Z7224 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2593 u116 116),Z3637⟩,⟨⟨(R u16 Z783 16),Z5532,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1896 101),Z7533,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2859,Z3881⟩,⟨⟨(R u22 Z1115 22),Z6392,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2160,Z7761,Z2160,Z2160⟩,(R u57 Z3117 57),Z4292⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4680,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1428 91),(R (R Z7027 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2403,Z3339⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R Z5168 u14 14),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7288 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2716 37),Z3701⟩,⟨⟨Z898,Z5634,Z898,Z898⟩,⟨(R u37 Z1962 37),(R Z7582 u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2935 121),Z4096⟩,⟨⟨(R u24 (R u22 Z1203 22) 24),(R Z6540 u104 104),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨(R u108 Z2250 108),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3181 u64 64),Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4436,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (R Z6554 u52 52) u116 116),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨(R u108 Z2255 108),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4700,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1469,Z7044,Z1469,Z1469⟩,Z2429,Z3376⟩,⟨⟨(R Z640 u14 14),(R Z5176 u14 14),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7317,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2738 101),Z3721⟩,⟨⟨Z924,Z5839,Z924,Z924⟩,⟨(R u37 Z1973 37),(R Z7591 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2943 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4504,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1345,(R (R Z6692 u52 52) u116 116),Z1345,Z1345⟩,(R u108 Z2271 108),Z3225⟩,⟨⟨(R u1 Z411 1),(R Z5066 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u22 Z1509 22),Z7126,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2488,Z3445⟩,⟨⟨Z714,Z5229,Z714,Z714⟩,⟨Z1774,(R (R Z7366 u52 52) u116 116),Z1774,Z1774⟩,Z2800,Z3784⟩,⟨⟨(R u91 Z970 91),Z6130,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2086,(R (R (R Z7623 u52 52) u85 85) u116 116),Z2086,Z2086⟩,(R u121 Z2976 121),(R Z4180 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1383 91),(R (R Z6955 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2320 101),(R u128 Z3293 128)⟩,⟨⟨Z497,(R Z5103 u14 14),Z497,Z497⟩,⟨(R Z1551 u86 86),(R Z7180 u104 104),(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2574,Z3568⟩,⟨⟨Z739,Z5388,Z739,Z739⟩,⟨(R u108 (R u68 Z1859 68) 108),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,Z2837,Z3862⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),Z6358,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u108 Z2144 108),(R (R Z7737 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3052,Z4244⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4636,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u27 Z1401 27),Z6999,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2378,(R u128 Z3309 128)⟩,⟨⟨(R u91 Z548 91),(R Z5141 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1592 91),(R (R Z7253 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2632,Z3658⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z5557,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u101 Z1903 101),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u128 Z2887 128),Z3954⟩,⟨⟨(R u24 Z1158 24),(R Z6430 u85 85),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2188,(R Z7774 u104 104),Z2188,Z2188⟩,(R u121 Z3138 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4452,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z6564,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2259 108),(R (R Z7837 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z298 u86 86),Z4716,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1483,(R (R Z7064 u52 52) u116 116),Z1483,Z1483⟩,Z2433,Z3385⟩,⟨⟨Z651,(R Z5185 u14 14),Z651,Z651⟩,⟨Z1726,(R (R Z7324 u85 85) u104 104),Z1726,Z1726⟩,Z2755,Z3745⟩,⟨⟨(R Z931 u86 86),Z6036,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1997 101),(R Z7595 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2947 57),(R Z4136 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1354,Z6898,Z1354,Z1354⟩,(R u108 Z2275 108),(R Z3236 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z5072 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1518 22),Z7140,(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R u121 Z2523 121),Z3470⟩,⟨⟨(R Z718 u80 80),Z5294,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1813,(R (R (R Z7373 u52 52) u104 104) u116 116),Z1813,Z1813⟩,(R Z2804 u86 86),Z3823⟩,⟨⟨(R u91 Z982 91),(R (R Z6156 u52 52) u116 116),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2102 121),(R Z7630 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2980 121),Z4192⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4588,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1388 91),(R (R Z6963 u85 85) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2341,(R u128 Z3297 128)⟩,⟨⟨Z504,(R Z5109 u14 14),Z504,Z504⟩,⟨(R u27 Z1560 27),Z7206,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2586,Z3579⟩,⟨⟨Z768,Z5406,Z768,Z768⟩,⟨(R u101 Z1889 101),Z7516,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2850,Z3868⟩,⟨⟨(R u22 Z1105 22),(R Z6372 u104 104),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2152,(R Z7745 u104 104),Z2152,Z2152⟩,(R u128 (R u108 Z3090 108) 128),Z4264⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4652,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u91 Z1421 91),(R Z7010 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2382,(R u128 Z3313 128)⟩,⟨⟨Z560,(R Z5158 u14 14),Z560,Z560⟩,⟨Z1606,Z7263,Z1606,Z1606⟩,(R Z2644 u116 116),Z3689⟩,⟨⟨(R u1 Z842 1),Z5569,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 Z1938 101),(R (R Z7557 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2924 57),Z4060⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z6494,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2197 108),Z7785,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3155,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4468,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6596,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2263 108),(R (R Z7849 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z323 u8 8),Z4732,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1496,(R Z7097 u85 85),Z1496,Z1496⟩,(R u16 Z2439 16),Z3413⟩,⟨⟨Z669,(R Z5190 u14 14),Z669,Z669⟩,⟨(R Z1737 u38 38),Z7343,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u22 Z2768 22),Z3752⟩,⟨⟨(R Z935 u86 86),(R (R Z6085 u52 52) u116 116),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z2028,(R Z7603 u85 85),Z2028,Z2028⟩,(R u57 Z2951 57),(R Z4150 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4540,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,Z6914,Z1358,Z1358⟩,(R u37 Z2291 37),(R u128 Z3245 128)⟩,⟨⟨(R u65 Z450 65),(R Z5079 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1536,(R (R (R Z7148 u52 52) u104 104) u116 116),Z1536,Z1536⟩,Z2541,Z3501⟩,⟨⟨(R Z723 u80 80),Z5353,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1818,(R (R Z7392 u52 52) u116 116),Z1818,Z1818⟩,Z2811,Z3835⟩,⟨⟨(R u68 Z1018 68),(R Z6201 u104 104),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2117,(R (R Z7701 u52 52) u116 116),Z2117,Z2117⟩,(R u57 (R u27 Z3003 27) 57),Z4212⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4604,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z1392 91),(R Z6968 u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2354 u14 14) u38 38),(R u128 Z3301 128)⟩,⟨⟨Z509,(R Z5114 u14 14),Z509,Z509⟩,⟨(R u27 Z1571 27),Z7213,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2590 u116 116),Z3632⟩,⟨⟨(R Z773 u80 80),Z5525,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1893 101),Z7525,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2856,Z3876⟩,⟨⟨(R u24 (R u22 Z1109 22) 24),(R (R Z6386 u52 52) u116 116),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨(R u108 Z2157 108),Z7757,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3106 57),Z4280⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4668,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u91 Z1425 91),(R (R Z7023 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2394,Z3319⟩,⟨⟨(R u108 Z595 108),(R Z5163 u14 14),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u128 Z1645 128),Z7280,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u37 Z2710 37),Z3694⟩,⟨⟨Z883,Z5576,Z883,Z883⟩,⟨(R u37 Z1959 37),(R (R Z7562 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2932 121),Z4084⟩,⟨⟨(R Z1199 u88 88),Z6534,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2203 108),(R (R Z7791 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3178,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1324,(R (R Z6657 u52 52) u116 116),Z1324,Z1324⟩,(R u108 Z2267 108),Z3203⟩,⟨⟨Z352,(R Z5059 u14 14),Z352,Z352⟩,⟨(R u22 Z1502 22),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u108 Z2462 108),Z3433⟩,⟨⟨Z704,Z5204,Z704,Z704⟩,⟨Z1762,Z7359,Z1762,Z1762⟩,Z2781,Z3762⟩,⟨⟨(R u27 Z954 27),Z6102,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7609 u85 85) u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2955 57),(R Z4162 u14 14)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4556,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z1379 91),(R Z6946 u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2311 101),Z3252⟩,⟨⟨(R Z481 u14 14),(R Z5083 u14 14),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1545,Z7165,Z1545,Z1545⟩,(R Z2562 u52 52),Z3550⟩,⟨⟨(R u16 Z729 16),Z5360,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z7492 u85 85),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,Z2827,Z3858⟩,⟨⟨Z1068,(R Z6242 u85 85),Z1068,Z1068⟩,⟨Z2137,(R (R Z7723 u52 52) u116 116),Z2137,Z2137⟩,(R u121 (R u91 Z3029 91) 121),Z4228⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1397 27),(R Z6993 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2371,(R u128 Z3305 128)⟩,⟨⟨(R u27 Z518 27),(R Z5134 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1585 91),(R Z7225 u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2594,Z3641⟩,⟨⟨(R u16 Z784 16),Z5547,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 Z1898 101),(R (R Z7535 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2862,Z3882⟩,⟨⟨Z1148,(R Z6410 u85 85),Z1148,Z1148⟩,⟨Z2163,(R (R Z7763 u52 52) u116 116),Z2163,Z2163⟩,(R u57 Z3118 57),Z4296⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4684,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1430 91),Z7029,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2404,Z3341⟩,⟨⟨(R u108 Z607 108),(R Z5171 u14 14),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7311,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 Z2720 37),Z3708⟩,⟨⟨(R u22 Z901 22),Z5647,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u37 Z1969 37),(R (R (R Z7584 u52 52) u85 85) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2937 121),Z4100⟩,⟨⟨(R u24 (R u22 Z1205 22) 24),Z6546,(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨(R u108 Z2251 108),(R Z7805 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3182 u64 64),Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4440,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R Z6556 u52 52) u116 116),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨(R u108 Z2256 108),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3192⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨Z1470,(R (R Z7049 u52 52) u116 116),Z1470,Z1470⟩,Z2430,Z3380⟩,⟨⟨(R Z642 u14 14),(R Z5177 u14 14),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7318,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2740 101),Z3722⟩,⟨⟨Z925,Z5847,Z925,Z925⟩,⟨(R u37 Z1974 37),(R Z7592 u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2944 121),Z4120⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1347,(R (R Z6696 u52 52) u116 116),Z1347,Z1347⟩,(R u108 Z2272 108),(R Z3232 u64 64)⟩,⟨⟨(R u1 Z415 1),(R Z5067 u14 14),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u22 Z1511 22),Z7132,(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R u57 Z2490 57),Z3446⟩,⟨⟨Z715,Z5233,Z715,Z715⟩,⟨Z1787,Z7367,Z1787,Z1787⟩,(R Z2801 u86 86),Z3789⟩,⟨⟨(R u91 Z971 91),Z6134,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2093 121),(R Z7624 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2977 121),(R Z4181 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4576,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1384 91),Z6957,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2322 101),(R u128 Z3294 128)⟩,⟨⟨Z498,(R Z5106 u14 14),Z498,Z498⟩,⟨(R Z1552 u86 86),Z7186,(R Z1552 u86 86),(R Z1552 u86 86)⟩,Z2577,Z3570⟩,⟨⟨Z761,Z5397,Z761,Z761⟩,⟨(R u37 Z1879 37),(R Z7498 u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2839,Z3863⟩,⟨⟨(R u22 Z1100 22),Z6362,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u108 Z2145 108),Z7739,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64),Z4248⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z4640,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u27 Z1402 27),(R (R Z7005 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2379,(R u128 Z3310 128)⟩,⟨⟨(R u91 Z554 91),(R Z5150 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1596 91),Z7254,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2639,Z3661⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z5558,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u101 Z1904 101),Z7552,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3966⟩,⟨⟨Z1164,(R (R (R Z6434 u52 52) u85 85) u116 116),Z1164,Z1164⟩,⟨(R Z2193 u44 44),Z7782,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3142 121),Z4372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4456,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6570 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2260 108),(R (R Z7838 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3196 128)⟩,⟨⟨Z300,Z4720,Z300,Z300⟩,⟨Z1489,Z7086,Z1489,Z1489⟩,Z2434,Z3386⟩,⟨⟨Z665,(R Z5187 u14 14),Z665,Z665⟩,⟨(R Z1733 u38 38),(R Z7327 u85 85),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2758,Z3746⟩,⟨⟨(R Z932 u86 86),(R Z6070 u104 104),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1998 101),(R Z7599 u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2948 57),(R Z4140 u14 14)⟩⟩,⟨⟨⟨Z35,Z4528,Z35,Z35⟩,⟨Z1355,Z6906,Z1355,Z1355⟩,Z2276,(R u128 Z3239 128)⟩,⟨⟨(R u65 Z437 65),(R Z5074 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1527,(R (R Z7141 u52 52) u116 116),Z1527,Z1527⟩,(R u121 Z2525 121),Z3472⟩,⟨⟨(R Z719 u80 80),Z5300,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1814,(R Z7374 u104 104),Z1814,Z1814⟩,(R Z2805 u86 86),Z3824⟩,⟨⟨Z985,Z6178,Z985,Z985⟩,⟨(R u121 Z2106 121),(R (R Z7693 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2981 121),Z4200⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4592,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1389 91),(R Z6965 u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2350 u38 38),(R u128 Z3298 128)⟩,⟨⟨Z506,(R Z5111 u14 14),Z506,Z506⟩,⟨(R u27 Z1564 27),(R Z7207 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2587,Z3589⟩,⟨⟨Z770,Z5415,Z770,Z770⟩,⟨(R u101 Z1890 101),(R (R Z7518 u52 52) u116 116),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2853,Z3873⟩,⟨⟨(R u24 (R u22 Z1106 22) 24),Z6378,(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u108 Z2154 108),(R Z7746 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u108 Z3094 108),Z4268⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z4656,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u91 Z1422 91),(R Z7011 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2388,(R u128 Z3314 128)⟩,⟨⟨Z565,(R Z5159 u14 14),Z565,Z565⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z7267 u104 104),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,Z2646,Z3690⟩,⟨⟨(R u65 Z859 65),Z5570,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1939 101),Z7558,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2929 57),Z4072⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z6496,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2198 108),(R (R Z7787 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3158,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2264 108),(R u128 Z3200 128)⟩,⟨⟨(R Z324 u8 8),(R Z4910 u14 14),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1499 u85 85),(R Z7098 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u16 Z2444 16),Z3417⟩,⟨⟨Z670,(R Z5191 u14 14),Z670,Z670⟩,⟨Z1755,(R Z7354 u104 104),Z1755,Z1755⟩,(R u22 Z2771 22),Z3754⟩,⟨⟨Z936,(R (R Z6086 u52 52) u116 116),Z936,Z936⟩,⟨(R Z2032 u38 38),(R (R Z7606 u85 85) u104 104),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z2952 57),(R Z4152 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4544,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z1371 27),(R Z6919 u85 85),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u101 Z2304 101),(R u128 Z3246 128)⟩,⟨⟨Z455,(R Z5080 u14 14),Z455,Z455⟩,⟨Z1538,(R Z7149 u104 104),Z1538,Z1538⟩,Z2551,Z3512⟩,⟨⟨Z724,Z5354,Z724,Z724⟩,⟨Z1819,(R (R Z7393 u52 52) u116 116),Z1819,Z1819⟩,Z2813,Z3839⟩,⟨⟨(R u68 Z1029 68),(R Z6203 u104 104),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2122,Z7703,Z2122,Z2122⟩,(R u57 (R u27 Z3012 27) 57),Z4216⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4608,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1393 91),(R Z6969 u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2355 u14 14) u38 38),(R u128 Z3302 128)⟩,⟨⟨Z510,(R Z5118 u14 14),Z510,Z510⟩,⟨(R u27 Z1572 27),(R Z7218 u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2591 u116 116),Z3633⟩,⟨⟨(R Z774 u80 80),Z5526,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 Z1894 101),(R (R Z7527 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2857,Z3879⟩,⟨⟨(R u24 (R u22 Z1110 22) 24),(R (R Z6388 u52 52) u116 116),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u108 Z2158 108),(R (R Z7759 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3112 57),Z4284⟩⟩,⟨⟨⟨(R u68 Z191 68),Z4672,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u91 Z1426 91),Z7024,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2399,Z3321⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z5164 u14 14),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7283 u52 52) u116 116),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u37 Z2712 37),Z3696⟩,⟨⟨(R u22 Z894 22),Z5584,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u37 Z1960 37),(R Z7578 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2933 121),Z4088⟩,⟨⟨(R Z1200 u85 85),Z6536,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2205 108),(R (R Z7792 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3179 u64 64),Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1329,(R (R Z6660 u52 52) u116 116),Z1329,Z1329⟩,(R u108 Z2268 108),Z3204⟩,⟨⟨(R u72 (R u68 Z380 68) 72),(R Z5063 u14 14),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1504,Z7118,Z1504,Z1504⟩,(R u128 Z2464 128),Z3437⟩,⟨⟨Z705,Z5205,Z705,Z705⟩,⟨Z1763,Z7360,Z1763,Z1763⟩,Z2790,Z3763⟩,⟨⟨Z959,Z6114,Z959,Z959⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R (R Z7619 u52 52) u85 85) u116 116),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z2956 57),(R Z4164 u14 14)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4560,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z1380 91),Z6950,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2313 101),Z3263⟩,⟨⟨(R Z484 u14 14),(R Z5084 u14 14),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1548 u86 86),(R (R Z7167 u52 52) u116 116),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R Z2563 u52 52),Z3563⟩,⟨⟨(R u16 Z733 16),Z5373,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u108 Z1846 108),(R (R Z7493 u85 85) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2829,Z3859⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),Z6254,(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R Z2138 u44 44),(R (R Z7727 u52 52) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4232⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4624,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1398 27),Z6995,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2374,(R u128 Z3306 128)⟩,⟨⟨(R u27 Z522 27),(R Z5135 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1586 91),Z7239,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2606,Z3642⟩,⟨⟨(R u16 Z787 16),Z5549,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1899 101),Z7537,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u24 Z2863 24),Z3883⟩,⟨⟨(R u24 Z1151 24),(R Z6414 u85 85),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2168,(R (R Z7764 u52 52) u116 116),Z2168,Z2168⟩,(R u121 Z3132 121),Z4300⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4688,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1446,(R (R Z7031 u52 52) u116 116),Z1446,Z1446⟩,Z2406,Z3372⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R Z5172 u14 14),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7312 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u101 Z2729 101),Z3716⟩,⟨⟨Z911,Z5770,Z911,Z911⟩,⟨(R u37 Z1970 37),(R Z7585 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2939 121),Z4104⟩,⟨⟨(R u24 Z1206 24),Z6548,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2252 108),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3184 u64 64),Z4424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4444,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 (R u22 Z1216 22) 24),Z6558,(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨(R u108 Z2257 108),(R (R Z7833 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3193⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4708,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1472,Z7058,Z1472,Z1472⟩,Z2431,Z3382⟩,⟨⟨(R Z643 u14 14),(R Z5182 u14 14),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7321 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2753,Z3742⟩,⟨⟨Z929,Z5861,Z929,Z929⟩,⟨(R u101 Z1995 101),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2945 121),(R Z4124 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4516,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1350,Z6892,Z1350,Z1350⟩,(R u108 Z2273 108),(R Z3233 u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z5069 u14 14),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1513,(R (R Z7133 u52 52) u116 116),Z1513,Z1513⟩,(R u57 Z2499 57),Z3449⟩,⟨⟨Z716,Z5274,Z716,Z716⟩,⟨Z1788,Z7368,Z1788,Z1788⟩,(R Z2802 u86 86),Z3811⟩,⟨⟨(R u91 Z977 91),Z6136,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2096 121),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2978 121),(R Z4184 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4580,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1385 91),(R Z6960 u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2325,(R u128 Z3295 128)⟩,⟨⟨Z499,(R Z5107 u14 14),Z499,Z499⟩,⟨Z1553,Z7204,Z1553,Z1553⟩,Z2584,Z3572⟩,⟨⟨Z764,Z5400,Z764,Z764⟩,⟨(R u37 Z1885 37),Z7512,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2841,Z3864⟩,⟨⟨(R u22 Z1101 22),Z6366,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u108 Z2147 108),(R Z7743 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R Z3076 u44 44) u52 52),Z4252⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4644,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u27 Z1403 27),Z7006,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2380,(R u128 Z3311 128)⟩,⟨⟨(R u91 Z557 91),(R Z5151 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1597 91),(R (R Z7261 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2641 u116 116),Z3663⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z5566,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u101 Z1936 101),(R (R Z7553 u52 52) u116 116),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2915 57),(R Z4052 u14 14)⟩,⟨⟨Z1193,(R (R (R Z6436 u52 52) u85 85) u116 116),Z1193,Z1193⟩,⟨(R Z2194 u44 44),(R (R Z7783 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3143 121),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4460,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6586 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2261 108),(R (R Z7843 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z321 u8 8),Z4724,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1494 u85 85),(R (R Z7091 u52 52) u116 116),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2435,Z3388⟩,⟨⟨Z666,(R Z5188 u14 14),Z666,Z666⟩,⟨(R Z1734 u38 38),(R (R (R Z7328 u52 52) u85 85) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2764,Z3749⟩,⟨⟨Z933,Z6080,Z933,Z933⟩,⟨(R u101 Z1999 101),(R (R (R Z7601 u52 52) u85 85) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2949 57),(R Z4144 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4532,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1356,Z6911,Z1356,Z1356⟩,(R u37 Z2278 37),(R u128 Z3240 128)⟩,⟨⟨(R u65 Z441 65),(R Z5076 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1529,Z7142,Z1529,Z1529⟩,(R u121 Z2529 121),Z3473⟩,⟨⟨(R Z720 u80 80),Z5310,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1815,(R (R Z7388 u52 52) u116 116),Z1815,Z1815⟩,Z2806,Z3830⟩,⟨⟨Z989,(R Z6182 u85 85),Z989,Z989⟩,⟨(R u121 Z2109 121),Z7695,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2982 121),Z4204⟩⟩,⟨⟨⟨Z88,Z4596,Z88,Z88⟩,⟨(R u91 Z1390 91),(R Z6966 u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2351 u14 14) u38 38),(R u128 Z3299 128)⟩,⟨⟨Z507,(R Z5112 u14 14),Z507,Z507⟩,⟨(R u27 Z1565 27),(R (R Z7211 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2588 u116 116),Z3613⟩,⟨⟨(R Z771 u80 80),Z5416,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 Z1891 101),Z7520,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2854,Z3874⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),Z6380,(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨(R u108 Z2155 108),Z7754,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 (R u108 Z3097 108) 128),Z4272⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4660,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u91 Z1423 91),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2389,(R u128 Z3315 128)⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z5161 u14 14),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,Z2700,Z3691⟩,⟨⟨(R u65 Z866 65),Z5573,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1940 101),Z7559,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2930 121),Z4076⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R (R Z6518 u52 52) u116 116),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2200 108),Z7788,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3166,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4476,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2265 108),Z3201⟩,⟨⟨(R u72 Z334 72),Z4988,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1500,(R (R Z7099 u85 85) u104 104),Z1500,Z1500⟩,(R u16 Z2450 16),Z3420⟩,⟨⟨Z702,(R Z5192 u14 14),Z702,Z702⟩,⟨Z1760,Z7357,Z1760,Z1760⟩,(R Z2774 u38 38),Z3756⟩,⟨⟨(R u27 Z941 27),(R (R Z6087 u52 52) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7607 u85 85) u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2953 57),(R Z4156 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4548,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1377 27),Z6926,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 Z2307 101),(R u128 Z3247 128)⟩,⟨⟨Z459,(R Z5081 u14 14),Z459,Z459⟩,⟨Z1539,(R (R Z7159 u52 52) u116 116),Z1539,Z1539⟩,Z2560,Z3519⟩,⟨⟨(R u16 Z726 16),Z5356,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1841 u4 4) u52 52),(R Z7490 u85 85),(R (R Z1841 u4 4) u52 52),(R (R Z1841 u4 4) u52 52)⟩,Z2815,Z3840⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z6216,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z2134,(R (R (R Z7708 u52 52) u104 104) u116 116),Z2134,Z2134⟩,(R u57 (R u27 Z3014 27) 57),Z4220⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4612,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1395 27),Z6983,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2359,(R u128 Z3303 128)⟩,⟨⟨Z511,(R Z5129 u14 14),Z511,Z511⟩,⟨(R u91 Z1580 91),(R (R (R Z7223 u52 52) u85 85) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2592,Z3635⟩,⟨⟨(R Z775 u80 80),Z5529,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 Z1895 101),Z7528,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2858,Z3880⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),Z6390,(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨(R u108 Z2159 108),Z7760,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3116 57),Z4288⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4676,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1427 91),Z7025,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2401,Z3337⟩,⟨⟨(R u68 Z605 68),(R Z5165 u14 14),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1659,(R (R Z7287 u52 52) u116 116),Z1659,Z1659⟩,(R u37 Z2714 37),Z3697⟩,⟨⟨(R u22 Z896 22),Z5602,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u37 Z1961 37),(R Z7579 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2934 121),Z4092⟩,⟨⟨(R u24 (R u22 Z1202 22) 24),(R Z6538 u104 104),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2222,Z7794,Z2222,Z2222⟩,(R Z3180 u64 64),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1330,(R (R Z6674 u52 52) u116 116),Z1330,Z1330⟩,(R u108 Z2269 108),Z3209⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z5064 u14 14),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u22 Z1505 22),Z7119,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u128 (R u108 Z2467 108) 128),Z3441⟩,⟨⟨Z706,Z5223,Z706,Z706⟩,⟨Z1765,(R Z7362 u104 104),Z1765,Z1765⟩,Z2791,Z3775⟩,⟨⟨(R u91 Z964 91),(R Z6118 u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u57 Z2067 57),(R Z7620 u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2973 121),(R Z4168 u14 14)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4564,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z1381 91),(R Z6951 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2316 101),(R u128 Z3291 128)⟩,⟨⟨(R Z485 u14 14),(R Z5086 u14 14),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1549,(R (R Z7168 u52 52) u116 116),Z1549,Z1549⟩,(R Z2567 u52 52),Z3564⟩,⟨⟨(R u16 Z734 16),Z5380,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u68 Z1848 68),(R Z7495 u85 85),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2830,Z3860⟩,⟨⟨(R u24 (R u22 Z1097 22) 24),(R (R Z6280 u52 52) u116 116),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R Z2141 u44 44),(R (R Z7728 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4236⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4628,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1399 27),(R (R Z6997 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2376,(R u128 Z3307 128)⟩,⟨⟨(R u27 Z531 27),(R Z5136 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1590 91),(R (R Z7244 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2613,Z3645⟩,⟨⟨(R u16 Z796 16),Z5550,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1901 101),(R Z7540 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u24 Z2869 24),Z3885⟩,⟨⟨(R u24 Z1152 24),(R Z6416 u85 85),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2170,(R Z7771 u104 104),Z2170,Z2170⟩,(R u121 Z3136 121),Z4304⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4692,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1447,(R (R Z7032 u52 52) u116 116),Z1447,Z1447⟩,Z2418,Z3373⟩,⟨⟨Z618,(R Z5174 u14 14),Z618,Z618⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7315,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u101 Z2732 101),Z3718⟩,⟨⟨Z913,Z5787,Z913,Z913⟩,⟨(R u37 Z1971 37),(R Z7586 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2941 121),Z4108⟩,⟨⟨(R u24 Z1208 24),Z6552,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 Z2253 108),(R Z7809 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3186 128),Z4428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24502 ok24502)
