import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s23400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420241643651337650206) (lf 57349) (lf 57349)) (node (lf 16443220149) (lf 999920075568562268) (lf 16443220149) (lf 16443220149)) (node (lf 8657838175) (lf 9445732885811436437596) (lf 8657838175) (lf 8657838175)) (lf 3195139)) (node (node (lf 116560313417880) (lf 9298275998224501112872) (lf 116560313417880) (lf 116560313417880)) (node (lf 139101174472877) (lf 8560289124092278980616) (lf 139101174472877) (lf 139101174472877)) (lf 128108608659657) (lf 3522881)) (node (node (lf 2214846491) (lf 1112497968739041288) (lf 2214846491) (lf 2214846491)) (node (lf 876611) (lf 8707655924293503942688) (lf 876611) (lf 876611)) (lf 141303419347121) (lf 3408255)) (node (node (lf 128104984289417) (lf 96762392371248) (lf 128104984289417) (lf 128104984289417)) (node (lf 6376104027) (lf 9445732861622180626480) (lf 6376104027) (lf 6376104027)) (lf 16846250171) (lf 5829873772398985314328))) (node (node (node (lf 188423) (lf 8264916056523206393896) (lf 188423) (lf 188423)) (node (lf 2023591) (lf 8191047997842755108872) (lf 2023591) (lf 2023591)) (lf 123710025212065) (lf 3293455)) (node (node (lf 10805780631) (lf 7084387489496965791790) (lf 10805780631) (lf 10805780631)) (node (lf 12819325087) (lf 8781370839695903424538) (lf 12819325087) (lf 12819325087)) (lf 876643) (lf 3260753)) (node (node (lf 1318945) (lf 720660610760835098) (lf 1318945) (lf 1318945)) (node (lf 778319) (lf 8781541979780278698016) (lf 778319) (lf 778319)) (lf 9224480056518695862450) (lf 131956428505155)) (node (node (lf 892973) (lf 1071953475719815216) (lf 892973) (lf 892973)) (node (lf 1810525) (lf 1044938474622943292) (lf 1810525) (lf 1810525)) (lf 141304224522429) (lf 9298023787849274884120))) (node (node (node (lf 110512261177481) (lf 1080962877890134056) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622825) (lf 792708306576998408) (lf 16711622825) (lf 16711622825)) (lf 1876069) (lf 3195173)) (node (node (lf 10404369013426501156891) (lf 131954818678848) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 141300197728433) (lf 8781496940485470027802) (lf 141300197728433) (lf 141300197728433)) (lf 139104127590573) (lf 3514795)) (node (node (lf 106113677893777) (lf 846764694902824992) (lf 106113677893777) (lf 106113677893777)) (node (lf 14430134419) (lf 8781695102167609573408) (lf 14430134419) (lf 14430134419)) (lf 991351) (lf 1026913083681701928)) (node (node (lf 385063) (lf 1062952878165819452) (lf 385063) (lf 385063)) (node (lf 1135030266232520916) (lf 9445795918614033694780) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445881518900173848766) (lf 6862945485923151052828))) (node (node (node (lf 10805715081) (lf 9298023796645367906344) (lf 10805715081) (lf 10805715081)) (node (lf 33539064504349) (lf 8117459179931387346952) (lf 33539064504349) (lf 33539064504349)) (lf 128108608643271) (lf 3408183)) (node (node (lf 12684861595) (lf 1144046261780856928) (lf 12684861595) (lf 12684861595)) (node (lf 12027736546106338197510) (lf 8707854079378573721626) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203773452495) (lf 3359091)) (node (node (lf 11342766243) (lf 1044923082466983968) (lf 11342766243) (lf 11342766243)) (node (lf 1108007568553951430) (lf 8781541988576371720240) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1121531563521933496) (lf 1135006071808557108)) (node (node (lf 1369129474381414440) (lf 1062958371697426502) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 140202833862863) (lf 8781713137456840015942) (lf 140202833862863) (lf 140202833862863)) (lf 141304358969569) (lf 9297996768450533867548)))) (node (node (node (node (lf 548871) (lf 900818892124225566) (lf 548871) (lf 548871)) (node (lf 1515699) (lf 1062971569863491678) (lf 1515699) (lf 1515699)) (node (lf 70925010329633) (lf 8707908159957497610334) (lf 70925010329633) (lf 70925010329633)) (lf 3416479)) (node (node (lf 10268893331) (lf 6862999537914772619308) (lf 10268893331) (lf 10268893331)) (node (lf 9298023808194401697964) (lf 8707908112678497615880) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136904835899561) (lf 3227975)) (node (node (lf 4228112411) (lf 135798813491208) (lf 4228112411) (lf 4228112411)) (node (lf 1925327) (lf 846764696245076000) (lf 1925327) (lf 1925327)) (lf 1153054011597586608) (lf 131951596429336)) (node (node (lf 1044936279962468488) (lf 990890336124108848) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6376087579) (lf 8781713125362212110384) (lf 6376087579) (lf 6376087579)) (lf 70926889492573) (lf 7822131139562495524888))) (node (node (node (lf 13355901063) (lf 9371720700947792756776) (lf 13355901063) (lf 13355901063)) (node (lf 8120639541) (lf 9445426594857286320136) (lf 8120639541) (lf 8120639541)) (lf 123709958095008) (lf 3277083)) (node (node (lf 12416393353) (lf 1080987067548958766) (lf 12416393353) (lf 12416393353)) (node (lf 17114325151) (lf 8117360110635189665818) (lf 17114325151) (lf 17114325151)) (lf 16846266603) (lf 3473755)) (node (node (lf 53330676293663) (lf 891811142845382682) (lf 53330676293663) (lf 53330676293663)) (node (lf 16040845519) (lf 1062937480238071840) (lf 16040845519) (lf 16040845519)) (lf 8389566517) (lf 783713206245113886)) (node (node (lf 59927477755949) (lf 1153018270220443696) (lf 59927477755949) (lf 59927477755949)) (node (lf 12839492374438441861204) (lf 8191345264005464424508) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513900345131196) (lf 8265105198911463276568))) (node (node (node (lf 900812294652559497) (lf 7084387486198430908456) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 138001394393243) (lf 8707655911099364409352) (lf 138001394393243) (lf 138001394393243)) (lf 130307766132963) (lf 3195179)) (node (node (lf 981886983952629915) (lf 1117024661869101120) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9445602264933595480224) (lf 8191246166121964421146) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1135037413930598572) (lf 3309929)) (node (node (lf 8265006124671624773784) (lf 891800691847618592) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14832804051) (lf 846773492338098224) (lf 14832804051) (lf 14832804051)) (lf 2040055) (lf 1134999474738790440)) (node (node (lf 7449600047) (lf 1112519962461585468) (lf 7449600047) (lf 7449600047)) (node (lf 1135030266232471708) (lf 1044943972181082182) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023841345) (lf 1080956280014962716))) (node (node (node (lf 1204243) (lf 8265096200508301541416) (lf 1204243) (lf 1204243)) (node (lf 35738221977629) (lf 8781541966586139164680) (lf 35738221977629) (lf 35738221977629)) (lf 9076870068535266394278) (lf 3522871)) (node (node (lf 121508719730843) (lf 1144052859924365436) (lf 121508719730843) (lf 121508719730843)) (node (lf 963883583378350214) (lf 8781650062872800903194) (lf 963883583378350214) (lf 963883583378350214)) (lf 8855513644349823500462) (lf 3375481)) (node (node (lf 11745419399) (lf 1071955128343183392) (lf 11745419399) (lf 11745419399)) (node (lf 6510272597) (lf 1044931877553176624) (lf 6510272597) (lf 6510272597)) (lf 8389615707) (lf 1026922979286351930)) (node (node (lf 132504104607917) (lf 120958292295760) (lf 132504104607917) (lf 132504104607917)) (node (lf 9371954918371161194702) (lf 1071977664975962192) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224686305) (lf 9150449837458353291292)))) (node (node (node (node (lf 1335431) (lf 1008916278297755678) (lf 1335431) (lf 1335431)) (node (lf 2023609) (lf 1071986461069115443) (lf 2023609) (lf 2023609)) (node (lf 70925010313297) (lf 9445804952201567518828) (lf 70925010313297) (lf 70925010313297)) (lf 3227913)) (node (node (lf 14429642899) (lf 7084387488397454164012) (lf 14429642899) (lf 14429642899)) (node (lf 4362592287) (lf 9445795890026731372552) (lf 4362592287) (lf 4362592287)) (lf 8855486620552901755048) (lf 3162443)) (node (node (lf 122606352326811) (lf 1044933528968298504) (lf 122606352326811) (lf 122606352326811)) (node (lf 5436465223) (lf 8707709967489032486944) (lf 5436465223) (lf 5436465223)) (lf 2023651) (lf 864783491928686632)) (node (node (lf 163834346455084) (lf 999895882286219312) (lf 163834346455084) (lf 163834346455084)) (node (lf 16846135515) (lf 8117459208518689669180) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658419772) (lf 6641584554839210524696))) (node (node (node (lf 1188963496369373188) (lf 8486285992607378423848) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3825541145) (lf 8117288043145546956808) (lf 3825541145) (lf 3825541145)) (lf 6913040483) (lf 3490079)) (node (node (lf 32437539397651) (lf 8265006135112823734324) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738221944865) (lf 8781442897289941483546) (lf 35738221944865) (lf 35738221944865)) (lf 1639378441399517284) (lf 3195229)) (node (node (lf 10625756967207516225564) (lf 999897533902471194) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 184724396580942) (lf 8560280130087163756576) (lf 184724396580942) (lf 184724396580942)) (lf 16712114389) (lf 1008893187614048286)) (node (node (lf 15906349229) (lf 103366106153020) (lf 15906349229) (lf 15906349229)) (node (lf 12839492374438441811996) (lf 9445723861019995635772) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023726687) (lf 6641539521041959993372))) (node (node (node (lf 1409168) (lf 9150422822457658785832) (lf 1409168) (lf 1409168)) (node (lf 1126003273486450842) (lf 846751502105542664) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15906709733) (lf 3326251)) (node (node (lf 33537319477275) (lf 136355549610104) (lf 33537319477275) (lf 33537319477275)) (node (lf 680003) (lf 990876586591518746) (lf 680003) (lf 680003)) (lf 69826438291503) (lf 3309933)) (node (node (lf 6778429481) (lf 135800424103968) (lf 6778429481) (lf 6778429481)) (node (lf 1810645) (lf 8707709976285125509168) (lf 1810645) (lf 1810645)) (lf 2039929) (lf 864786795630952494)) (node (node (lf 130853696299174) (lf 1153057306910392380) (lf 130853696299174) (lf 130853696299174)) (node (lf 52232909938719) (lf 8560280150977884684358) (lf 52232909938719) (lf 52232909938719)) (lf 70926889590849) (lf 7084333436405832597532))) (node (node (node (lf 14295441555) (lf 9150548923247225389096) (lf 14295441555) (lf 14295441555)) (node (lf 68723570810925) (lf 1044909887320621064) (lf 68723570810925) (lf 68723570810925)) (lf 57731273498665) (lf 3440955)) (node (node (lf 12684894365) (lf 1112477078017802248) (lf 12684894365) (lf 12684894365)) (node (lf 15638012103) (lf 8781713113267584204826) (lf 15638012103) (lf 15638012103)) (lf 132507192107241) (lf 3187075)) (node (node (lf 3825606697) (lf 846773490995847216) (lf 3825606697) (lf 3825606697)) (node (lf 6510272537) (lf 8191345257408394657840) (lf 6510272537) (lf 6510272537)) (lf 8255135803) (lf 1135012668878323776)) (node (node (lf 483379) (lf 127555362160720) (lf 483379) (lf 483379)) (node (lf 9371954918370892693662) (lf 1071978764487606352) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141303419248833) (lf 8412724189696705167388)))) (node (node (node (node (lf 73735) (lf 6420241649148895789096) (lf 73735) (lf 73735)) (node (lf 1564839) (lf 6936669400828223897608) (lf 1564839) (lf 1564839)) (lf 6510223393) (lf 3162383)) (node (node (lf 1677910025) (lf 8412580083304722071596) (lf 1677910025) (lf 1677910025)) (node (lf 8523341871) (lf 720660608143589402) (lf 8523341871) (lf 8523341871)) (lf 7315742819) (lf 3342667)) (node (node (lf 8191210140627843104918) (lf 1071931485487259656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6375989319) (lf 8117459193125526880288) (lf 6375989319) (lf 6375989319)) (lf 2056371) (lf 109962840268846)) (node (node (lf 401453) (lf 1044931878560006192) (lf 401453) (lf 401453)) (node (lf 14967070875) (lf 8781541995173441486908) (lf 14967070875) (lf 14967070875)) (lf 139105067180253) (lf 7084360455804573614104))) (node (node (node (lf 84122371432583) (lf 6862999535715749363752) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416622745) (lf 8781370829800298774536) (lf 12416622745) (lf 12416622745)) (lf 15369789603) (lf 3277089)) (node (node (lf 50031738740763) (lf 1008916280176803898) (lf 50031738740763) (lf 50031738740763)) (node (lf 70922862469153) (lf 8117414153830718210074) (lf 70922862469153) (lf 70922862469153)) (lf 1639378441399468076) (lf 3162463)) (node (node (lf 123705863954585) (lf 792721498770374688) (lf 123705863954585) (lf 123705863954585)) (node (lf 6107586579) (lf 8707863089876363362336) (lf 6107586579) (lf 6107586579)) (lf 16980549813) (lf 783718703803252776)) (node (node (lf 7449485359) (lf 999902477677985843) (lf 7449485359) (lf 7449485359)) (node (lf 139103322218709) (lf 9445732868219250393148) (lf 139103322218709) (lf 139103322218709)) (lf 141304358887615) (lf 8264852999531353325596))) (node (node (node (lf 148439304486918) (lf 7822284270745919422504) (lf 148439304486918) (lf 148439304486918)) (node (lf 35738222026797) (lf 8707709954294892953608) (lf 35738222026797) (lf 35738222026797)) (lf 1892455) (lf 3326257)) (node (node (lf 10805813403) (lf 9150593983432754987092) (lf 10805813403) (lf 10805813403)) (node (lf 1867976) (lf 1071941381092147226) (lf 1867976) (lf 1867976)) (lf 13503584176538181550126) (lf 3285391)) (node (node (lf 1315106070263595012) (lf 1112510064977739808) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 6376054855) (lf 8117459201921619902512) (lf 6376054855) (lf 6376054855)) (lf 141303956185273) (lf 963869285968166964)) (node (node (lf 11215908654132681343016) (lf 990900781685899334) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 105784551419033653416149022) (lf 8707863110767084290118) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002353) (lf 8264952078723155656732))) (node (node (node (lf 98966516727954) (lf 9371954888128416448552) (lf 98966516727954) (lf 98966516727954)) (node (lf 103916399665325) (lf 8560280116893024223240) (lf 103916399665325) (lf 103916399665325)) (lf 1621353597059760168) (lf 3350935)) (node (node (lf 1810589) (lf 1112485874110955528) (lf 1810589) (lf 1810589)) (node (lf 127556839325832) (lf 792721500716531744) (lf 127556839325832) (lf 127556839325832)) (lf 132507192074417) (lf 3416479)) (node (node (lf 7046766601) (lf 891809487940640816) (lf 7046766601) (lf 7046766601)) (node (lf 8120868889) (lf 9445723854422925869104) (lf 8120868889) (lf 8120868889)) (lf 16980598971) (lf 1117015862554853472)) (node (node (lf 1466531) (lf 130849266335795) (lf 1466531) (lf 1466531)) (node (lf 53332690051153) (lf 1153052355081388112) (lf 53332690051153) (lf 53332690051153)) (lf 9482770506746634698944) (lf 6641584558137745408030))))) (node (node (node (node (node (lf 155653) (lf 6862963501421172195358) (lf 155653) (lf 155653)) (node (lf 1098981675520925874) (lf 1062970470351863900) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510338081) (lf 8707908158857985982556) (lf 6510338081) (lf 6510338081)) (lf 3227907)) (node (node (lf 2080579607) (lf 9372062974519473537064) (lf 2080579607) (lf 2080579607)) (node (lf 103915996946589) (lf 8707863076682223829000) (lf 103915996946589) (lf 103915996946589)) (lf 128108608659625) (lf 3547567)) (node (node (lf 52229017165851) (lf 74772159815688) (lf 52229017165851) (lf 52229017165851)) (node (lf 876635) (lf 8781442900588476366880) (lf 876635) (lf 876635)) (lf 141303419314353) (lf 3441023)) (node (node (lf 828759099802173576) (lf 98418102501424) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6241869907) (lf 8707908134668730171440) (lf 6241869907) (lf 6241869907)) (lf 16846119099) (lf 7084252369413516525592))) (node (node (node (lf 319495) (lf 8412490009113151242280) (lf 319495) (lf 319495)) (node (lf 2023575) (lf 8559982879317617229832) (lf 2023575) (lf 2023575)) (lf 141302345490593) (lf 3326223)) (node (node (lf 10268893321) (lf 8412580084404233699374) (lf 10268893321) (lf 10268893321)) (node (lf 17114325179) (lf 6936768489915630878746) (lf 17114325179) (lf 17114325179)) (lf 1007723) (lf 3293521)) (node (node (lf 35736342749213) (lf 1112477079225761818) (lf 35736342749213) (lf 35736342749213)) (node (lf 909391) (lf 990879885126402080) (lf 909391) (lf 909391)) (lf 8389599349) (lf 810731505474502680)) (node (node (lf 7315365933) (lf 1071955129416925232) (lf 7315365933) (lf 7315365933)) (node (lf 53332555816989) (lf 1062952873400860732) (lf 53332555816989) (lf 53332555816989)) (lf 139104664527069) (lf 7896161310237346398232))) (node (node (node (lf 900803498022609030) (lf 9150395800859894513704) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1531963) (lf 8117360100739585015816) (lf 1531963) (lf 1531963)) (lf 7315693667) (lf 3227941)) (node (node (lf 10404369013426366930962) (lf 1080987068756918336) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 141300197728417) (lf 9445579727140221845530) (lf 141300197728417) (lf 141300197728417)) (lf 1135039063399416036) (lf 3408231)) (node (node (lf 106113677861009) (lf 846775146974248992) (lf 106113677861009) (lf 106113677861009)) (node (lf 14698569875) (lf 8781713116566119088160) (lf 14698569875) (lf 14698569875)) (lf 1040503) (lf 1035920282936459304)) (node (node (lf 516143) (lf 1062952874139287612) (lf 516143) (lf 516143)) (node (lf 1008927827197329564) (lf 9445804925813288452156) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9408965512754617893054) (lf 7084306414808068325404))) (node (node (node (lf 11879456905) (lf 9371810772940340330536) (lf 11879456905) (lf 11879456905)) (node (lf 68723570860085) (lf 8191246156226359771144) (lf 68723570860085) (lf 68723570860085)) (lf 131407277777095) (lf 3424567)) (node (node (lf 14832345243) (lf 9372063005305799114848) (lf 14832345243) (lf 14832345243)) (node (lf 127007083520135) (lf 8781641055673546145818) (lf 127007083520135) (lf 127007083520135)) (lf 140203773255855) (lf 3391859)) (node (node (lf 15503532199) (lf 1062947929088426016) (lf 15503532199) (lf 15503532199)) (node (lf 1108007568553951382) (lf 9445624775231123537968) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056315) (lf 1144013271063314484)) (node (node (lf 97318524526737) (lf 1112518863621029958) (lf 97318524526737) (lf 97318524526737)) (node (lf 123710025097375) (lf 999920069864292432) (lf 123710025097375) (lf 123710025097375)) (lf 141304358904033) (lf 8265006121918684200988)))) (node (node (node (node (lf 548883) (lf 7822284265248361283614) (lf 548883) (lf 548883)) (node (lf 1564857) (lf 1071984262045827123) (lf 1564857) (lf 1564857)) (node (lf 6510321745) (lf 8781695136252470034526) (lf 6510321745) (lf 6510321745)) (lf 3383707)) (node (node (lf 10671562903) (lf 7084360466799689891884) (lf 10671562903) (lf 10671562903)) (node (lf 9298023808194401697948) (lf 8781695088973470040072) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136905372803273) (lf 3260743)) (node (node (lf 6375596059) (lf 990890333439754248) (lf 6375596059) (lf 6375596059)) (node (lf 1925339) (lf 8117414157129253093408) (lf 1925339) (lf 1925339)) (lf 111830139851395718072385586) (lf 131951999082526)) (node (node (lf 8560118009301034123400) (lf 1112510066051481648) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 104576584825608357357961242) (lf 9445795912016963928112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926889492541) (lf 7895918115857467949080))) (node (node (node (lf 13356032135) (lf 6641611585233067819048) (lf 13356032135) (lf 13356032135)) (node (lf 4362543145) (lf 6936696422425988169736) (lf 4362543145) (lf 4362543145)) (lf 1153045214564941984) (lf 3293467)) (node (node (lf 828750302635278472) (lf 1135039059170656302) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581121) (lf 8191147086930162090010) (lf 1581121) (lf 1581121)) (lf 16040943843) (lf 3490139)) (node (node (lf 35736342732825) (lf 98416626106394) (lf 35736342732825) (lf 35736342732825)) (node (lf 184724396580942) (lf 1071944679627030560) (lf 184724396580942) (lf 184724396580942)) (lf 7852564533) (lf 810734804009386014)) (node (node (lf 7315365933) (lf 1153019922709741616) (lf 7315365933) (lf 7315365933)) (node (lf 12839366271999406669852) (lf 8560280145480326545468) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872513900345000124) (lf 9150548914451132366872))) (node (node (node (lf 11611119761) (lf 8264979106917989695528) (lf 11611119761) (lf 11611119761)) (node (lf 855787295844221082) (lf 8781442887394336833544) (lf 855787295844221082) (lf 855787295844221082)) (lf 15638241507) (lf 3244331)) (node (node (lf 981886983818403986) (lf 1135039060378615872) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9445602264933327044768) (lf 8560181047596826542106) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1135039063399366828) (lf 3178861)) (node (node (lf 15235080355) (lf 891811143248035872) (lf 15235080355) (lf 15235080355)) (node (lf 14832804051) (lf 8117414165925346115632) (lf 14832804051) (lf 14832804051)) (lf 2089207) (lf 783720902826508332)) (node (node (lf 131404458762415) (lf 1153024867290284083) (lf 131404458762415) (lf 131404458762415)) (node (lf 1826911) (lf 1062958370958999622) (lf 1826911) (lf 1826911)) (lf 70927023808609) (lf 9150341751067296202780))) (node (node (node (lf 1237139) (lf 1080980470076440616) (lf 1237139) (lf 1237139)) (node (lf 68723839311925) (lf 9445624753240890982408) (lf 68723839311925) (lf 68723839311925)) (lf 9076843046387410583718) (lf 3309881)) (node (node (lf 1319069) (lf 806229004821676040) (lf 1319069) (lf 1319069)) (node (lf 1035941177416278150) (lf 8707908122574102265882) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9372026984762365821102) (lf 3408249)) (node (node (lf 15503581351) (lf 1071944680231256096) (lf 15503581351) (lf 15503581351)) (node (lf 8120885333) (lf 1062946276331094064) (lf 8120885333) (lf 8120885333)) (lf 8389615675) (lf 1135009370343440442)) (node (node (lf 132503030833297) (lf 135804450734160) (lf 132503030833297) (lf 132503030833297)) (node (lf 8265145767599913156766) (lf 1153042459476590672) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224686273) (lf 9298023790048298139676)))) (node (node (node (node (lf 10872832134) (lf 131954818400286) (lf 10872832134) (lf 10872832134)) (node (lf 1564851) (lf 1153052358504087662) (lf 1564851) (lf 1564851)) (lf 53332555735073) (lf 3260681)) (node (node (lf 14429708439) (lf 8264979109117012951084) (lf 14429708439) (lf 14429708439)) (node (lf 8523358271) (lf 6493974574551758274586) (lf 8523358271) (lf 8523358271)) (lf 9150666052579047833768) (lf 3195211)) (node (node (lf 122608365592731) (lf 1112516660436992008) (lf 122608365592731) (lf 122608365592731)) (node (lf 6376005711) (lf 8781496943784004911136) (lf 6376005711) (lf 6376005711)) (lf 2023603) (lf 131952670171176)) (node (node (lf 1342130966965370924) (lf 1112511165563125808) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14832853147) (lf 8191246184813662093372) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658288700) (lf 6862945483724127797272))) (node (node (node (lf 1188972292462395396) (lf 9150368779262130241576) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8120639513) (lf 8191075019440519381000) (lf 8120639513) (lf 8120639513)) (lf 7181492323) (lf 3178785)) (node (node (lf 50031738724379) (lf 8412580087702768582708) (lf 50031738724379) (lf 50031738724379)) (node (lf 70922862567473) (lf 9445525683944693301274) (lf 70922862567473) (lf 70922862567473)) (lf 1639370194860933164) (lf 3277149)) (node (node (lf 10625756967207516209176) (lf 1062947928685772826) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 184724396580942) (lf 8707854082677108604960) (lf 184724396580942) (lf 184724396580942)) (lf 16712114357) (lf 1116979578671136798)) (node (node (lf 129754989985965) (lf 135802303152188) (lf 129754989985965) (lf 129754989985965)) (node (lf 123709890978005) (lf 8560289152679581302844) (lf 123709890978005) (lf 123709890978005)) (lf 115457138711704186634747966) (lf 6862900449926877265948))) (node (node (node (lf 11544002704) (lf 9297996775047603634216) (lf 11544002704) (lf 11544002704)) (node (lf 1126004372998078618) (lf 8117414143935113560072) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16443580645) (lf 3178801)) (node (node (lf 51129505521691) (lf 139654084493438) (lf 51129505521691) (lf 51129505521691)) (node (lf 15369674953) (lf 999883785980477466) (lf 15369674953) (lf 15369674953)) (lf 13503584176538450182222) (lf 3342701)) (node (node (lf 1315079681447624708) (lf 990879885126164512) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 2007253) (lf 8781496952580097933360) (lf 2007253) (lf 2007253)) (lf 8121131113) (lf 1135002773273673774)) (node (node (lf 130854635831471) (lf 108863664291910) (lf 130854635831471) (lf 130854635831471)) (node (lf 69825364451359) (lf 8707854103567829532742) (lf 69825364451359) (lf 69825364451359)) (lf 70926889394241) (lf 8264925057125391384604))) (node (node (node (lf 14295474329) (lf 1080987067146305576) (lf 14295474329) (lf 14295474329)) (node (lf 68723570810909) (lf 1062924286098538504) (lf 68723570810909) (lf 68723570810909)) (lf 66527500754985) (lf 3522875)) (node (node (lf 14832378013) (lf 792708304630841352) (lf 14832378013) (lf 14832378013)) (node (lf 13490512009) (lf 9445795899922336022554) (lf 13490512009) (lf 13490512009)) (lf 141303419363565) (lf 3219847)) (node (node (lf 3288670217) (lf 846775148047990832) (lf 3288670217) (lf 3288670217)) (node (lf 8120885273) (lf 8560280138883256778800) (lf 8120885273) (lf 8120885273)) (lf 17114833147) (lf 123158725263456)) (node (node (lf 417811) (lf 135805256138832) (lf 417811) (lf 417811)) (node (lf 9371950412022486253726) (lf 1153043558988234832) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506747171700960) (lf 1080987066340999196)))) (node (node (node (node (lf 1543577607) (lf 6641602578033813061672) (lf 1543577607) (lf 1543577607)) (node (lf 1564823) (lf 7305604282303086018568) (lf 1564823) (lf 1564823)) (lf 8657838113) (lf 3211535)) (node (node (lf 2214797321) (lf 1080969475228434476) (lf 2214797321) (lf 2214797321)) (node (lf 12953575599) (lf 8117288053041151606810) (lf 12953575599) (lf 12953575599)) (lf 8255283307) (lf 3178833)) (node (node (lf 999903581619609754) (lf 1071955126732570632) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7449731143) (lf 8191246169420499304480) (lf 7449731143) (lf 7449731143)) (lf 1859795) (lf 109964048228416)) (node (node (lf 4094042157) (lf 1112516663121346608) (lf 4094042157) (lf 4094042157)) (node (lf 14698569883) (lf 9445624781828193304636) (lf 14698569883) (lf 14698569883)) (lf 139105067049149) (lf 900818891721572376))) (node (node (node (lf 110510650499207) (lf 7084360464600666636328) (lf 110510650499207) (lf 110510650499207)) (node (lf 16711622837) (lf 9445453616455050592264) (lf 16711622837) (lf 16711622837)) (lf 15504007331) (lf 3293473)) (node (node (lf 50031738707987) (lf 8265096210403906191418) (lf 50031738707987) (lf 50031738707987)) (node (lf 96718788228421268288241696) (lf 8191201130125690634266) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 139104127639781) (lf 3277151)) (node (node (lf 123705863954577) (lf 806241101060374560) (lf 123705863954577) (lf 123705863954577)) (node (lf 14430150867) (lf 8781650066171335786528) (lf 14430150867) (lf 14430150867)) (lf 16443547861) (lf 837761899331797032)) (node (node (lf 3288719399) (lf 999902479355985980) (lf 3288719399) (lf 3288719399)) (node (lf 123709890928797) (lf 8781695117560772362300) (lf 123709890928797) (lf 123709890928797)) (lf 140204578824415) (lf 9150296715071022415900))) (node (node (node (lf 148439304617990) (lf 8265006128515753967656) (lf 148439304617990) (lf 148439304617990)) (node (lf 35738222026781) (lf 8781496930589865377800) (lf 35738222026781) (lf 35738222026781)) (lf 61029942616135) (lf 3391797)) (node (node (lf 10805813403) (lf 1080987070233313366) (lf 10805813403) (lf 10805813403)) (node (lf 1867988) (lf 1153006175592775706) (lf 1867988) (lf 1867988)) (lf 140203907735787) (lf 3309935)) (node (node (lf 3154452519) (lf 999897534305124384) (lf 3154452519) (lf 3154452519)) (node (lf 5839052823) (lf 8191246178216592326704) (lf 5839052823) (lf 5839052823)) (lf 1153058410315284712) (lf 1026919680751468596)) (node (node (lf 11215908654132681343016) (lf 999907980940656710) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 105785658228184424664121374) (lf 8781650087062056714310) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002337) (lf 9297969746852769595420))) (node (node (node (lf 116558702772370) (lf 1080989266169593896) (lf 116558702772370) (lf 116558702772370)) (node (lf 139100906021045) (lf 8707854069482969071624) (lf 139100906021045) (lf 139100906021045)) (lf 1621361843598295080) (lf 3375425)) (node (node (lf 14832607389) (lf 846775145363636232) (lf 14832607389) (lf 14832607389)) (node (lf 745551) (lf 8117360113933724549152) (lf 745551) (lf 745551)) (lf 141303419363505) (lf 3539325)) (node (node (lf 57727649128457) (lf 891811144321777712) (lf 57727649128457) (lf 57727649128457)) (node (lf 8120967193) (lf 8560289146082511536176) (lf 8120967193) (lf 8120967193)) (lf 17114816747) (lf 1035953268285292644)) (node (node (lf 1466515) (lf 130853897093200) (lf 1466515) (lf 1466515)) (node (lf 70925010329693) (lf 8560289170271767347292) (lf 70925010329693) (lf 70925010329693)) (lf 9482770504547611443392) (lf 1080956280149180446))))) (node (node (node (node (node (lf 548869) (lf 8264916051025648255006) (lf 548869) (lf 548869)) (node (lf 516153) (lf 1071977664975962163) (lf 516153) (lf 516153)) (node (lf 70925010329681) (lf 8781695135152958406748) (lf 70925010329681) (lf 70925010329681)) (lf 3318163)) (node (node (lf 5838675991) (lf 9372080988917983051816) (lf 5838675991) (lf 5838675991)) (node (lf 139100905971885) (lf 8781650052977196253192) (lf 139100905971885) (lf 139100905971885)) (lf 132506789388489) (lf 3162439)) (node (node (lf 2214846487) (lf 98415418146824) (lf 2214846487) (lf 2214846487)) (node (lf 1486246157188972610) (lf 9445525687243228184608) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1085498367919587504) (lf 3309953)) (node (node (lf 1044936280432255142) (lf 96765009854512) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8255152219) (lf 8781695110963702595632) (lf 8255152219) (lf 8255152219)) (lf 2072701) (lf 8264843990133075312664))) (node (node (node (lf 581639) (lf 1080958479843557416) (lf 581639) (lf 581639)) (node (lf 9076653869361316282518) (lf 8707556831907562078216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 141302345474209) (lf 3162395)) (node (node (lf 10805780617) (lf 1080969475362652206) (lf 10805780617) (lf 10805780617)) (node (lf 12819226783) (lf 7305703371390492999706) (lf 12819226783) (lf 12819226783)) (lf 16040960235) (lf 3342673)) (node (node (lf 53328528793629) (lf 806241100657721370) (lf 53328528793629) (lf 53328528793629)) (node (lf 14966972615) (lf 999887084515360800) (lf 14966972615) (lf 14966972615)) (lf 8121131061) (lf 1008889889079164952)) (node (node (lf 4094042157) (lf 1071953476324278320) (lf 4094042157) (lf 4094042157)) (node (lf 68725718605853) (lf 1071960072789819452) (lf 68725718605853) (lf 68725718605853)) (lf 139104664395965) (lf 8265096191712208519192))) (node (node (node (lf 900812294115631238) (lf 9297969753449839362088) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4094124059) (lf 8191147077034557440008) (lf 4094124059) (lf 4094124059)) (lf 7315726437) (lf 3326245)) (node (node (lf 837756402579759250) (lf 9150593972437638709312) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7121298999747529801888) (lf 891797393983979546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1080994218402152620) (lf 3457383)) (node (node (lf 123705863905425) (lf 846764698862321696) (lf 123705863905425) (lf 123705863905425)) (node (lf 981902380739747986) (lf 9445795903220870905888) (lf 981902380739747986) (lf 981902380739747986)) (lf 974951) (lf 131952670801960)) (node (node (lf 909359) (lf 1071960072789655603) (lf 909359) (lf 909359)) (node (lf 1135030266232520860) (lf 990900775847329862) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105473) (lf 8264898035527627112476))) (node (node (node (lf 11879587985) (lf 131954818482216) (lf 11879587985) (lf 11879587985)) (node (lf 68723570860061) (lf 8560181037701221892104) (lf 68723570860061) (lf 68723570860061)) (lf 131407143526599) (lf 3473719)) (node (node (lf 12684861595) (lf 1135043461646352504) (lf 12684861595) (lf 12684861595)) (node (lf 127008023044231) (lf 8560289133987883630618) (lf 127008023044231) (lf 127008023044231)) (lf 9372026984762366017742) (lf 3506547)) (node (node (lf 11745419427) (lf 1112518861070893088) (lf 11745419427) (lf 11745419427)) (node (lf 1108003719927611542) (lf 990888681219424304) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523849851) (lf 864793392700719162)) (node (node (lf 132503030833321) (lf 1071965570347876403) (lf 132503030833321) (lf 132503030833321)) (node (lf 140202699612375) (lf 1044956066809086032) (lf 140202699612375) (lf 140202699612375)) (lf 141304358904001) (lf 8412580074508629049372)))) (node (node (node (node (lf 1161964988953313284) (lf 8265006123018195828766) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 1515687) (lf 1071984266676387944) (lf 1515687) (lf 1515687)) (node (lf 8657838173) (lf 8781713150650979549278) (lf 8657838173) (lf 8657838173)) (lf 3178761)) (node (node (lf 10268893319) (lf 8264952087519248678956) (lf 10268893319) (lf 10268893319)) (node (lf 4362592315) (lf 9445777875628221857800) (lf 4362592315) (lf 4362592315)) (lf 9150666052579048063176) (lf 3293511)) (node (node (lf 6375596055) (lf 1112510063367127048) (lf 6375596055) (lf 6375596055)) (node (lf 15705260238) (lf 8191201133424225517600) (lf 15705260238) (lf 15705260238)) (lf 2007251) (lf 810740296400142376)) (node (node (lf 1044936280432255112) (lf 999895880608145456) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14967087323) (lf 9445804919216218685488) (lf 14967087323) (lf 14967087323)) (lf 70926889361469) (lf 8264852997332330070040))) (node (node (node (lf 891803995751907463) (lf 6862972514117985091624) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 4362543129) (lf 7305631303900850290696) (lf 4362543129) (lf 4362543129)) (lf 140752589668512) (lf 3326235)) (node (node (lf 1269787) (lf 8264979113515059462196) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 8560081968405024210970) (lf 35738356162593) (lf 35738356162593)) (lf 16846282987) (lf 3539291)) (node (node (lf 10625612834976808796184) (lf 990890334647713818) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 184724396580942) (lf 1153009474127659040) (lf 184724396580942) (lf 184724396580942)) (lf 16980582645) (lf 837756401773658142)) (node (node (lf 12685025453) (lf 1153018270221000752) (lf 12685025453) (lf 12685025453)) (node (lf 12839492374438441861148) (lf 8707854098070271393852) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9335178535360133824700) (lf 9150593950447406153752))) (node (node (node (lf 11544002704) (lf 8412553059507934543912) (lf 11544002704) (lf 11544002704)) (node (lf 1126004373065261234) (lf 9445525674049088651272) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15906676963) (lf 3260715)) (node (node (lf 981886983952621714) (lf 1144046259633373248) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9445602263833815416992) (lf 8707755000186771390490) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1957999) (lf 3195245)) (node (node (lf 124256760676515) (lf 891800695136108576) (lf 124256760676515) (lf 124256760676515)) (node (lf 1745107) (lf 8191201142220318539824) (lf 1745107) (lf 1745107)) (lf 2023655) (lf 1026915282704957484)) (node (node (lf 104465417232550) (lf 1153024870713393212) (lf 104465417232550) (lf 104465417232550)) (node (lf 53332690001951) (lf 1071965570347958342) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808577) (lf 9297915703657241051164))) (node (node (node (lf 1269907) (lf 9150539916047970631720) (lf 1269907) (lf 1269907)) (node (lf 68723839311917) (lf 990866690986868744) (lf 68723839311917) (lf 68723839311917)) (lf 1908841) (lf 3359035)) (node (node (lf 12684894365) (lf 1112473779482869768) (lf 12684894365) (lf 12684894365)) (node (lf 1035945575462789254) (lf 8781695098869074690074) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9372026984762097385646) (lf 3424633)) (node (node (lf 1384489) (lf 1112519960582537248) (lf 1384489) (lf 1384489)) (node (lf 5839167513) (lf 1071953475720052784) (lf 5839167513) (lf 5839167513)) (lf 8523833435) (lf 1026926277821235264)) (node (node (lf 8855301943827497320616) (lf 122057803939920) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9371954918371161194654) (lf 1044957166320730192) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303956250849) (lf 9371810766343270563868)))) (node (node (node (node (lf 73733) (lf 1080987066475216926) (lf 73733) (lf 73733)) (node (lf 1466535) (lf 5903651732698609958920) (lf 1466535) (lf 1466535)) (lf 70925010313249) (lf 3293449)) (node (node (lf 14429642887) (lf 9297996777246626889772) (lf 14429642887) (lf 14429642887)) (node (lf 8523341883) (lf 6936696432321592819738) (lf 8523341883) (lf 8523341883)) (lf 1925227) (lf 3244363)) (node (node (lf 855771900802187414) (lf 1062947927477813256) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 7449747535) (lf 9445579730438756728864) (lf 7449747535) (lf 7449747535)) (lf 2056419) (lf 1116985074618228776)) (node (node (lf 163834346553388) (lf 1044931877552939056) (lf 163834346553388) (lf 163834346553388)) (node (lf 14967070931) (lf 8560181066288524214332) (lf 14967070931) (lf 14967070931)) (lf 141304224768237) (lf 1080956279746527256))) (node (node (node (lf 1188972293469052934) (lf 9297942731852075089960) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 94300641436780481642561560) (lf 8560009900915381501960) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 15504023779) (lf 3211553)) (node (node (lf 32437673615379) (lf 8265006138411358617658) (lf 32437673615379) (lf 32437673615379)) (node (lf 70922862567457) (lf 7305757414586021543962) (lf 70922862567457) (lf 70922862567457)) (lf 1639378441399517228) (lf 3293533)) (node (node (lf 106113677910173) (lf 1071941381091909658) (lf 106113677910173) (lf 106113677910173)) (node (lf 22549364817) (lf 8781641058972081029152) (lf 22549364817) (lf 22549364817)) (lf 16980549861) (lf 1134993977180651550)) (node (node (lf 1433647) (lf 990895284127760444) (lf 1433647) (lf 1433647)) (node (lf 139103053766869) (lf 8707863105269526151228) (lf 139103053766869) (lf 139103053766869)) (lf 115457138711704186634616894) (lf 7084261378811794538524))) (node (node (node (lf 1409180) (lf 9371783751342576058408) (lf 1409180) (lf 1409180)) (node (lf 1548349) (lf 8191201120230085984264) (lf 1548349) (lf 1548349)) (lf 16443613413) (lf 3211569)) (node (node (lf 51131384569883) (lf 8265105231896812109908) (lf 51131384569883) (lf 51131384569883)) (node (lf 15302557896) (lf 1044919782925271066) (lf 15302557896) (lf 15302557896)) (lf 13503516619794991923246) (lf 3162479)) (node (node (lf 1315106070263595048) (lf 990890335050367008) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 1761367) (lf 9445579739234849751088) (lf 1761367) (lf 1761367)) (lf 8658034793) (lf 864790094165835828)) (node (node (lf 1450033) (lf 135802974240838) (lf 1450033) (lf 1450033)) (node (lf 69825364418591) (lf 8781641079862801956934) (lf 69825364418591) (lf 69825364418591)) (lf 14167680482238421270592) (lf 1080959578549895196))) (node (node (node (lf 14295670937) (lf 9150593959243499175976) (lf 14295670937) (lf 14295670937)) (node (lf 95507501207548606221221916) (lf 1071931485487497224) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 66527500738601) (lf 3277117)) (node (node (lf 121508719763613) (lf 806241099449761800) (lf 121508719763613) (lf 121508719763613)) (node (lf 128106595147913) (lf 6936768493214165762080) (lf 128106595147913) (lf 128106595147913)) (lf 132507192107185) (lf 3375485)) (node (node (lf 7046832169) (lf 846773494955343920) (lf 7046832169) (lf 7046832169)) (node (lf 8120967253) (lf 8707854091473201627184) (lf 8120967253) (lf 8120967253)) (lf 16980599019) (lf 16107765904)) (node (node (lf 1482931) (lf 129754385449040) (lf 1482931) (lf 1482931)) (node (lf 1843297) (lf 1062977062656868432) (lf 1843297) (lf 1843297)) (lf 9482770506747171700928) (lf 9150593952646429409308)))) (node (node (node (node (lf 2617319431) (lf 6862963506918730334248) (lf 2617319431) (lf 2617319431)) (node (lf 2023615) (lf 693629114774667272) (lf 2023615) (lf 2023615)) (lf 70925010214945) (lf 3244303)) (node (node (lf 3825475609) (lf 9298023798844391161900) (lf 3825475609) (lf 3825475609)) (node (lf 12953575583) (lf 8560009910810986151962) (lf 12953575583) (lf 12953575583)) (lf 893035) (lf 3211601)) (node (node (lf 999903581619609750) (lf 720660606197432346) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 647239) (lf 8560181050895361425440) (lf 647239) (lf 647239)) (lf 1859763) (lf 131954280783936)) (node (node (lf 7315267629) (lf 1062947930162167856) (lf 7315267629) (lf 7315267629)) (node (lf 16846119067) (lf 990895278289190972) (lf 16846119067) (lf 16846119067)) (lf 141304224719085) (lf 8264952076524132401176))) (node (node (node (lf 110511187370119) (lf 8264952085320225423400) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953526425) (lf 6936768480020026228744) (lf 12953526425) (lf 12953526425)) (lf 15772442787) (lf 3326241)) (node (node (lf 10404224882845128286226) (lf 8412724206189379584058) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 96718788228421268019740704) (lf 8560136011600552755226) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 132507057823917) (lf 3318163)) (node (node (lf 88521223381137) (lf 792721503333777440) (lf 88521223381137) (lf 88521223381137)) (node (lf 14698586323) (lf 9445732852826087604256) (lf 14698586323) (lf 14698586323)) (lf 16443547829) (lf 864783497096069160)) (node (node (lf 4228259887) (lf 1044938479656304700) (lf 4228259887) (lf 4228259887)) (node (lf 139103322218653) (lf 9445777904215524180028) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099734106302) (lf 9297870667660967264284))) (node (node (node (lf 148439304618014) (lf 1080969474959999016) (lf 148439304618014) (lf 148439304618014)) (node (lf 68723839311931) (lf 9445579717244617195528) (lf 68723839311931) (lf 68723839311931)) (lf 108203214782563847118798886) (lf 3424565)) (node (node (lf 121506840682651) (lf 9150593984532266614870) (lf 121506840682651) (lf 121506840682651)) (node (lf 1630279) (lf 8191345245313766752282) (lf 1630279) (lf 1630279)) (lf 140203907735759) (lf 3342703)) (node (node (lf 6912548903) (lf 1044923081459916832) (lf 6912548903) (lf 6912548903)) (node (lf 122609976631495) (lf 8560181059691454447664) (lf 122609976631495) (lf 122609976631495)) (lf 9445854497302812360888) (lf 131953476108340)) (node (node (lf 1369121227842879528) (lf 1112516664597741638) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 123710025195735) (lf 8707908146763358076998) (lf 123710025195735) (lf 123710025195735)) (lf 141304359002305) (lf 7084387479601361141788))) (node (node (node (lf 116560313385106) (lf 1117024660258488360) (lf 116560313385106) (lf 116560313385106)) (node (lf 106115557138605) (lf 8781641045777941495816) (lf 106115557138605) (lf 106115557138605)) (lf 132506789404901) (lf 3408193)) (node (node (lf 14832607389) (lf 891787497708085256) (lf 14832607389) (lf 14832607389)) (node (lf 876623) (lf 8191147090228696973344) (lf 876623) (lf 876623)) (lf 141303419347177) (lf 3359103)) (node (node (lf 128104984289447) (lf 891809491229130800) (lf 128104984289447) (lf 128104984289447)) (node (lf 1549304248956272724) (lf 8707863098672456384560) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 17114816731) (lf 1117018061578109028)) (node (node (lf 1482805) (lf 135805658841168) (lf 1482805) (lf 1482805)) (node (lf 53332690051105) (lf 8707863122861712195676) (lf 53332690051105) (lf 53332690051105)) (lf 9482761497348356702400) (lf 9150341752166807830558))))) (node (node (node (node (node (lf 155655) (lf 1080958479172468766) (lf 155655) (lf 155655)) (node (lf 93696104730989123072213014) (lf 1112519964609069148) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332689952801) (lf 8781713149551467921500) (lf 53332689952801) (lf 53332689952801)) (lf 3326211)) (node (node (lf 5838725143) (lf 7084333445201925619756) (lf 5838725143) (lf 5838725143)) (node (lf 7084401006900703232156) (lf 9445732839631948070920) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 132506789388457) (lf 3211591)) (node (node (lf 6375612447) (lf 74774777298952) (lf 6375612447) (lf 6375612447)) (node (lf 1794255) (lf 7305757417884556427296) (lf 1794255) (lf 1794255)) (lf 1153054011731837104) (lf 16107307075)) (node (node (lf 1044931881915957384) (lf 135801497845808) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6241869851) (lf 9445777897618454413360) (lf 6241869851) (lf 6241869851)) (lf 70926889558109) (lf 6862900447727854010392))) (node (node (node (lf 13355786375) (lf 9150359772062875484200) (lf 13355786375) (lf 13355786375)) (node (lf 4362543157) (lf 8781343808202534502408) (lf 4362543157) (lf 4362543157)) (lf 140752589668572) (lf 3195163)) (node (node (lf 12416458905) (lf 1008916279371497518) (lf 12416458905) (lf 12416458905)) (node (lf 17114325167) (lf 792718202181648410) (lf 17114325167) (lf 17114325167)) (lf 15906726115) (lf 3227993)) (node (node (lf 35736342749209) (lf 846775146571595802) (lf 35736342749209) (lf 35736342749209)) (node (lf 16040714439) (lf 1044923081460154400) (lf 16040714439) (lf 16040714439)) (lf 8389566565) (lf 1008892088102420508)) (node (node (lf 7315267629) (lf 1112519961656279088) (lf 7315267629) (lf 7315267629)) (node (lf 68725987057693) (lf 1153024867290447932) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131228) (lf 9150539907251877609496))) (node (node (node (lf 900812294652502150) (lf 9371756729744811786280) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 94905178124558541550665754) (lf 8560081958509419560968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852630117) (lf 3162411)) (node (node (lf 981871590655615122) (lf 9298167925027583557696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9445602264933595545776) (lf 8117459189826991996954) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1135039063399415980) (lf 3539303)) (node (node (lf 123708011454609) (lf 1112492472791433248) (lf 123708011454609) (lf 123708011454609)) (node (lf 1744981) (lf 7305757426680649449520) (lf 1744981) (lf 1744981)) (lf 974935) (lf 1116985076229275688)) (node (node (lf 7449468967) (lf 1071960077420576828) (lf 7449468967) (lf 7449468967)) (node (lf 1135028616763703452) (lf 999907975236288582) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023841401) (lf 8412471988117571960860))) (node (node (node (lf 96767761850504) (lf 7896161319033439420456) (lf 96767761850504) (lf 96767761850504)) (node (lf 35738221977645) (lf 8707754990291166740488) (lf 35738221977645) (lf 35738221977645)) (lf 131407143297191) (lf 3506487)) (node (node (lf 14832345243) (lf 1144050660901109880) (lf 14832345243) (lf 14832345243)) (node (lf 1035945575865450695) (lf 8707863086577828479002) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 9372026984762366017710) (lf 3252619)) (node (node (lf 15503515811) (lf 1071944679626792992) (lf 15503515811) (lf 15503515811)) (node (lf 1108007568553853078) (lf 999895880608383024) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389615723) (lf 1008908580776837178)) (node (node (lf 106114751766673) (lf 1153030368271532102) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245099679) (lf 1062970465587003472) (lf 122610245099679) (lf 122610245099679)) (lf 141304224751857) (lf 1080969474154692636)))) (node (node (node (node (lf 1204359) (lf 9150449838557864919070) (lf 1204359) (lf 1204359)) (node (lf 1515671) (lf 1153049059969204328) (lf 1515671) (lf 1515671)) (node (lf 6510321697) (lf 9445795942803289505896) (lf 6510321697) (lf 6510321697)) (lf 3211529)) (node (node (lf 14429659287) (lf 9297969755648862617644) (lf 14429659287) (lf 14429659287)) (node (lf 4362592303) (lf 8781713103371979554824) (lf 4362592303) (lf 4362592303)) (lf 9150666052579048063144) (lf 3342663)) (node (node (lf 86441664369572614550798358) (lf 999897532694511624) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1695823) (lf 8560136014899087638560) (lf 1695823) (lf 1695823)) (lf 2007219) (lf 837761894164414504)) (node (node (lf 163831125229612) (lf 999897535378866224) (lf 163831125229612) (lf 163831125229612)) (node (lf 14832853203) (lf 891816085681651772) (lf 14832853203) (lf 14832853203)) (lf 68726792364093) (lf 9150296712871999160344))) (node (node (node (lf 1122313) (lf 8412499016312405999656) (lf 1122313) (lf 1122313)) (node (lf 8120705081) (lf 720650712538939400) (lf 8120705081) (lf 8120705081)) (lf 140752589652128) (lf 3440927)) (node (node (lf 32437673631771) (lf 900825490670485556) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222010401) (lf 8707655920994969059354) (lf 35738222010401) (lf 35738222010401)) (lf 1941613) (lf 3178845)) (node (node (lf 10625756950164884652056) (lf 1112510064575086618) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 22549241934) (lf 8191345248612301635616) (lf 22549241934) (lf 22549241934)) (lf 16712114405) (lf 864777999537930270)) (node (node (lf 15906250925) (lf 891816092325429308) (lf 15906250925) (lf 15906250925)) (node (lf 12839492372788973043740) (lf 8781641074365243818044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2089087) (lf 6420178592157042720796))) (node (node (node (lf 1278096) (lf 1080966176425066536) (lf 1278096) (lf 1278096)) (node (lf 9224227824150620029082) (lf 7305757404690416893960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 134706081112293) (lf 3309867)) (node (node (lf 1286173) (lf 131956429357152) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 8781541976481743814682) (lf 581699) (lf 581699)) (lf 61030076833839) (lf 3260781)) (node (node (lf 3557138473) (lf 98417028759584) (lf 3557138473) (lf 3557138473)) (node (lf 16443482325) (lf 8560136023695180660784) (lf 16443482325) (lf 16443482325)) (lf 2023639) (lf 1135001673762045996)) (node (node (lf 1071961176731410598) (lf 1153024867290767420) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 69825498701855) (lf 8191345269503022563398) (lf 69825498701855) (lf 69825498701855)) (lf 70927023611969) (lf 6862972507520915324956))) (node (node (node (lf 1728659) (lf 8265105207707556298792) (lf 1728659) (lf 1728659)) (node (lf 68723839311901) (lf 999873890375827464) (lf 68723839311901) (lf 68723839311901)) (lf 66527500755045) (lf 3391803)) (node (node (lf 14832378013) (lf 806232303356608520) (lf 14832378013) (lf 14832378013)) (node (lf 1035945575865442438) (lf 9445777885523826507802) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9372022478413690945710) (lf 3449251)) (node (node (lf 2751782921) (lf 1153019921635999776) (lf 2751782921) (lf 2751782921)) (node (lf 8120967255) (lf 1153018270220681264) (lf 8120967255) (lf 8120967255)) (lf 8523833403) (lf 131954281414720)) (node (node (lf 434227) (lf 135804584968272) (lf 434227) (lf 434227)) (node (lf 9371954918371161129118) (lf 1062971565098647632) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141303956250817) (lf 1008916278163537948)))) (node (node (node (node (lf 1105927) (lf 9298167906335885885470) (lf 1105927) (lf 1105927)) (node (lf 1466519) (lf 6493947543058389352456) (lf 1466519) (lf 1466519)) (lf 8657838161) (lf 3326217)) (node (node (lf 1253401) (lf 8265006130714777223212) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 7305631313796454940698) (lf 4228243487) (lf 4228243487)) (lf 7449976939) (lf 3293515)) (node (node (lf 999887088878043286) (lf 1112518859460280328) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 663631) (lf 891800692518862880) (lf 663631) (lf 663631)) (lf 2056403) (lf 1134999473396146216)) (node (node (lf 1417261) (lf 1044933531652653104) (lf 1417261) (lf 1417261)) (node (lf 16846151899) (lf 8707755018878469062716) (lf 16846151899) (lf 16846151899)) (lf 141304224768221) (lf 8264916047727113371672))) (node (node (node (lf 1188972293469052932) (lf 9371729708147047514152) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12953526453) (lf 8707583853505326350344) (lf 12953526453) (lf 12953526453)) (lf 15772459235) (lf 3244321)) (node (node (lf 50029859659795) (lf 8412580091001303466042) (lf 50029859659795) (lf 50029859659795)) (node (lf 35737953509409) (lf 846761397710192666) (lf 35737953509409) (lf 35737953509409)) (lf 13429788191944845590572) (lf 3342685)) (node (node (lf 88521357598865) (lf 1071955127940530202) (lf 88521357598865) (lf 88521357598865)) (node (lf 6107619411) (lf 8560289137286418513952) (lf 6107619411) (lf 6107619411)) (lf 16980549845) (lf 1144001176435408926)) (node (node (lf 401455) (lf 1112510066856788028) (lf 401455) (lf 401455)) (node (lf 121510733455517) (lf 8781650081564498575420) (lf 121510733455517) (lf 121510733455517)) (lf 141304358887647) (lf 7822131141761518780444))) (node (node (node (lf 148437157003270) (lf 900825489865179176) (lf 148437157003270) (lf 148437157003270)) (node (lf 35738222026805) (lf 8560136001704948105224) (lf 35738222026805) (lf 35738222026805)) (lf 1099008067021611234) (lf 3309873)) (node (node (lf 51131384602653) (lf 9150548947436481200212) (lf 51131384602653) (lf 51131384602653)) (node (lf 1736904) (lf 1062934181703188506) (lf 1736904) (lf 1736904)) (lf 13503584176538449985582) (lf 3211631)) (node (node (lf 1315106069726691332) (lf 990879886938439712) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 5839151175) (lf 891809488611885104) (lf 5839151175) (lf 5839151175)) (lf 113643749955258445950943288) (lf 109963243552820)) (node (node (lf 35737416622121) (lf 990900775847247923) (lf 35737416622121) (lf 35737416622121)) (node (lf 105785658228184424664186958) (lf 8560289158177139441734) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002361) (lf 900818891990007836))) (node (node (node (lf 14295670941) (lf 9298167911833444024360) (lf 14295670941) (lf 14295670941)) (node (lf 95509714816837451367415836) (lf 8191345235418162102280) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1621361843598311524) (lf 3309885)) (node (node (lf 1548445) (lf 792708309194244104) (lf 1548445) (lf 1548445)) (node (lf 15638012041) (lf 7305703374689027883040) (lf 15638012041) (lf 15638012041)) (lf 141303419363561) (lf 3391869)) (node (node (lf 3825541129) (lf 1112492473865175088) (lf 3825541129) (lf 3825541129)) (node (lf 6510256153) (lf 8781641067768174051376) (lf 6510256153) (lf 6510256153)) (lf 16980599003) (lf 131956428898400)) (node (node (lf 1532083) (lf 135805524607056) (lf 1532083) (lf 1532083)) (node (lf 6510338141) (lf 1071986461069115472) (lf 6510338141) (lf 6510338141)) (lf 9482770506747171569856) (lf 9298167905236374257692)))) (node (node (node (node (lf 4764803079) (lf 7084324435803647606824) (lf 4764803079) (lf 4764803079)) (node (lf 1368215) (lf 8117261021547782684680) (lf 1368215) (lf 1368215)) (lf 141302345490653) (lf 3260687)) (node (node (lf 3825410057) (lf 7084360467899201519662) (lf 3825410057) (lf 3825410057)) (node (lf 17114341567) (lf 8707583863400931000346) (lf 17114341567) (lf 17114341567)) (lf 909419) (lf 3244369)) (node (node (lf 999903581552459926) (lf 806232304564568090) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7449862223) (lf 8707755003485306273824) (lf 7449862223) (lf 7449862223)) (lf 1728691) (lf 16107765827)) (node (node (lf 499757) (lf 1112518862144634928) (lf 499757) (lf 499757)) (node (lf 9224371956933029675162) (lf 999902477678149692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224653533) (lf 7084387477402337886232))) (node (node (node (lf 110511187435657) (lf 8412526037910170271784) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524441) (lf 7305703361494888349704) (lf 12416524441) (lf 12416524441)) (lf 1053968771944571042) (lf 3178789)) (node (node (lf 10404368998033204142098) (lf 9298167921729048674362) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557105825) (lf 8707709964190497603610) (lf 106115557105825) (lf 106115557105825)) (lf 139104396091565) (lf 3342687)) (node (node (lf 106113677893785) (lf 1112485875721568288) (lf 106113677893785) (lf 106113677893785)) (node (lf 14698602707) (lf 8707908125872637149216) (lf 14698602707) (lf 14698602707)) (lf 16443416757) (lf 1008898685172187176)) (node (node (lf 7449485359) (lf 1062952873400696883) (lf 7449485359) (lf 7449485359)) (node (lf 139103053717661) (lf 8781713131959281877052) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099733975230) (lf 6641584557038233780252))) (node (node (node (lf 1216014783430770694) (lf 9150449844055423057960) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 33539064504365) (lf 891787498379329544) (lf 33539064504365) (lf 33539064504365)) (lf 131407277777123) (lf 3359031)) (node (node (lf 1286299) (lf 1135039062526099552) (lf 1286299) (lf 1286299)) (node (lf 12027664488512300269574) (lf 8560280126788628873242) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 140203773485231) (lf 3482023)) (node (node (lf 6912598055) (lf 1044933530578911264) (lf 6912598055) (lf 6912598055)) (node (lf 122609976533143) (lf 8707755012281399296048) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410315284664) (lf 1116991673299042356)) (node (node (lf 1369129474381430828) (lf 1062958370958917683) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 140202833862875) (lf 8781695123058330501190) (lf 140202833862875) (lf 140202833862875)) (lf 141304358969585) (lf 8264979100320919928860))) (node (node (node (lf 116560313417874) (lf 1135039058768003112) (lf 116560313417874) (lf 116560313417874)) (node (lf 106115557073053) (lf 9445723832432693313544) (lf 106115557073053) (lf 106115557073053)) (lf 136904835916005) (lf 3440961)) (node (node (lf 1302559) (lf 891787500996575240) (lf 1302559) (lf 1302559)) (node (lf 745539) (lf 8560081971703559094304) (lf 745539) (lf 745539)) (lf 132507057856689) (lf 3383707)) (node (node (lf 128105521225897) (lf 1112497971423395888) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794139) (lf 8781650074967428808752) (lf 1794139) (lf 1794139)) (lf 17114816699) (lf 1135032460087623780)) (node (node (lf 11363716799950966136882) (lf 140749501890640) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510338129) (lf 8781650099156684619868) (lf 6510338129) (lf 6510338129)) (lf 3162371) (lf 9297915704756752678942))))))
set_option maxRecDepth 524288 in
private def p23400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0e1938c6e8cf30ca464b46738d0619ca330c6ef0cc1181e33c86068ca319e432846458cf21912316c6790c59188e33c86228cd71bcc335400d8de60032320c6f30c811a4636086908d5b1be437146ab8df21bda337c6f90cdd08d635e82348d531af438246778d7a19da301c6e70c051a9e37386a68d131b9c34446658de219922ffc6f10bfd1a5e37886d48d2b1bc435c450b8dca142a1c5c6ad07151a4e354838a8d231aac1c543058d2a0c12335c6930609199e34b83048ccb1a4418242358cd608d2103c667040d198e33282068cc3198c10346018cc2081a006c6010019181e303800c8c07180c00645ff8bfe00321a0c31d184102461a080909887153462446d98a92310a129c1f704a509460fb82508b87152c2e145bd8a9616f22b0c5490ac115762a4855c8ab715242ad45c18a961702235c54d08d5058e2a6816288d31534234414d83f205320bfc54f02fd0d862a7836086c7153c1b143678a9e0d9a244c5131901090624482408d771b6435d4cf9864e0c3266ec39119b933de18383c28db71af436d4cf58896114c2904cf385f20b62678c5b109ad33be17c8c6a99db01843d64ceb8b0a33a622084b888ef116c23b4ce780ca1eb230bc6790c2d33962ba8ce38a6a16a2670c58f075904ce04d840f0265337e00f8cd2984b081c2858c250cc133761c7852098eb31d425b4cc3987618aa334c2070d0619a23b3c2450ecd189e37986268dbf1b7c06a80d715311b7e59180d115a118e631c8cc300611ac636f86b0936f26d44db8224847b07dc11e4cdb871a0f0a66cc57d0b7d335e2c784b48b97220443b85cb1109333e14e8ccf0239093e0fb82a1049d33563078cd3813600c264cc2fd05f6163c64c4cd1867632c2667c20f0589333615881de8cb319e432c4ccb8676148264ccc99096919260ee86550de619240c8464f8c561af432781948dc71b8c2854c8b99161faa664c0df00da01fa663c24514392b6e1228ada8c631b043184cc585ee31aa661c6d90c25330620783aa997f0cd41d58cbd993e1a72366c69d0da100de36686f30d3900d601b8001006932ee65b83c099730d3c1a48cb0996f0d3c65ac34919651e663cc82630f3d09360fb824c8c4b18943788632989f0e34627463d8cf218f2659ccb1061931562a78c54996312b42558520995f0ac40984cad8732032263dc42318f532ae2db84ea995315e41264ca7836e077a652c85304ae2112651cc410d9519d636c867499431b6431c46478c8e1bc43294c9f8de61ac21b2c54f06c93276122876a9937106419a4c998d9e1acc1d643ef871a0fba64bc38d0b6e107c1f74c9588220cd2649c41d0669324606b83ac90e301b44384417882e0cd2647c06d191b0e640634c8b913a012c3b84c8983c2321e32b86a2990b153c2a583f29907153c2a583e89903085428e846898ff11145e846298db218a263ec4fb09d531ee2db83ee98f3009c17982ea98ef07342774c7587e21ad2639c1fb03f2004a638c40b08322cba637c46318db0bc417546578d7a195a600c6a50d6e0cb417d83aa97e731b45f983ff081630025f9cc6d17d60fdc5f94c6d8802105c2068be298d70d4416b415d82ba304a368c41306690fc635e86d087db0fc418383ec98d30c2418583ea89b7137426d830c812302441b14c458a960a8c62245bf8a9616fa101c1f704f2080a633c34d0a41319602c8c638062186630c86f10c19313e21083c48d331a64182455f8a92157a308c6e70c211bf662786fc98c3186c62fc6f30d99091e0f8824698bb083c105811498b719ec37fc6ff0df931661c4810b017d315e34286ca98ab0cec1b24c538d121b9c30e46818d021a0c37d465d8dde1972336c6ff0cd9196e15281cc8c13182432d81fe98a31124290411b823607fa153c2a709d107fe0f781fe989f1bfc3744c4d8cfe1bb637786ec989714d42d546e1890a142208dcc470dd5045e08b821b02351b7e37986348d8b1b7c362460b8c161b842854c49886a11aa623c6f90cb531162bf85be91cf091452848e583ee152c2bf8520919307d410141d3893a12d20e8c1d10432074a438c393018d1f0e3e1883b04c22122437c1f70af2094232fc54f011e0cec1b142418a9214bc12042cd8a6a16b428a8456849707dc12542bd8a6e16b2147c28f057a081c32f867a85930b3410582c890db218c42d85cb10bd21a646488e50b92239a433c0ef06a20f0a3d6c0f3009d1eae075804e8d9301cc02746058c0a1b223d4c0f9009d1e9e2a784db061a0cfc1f2857d06c6086c2df418d811e02aa0c3c187041a0632120c2410ac11e963d287a70f560da43d6436f86de21c443a836910d90dbe1b7886f06d621a21b7c36f06ea219a3d2c7a30f520dac3d247a386de0dd43d14c438a5e156a620c6f10c8d1ace36c86b2987f05e40ab4c3d802a05e40194c3b8c0a193a61cc3950a4130de3798648986b0094619c1bf00b518fe60e863e9863016c60ccc190c9130be1cc830c985b05cc615c01f006530a624f81b90321309e0c08044847f08fc0c24c258df21b8a342c6f10d09308e24e84b28cbf1bfc32f4c21804a016a60fc05b05fa064260ec6f10c31306e378862498331bcc30d46438dce190a60bc4450965305619484ec847b0a8c2bf824e828708f40a180aa82c7058c234417f811e0d8a0bec17f02fa0892609c43108b9) (q (ReplayFast.packedGroup 6 0xd4407c8dd50f5133066ce8b09020226c44d98cc1171e009c17983251bae0bac17482d905ae2e7421a835d0a760d1c1c3840f0a420eac1cb86af061a12542568d1106462e92660cd9d16120404012831d00b2186c30e861f193e1a246508cef17420bdc63582d7173a0d1c1c38cc099df367458489b11366343c16f8ba5065233945ce8387081e372c1d54ce598d60d44682838d01f20f0c1e384bb061a107c67246399b3a044c033804f0f52037c5ce8ab71b3a2c240808a51003218e2089ccef01be01b41cc804f00aa341c0658063032e06bc07f8113048629445d1824d093a16040ca830d18760c3c3108ca899df36745848ab719de018c6f380510f522e8c0cb8b9d070e103c24e8e03171e0b3c18e8e010cca2e8435782f71a620eaa701c2f300861b2416b4e01888a0b3c18e8d818cca1b2c2594cef956e36745848a51020233bc6c08b8f05e231ac16b809b173a0d1c1c3840f025e1ac41d54d81803236745848101063a32a430e86111c0231ac00a8d8099df294400c8d9d161204044d889b319de0c947018b9d0c73103c04d8625025e000c31c4e0398d60d44682838d01f212ec18683c7086e3742677ca51003236745848101171e0c74654861d0c2233bc700cb9d1b7e000c66f4dff87b20d541744dfd864e32ca6fdc1bf00b937e624e819d03211ae606586b9018d30ce1918c329bef039c0274df58b1210541d84df38452155a6f8c1c5068137be15080ca9bdb07146f5cc311a4d37a635585909bcf018c6b94de185ee37826eecb8f004a2e946ee8b49037e0d0430d861d18be1a246f082d90882360c5d181a71b5137760318ddd00a137961ce839b1bc7113422a85209bc3343c5d04ddf9ace36ac31186b69bbb065c0e28ddb9a4e30641a0436986d20b7a6ecc101195136ce00c8db28877059c21d814c9baf0bcc63540a986a2341403d807f0a7a02a44644dd5807e01ea6e9c0ff1a0d374629a84569b9f0e246e6c31f0cc9372e1b6812e9acf0ff46b34dc981c6371e03680ca9a6b337c00f831906b234d26e2c30d01961604126434580de0d741a24dc3893e0642687c31b1a1d37066ca830c8c4b0e1c08080bf0c4a04ba6dfc387020218a405f4dbd996230ba6ddc4eb08fa13ba6dcc3f307d636de2db842e9b6b306402e4db3820e100c6d8cdab1b5f04bc6d6cca10c3d36ae190810700b136a624b84b29b4f12946174da5864a0c326d1c3c701961ae615086b89a13009418e89b113660d446828d09089a115430e8cdd0d120f1c16f859906aa35fc2904da182f230aa6cfc09b1a1536066ce8b0905ee337c5284d578882355a684cd9d1612360402c80ff02023422379c3270de50fee1fd83a89b3b356c07580531692366c5288173002a0064019860f0c1a30dc60e80551ab603ac0298b491b36294400c8197183f06dc60f4d9b80c2013a6ccc4a519f1014e03281af00a5365e0db818e8af30c84085805c8a7f01e429f807a849f15e4127447988b211e26cac4a91b27129c2904d1780f2345c03d4d91818a2ada6c7c2e1036a11642744d8d8b0a0ea26c5cc371a4d36261ac82de9a4f127c6934d8799ba1484254830c9b0b11446824d8388a20b6267dc4a5064e13c467d4d81871a0e4c5cf8ab71af30c846bc4d7f80de0d126bec2e118a60d0225dc44d08aa0b4c66e83c709760c326bdc39b0a41168e2d18cdd061935e6085805898f7307463d4d778b3e130a6bac0651ae706bc0284231846235ca628c44f18a1175e2eb85aa98f70c8c63d4d738d8a198a6b8c1b703b935be19d83629adb129427a84c49a5b0c8c6964d6b894a13c42624d699a221aba6b3c3810755351e1c08d469acb0f6435d868a9ac71154264853705b5358629b85aa9abf1a143064d5d89fe11442624d5b8f5601940758d2b83660152021c2f3004e010a36ac4f70daa16dc69543e98b6e0fa26accc1d00b118a6314861f00b1355e2c284b69aab017c6a9cc190321354632081569a9f006469e4d4d88c60b9a6a5c0610f553526220844505b20bc45d04d4787ee0eaa617c329185d351616b8d438a76115a6a0c589096934fe22081569a7b069c0db8d3d0c36016a69ecc371a7712740db81908c0f127430386989a7301ec29e8d378472232269ac60d0d0a0b7a699c1b7186215fa697cd2f032134c61a382d69a5f194434c4d2d803230ca695c30b09c934a606c8d069a4f07140c84d258cfe0aea691c3870181348625a8d1f86060eb2624c0d918913476297847f086a115a246c4590919346e01382f30089344660d83871a2202fa68cc6610e05345e29f88c89a2b0dfc1a383aa9a27306c1c380c31a23002c3324d0f88b60b82686c6db0d19342e00c80309a132adc683c06d018d34161a882da9a070d643784d01893a199267fc2f118d533f61938cfb88c613a2654c01900b1325e05080a70449320619382e898f70064637c1c500b5316660e87a6989301b403d4c218842304e1c688668f4f06dc02e457f893a06dc0c942a38afe0a8c12647a3837e0d02382c10b18b21be600380588def125c0df84d68de7118c17546f1804a0b7a377cc1d0dcf06dc1a046e5836e016a26ec4dd0f4d1b8e188832e8dab0ca463d415d8a8a0572360c37b0f451af62a28c1288bb151422e45578a82155a2dac5430b6916ce2a185b285c30b3c17042df859e0b7a35cc1f71951) (ReplayFast.packedGroup 6 0x10641964e89880e0cb26acc31d0de1227618b832c9123042c65445c181f60202154c2a90b81223e07e805480e301c4009437786c60dda445c0191ab200ca444c1f703ea3a22046c08d113a223c12b8894811b023444882631115023612e826b11110226046808900253a46077835100fd3a3e18b805a98c70c5c00c8c6300b53a360fa81fb00fd3a2e07a85a107913a2607a82c30b420a2a743c69b065d1c1660d8c1d06421c12742c4f31c813a0e32b817503b93a060128e429cff0c2c18384f71cfb117c2744e4b88ca0bba380c01900ad075e2b28e4b0b261aac380415b83ae056c1474e7b862e017202fc025063a017a73cc3ff1cef0c4c1994e75861639ce27984c29be714946f94e7186160c1c737c54d0a96139246ec01511b3006401948d780520baa46ac217005a31ca3d2c1df13620d021bbc7a50d820db61bb837106da23621bbc8d706ee2372360c3790d820dcc46a4e6d892e0c543324c7d8b6e31f2735c69d1c0d384670883309cd31a8419843eb81fe0faa733c6f9017d39961898e639cc21a7472e4e6187020c4c3354e5f804a0b8272ec40b0659396e0ce81b703be195472ccc371bf1395e24e81949cab007c16f4577997a0cc22bac5750aee0c32729c1370239394614c85b29c9f0bd401386f29c9b15bc1234e4b8aca16ca724c2930575391e14882ba9c8b136c2de4e43862e0cbc709805a9c8312942634e3f871a38f6194830c9c770c541974c158b6e305271cce331a1d38de302868c9c6b0c1c2774e339a121b8a718c411065538be24a8585098d38b633286cb0969388e0af81909bdf37bc6834e1d86160f0a04fc0b1013e388c527841906220cb434d8c1d004a38746d5805914aa03fc0808c8f143138ae1a68d949c5303e402a4e279c260cb2712c35318cd070e27f81af08a2070a711c0b1013e388620c801519cb0c5c196869f19b718446cf4cd3802a334a609c39912eb037c6834971883218c4669494786221064196869f002a184466f466399be18c66a4832c813f027c51e8e0f1455128607980528387015416d83bf099507061c980ca813f02c418b82f9013e2d1c7078b06813f02c400f809f15ea02c40e0832d0d3a1a6c61b8c1d0d0a0b7c170835506b2116458681c300b601640da81c501fe2c4c27c832909da13a4103c5b7085e31a20e1c943128e03e467280550652065c6938b1283830fd420583ff16162c3407c835119b5027e00f82cf08da383c4b8897312ee25d4609832d0d361a7c60e86850c22016c02c82df05c207040e181c5010e0d645a98b4d065233945a58207013e00540184207840e198c31886c5021e11741c384a10cc9304e1fa840b07fe2d2c6098b4c87d30ca41f44d599ab21832088c0d90222341a6c9cd930a92123a6c9c4cb098a15d46c94d6b88a235aa70fc4a9094e0d3c1a485209c3b03e406f8a531432386e70381011ab21a6a70cc4131c2f040470ac3171c1a0cb2709c6230d493846332869a9c1f01943d54e0d8d3630746544e0583423812705c4451739382608080589c0f104c1964e05893a1114322c4b302ae19143694db38d360caa6cec0151b2336843718d498c2e1a92684c6890d3d2e9665e83b0974712745cec4b3169300dc3714b0989662ade1f886a3065d29461c3866a9367077402e89b1983a194a453c439086a004c17682eb064a024235fc65703c1059620f83c4822706dc6208df8816302c452886bf004e044c0678d9d161226c44d9804f05e631ac16c82d700c62e7429d834d1692103c06981b7156e01b40098439029a148410c8165073a3714453832508512e3e60e8dd48d7f1afc5c74b9f8732047235fc31d004a02c45288db31a92018c02c8b490c3606640db8c371aaa37e46938303092a2e8c5d28d09016229440898d9d161233bc35f8b9d173e034c6178ab69a13044c0678d9d161201b455b80d31a122e726a4c113019e013a2bfc19d003215fc0db8c3b0c42015a699c19d063a34ca66ac6230d3102c66ce802f0226033c02780b100cd2e8629e88c8816336745848019002a335408980cf00aa06bc5d1804f093a00540588b8f1a92078c0f58197136226cc3208c3702ae349c0bc8ba51742334619382f108c60b6416b82e709d2114c66840b18032044c0678055032e367458482cf063a337c307860d186e003460e819500d232a412180b101fe3642701c4af036523162aa88c49c0310d42904d519aa2183a6f0c179006937761cb83951bc5360624e819d1b013756012831d00b10c1634483049b6736745848101156e037c6ce8b0901fe041c6838399173d0a8608e820f0116345a089cd9d161226c44d98113173e041c6d98a510806375406f806d19de2e7421483810f721afc5c7802705e6004c16c82d7087214ec1a68521073a032c0a682a1043e04726eacd9d1612044c5cf8db314a2100c0838ab7022e0e2435f8b8f05e6375c21488108d7f36745848403020e0c84012835907b21afc6e5c6231b5536ce6ce8cc1161134e60368d391991330604d8db28c73127433541138c72330455b806d0226009c179832505d6004c16c8167886a059c0a641138c7236745848cc1156e01b46778b9d081e0e6406f8d0701fe044c5a489b113662e3c01286e70c3a187c3448ca1025e025c03d8353069a36f45d28de11bb9360e17b8d829a2316dc2724cef98d6))) (q (ReplayFast.packedGroup 6 0xb6213bc19703e207bc6f381ad00c628444e28e570c9a19d43d4804f140a033c2c78276962b2d540cb8b1518761a8c19789f896ab0c5c4fc4b1583e2365a561c3111d5129761c980e9078d27460d880508ef303dc02743d988060d6418c83d88e4b009418e8c5318691bc617b8c268d9b0c5c72e4073974e0c5c58a80730f522ec2039c9d10d3a368c090869b0d0a327c58a87250d9a2b0c0398a5d0742034c1c3841307560d1c17b82f305b62e6c21786d90ef20dac37849d1865a3a4c4e8840b17612c560398b1514b91c960398a5d0e4a2c56058831700c22c5420c832d0d9a2b0c0398a5d00c22c5408080b1062e018c62c8b548e4b3c4c58a80b108321dcc3d4842e8d9b037c7878b1501620c5c749807314ba013c0318b5500aa065c34e8c370d9a30a45e146cd8d3630740398a5d01621b345d8804f00c62d541c98725178237fe34e8bb9986e37fa392cd990e491b360398a5d1e1e2c5418b8e051782379c02a8b55032e06dc3668c37031e090c703869b183a017407f8107195a2ee2702cf0f162a0c5c735807314ba30dc7028e8980c6013a702cb551bff067469d4da39e262c5266dc3131d111e5e00c8daa8c170e041d645938c161bd42c9452b81f201b41c98da312e901ce3cb8073158614ac58a80db1e2114ae3cb80b10a56273600c8cd28f2f0c5c05840738f2e02c40398bc1139a2c540328e5916a927364e6869b183a37625decf030965274658a80f31e21273619780b08f2f01cc5e080b100a2065c3cb82d9088227345d18b9a939b27340288073036527363cb82d905ae14ec2208051032e01cc5e089d1139a00542cc8bbd0896336c5e1832709f23534231833b196214846fe857d09c9336e24e84b319671b2c6208d268f2f01cc5e0879705e22ef44e7c0150b311e5e0288073005e1e5c0d949cb802a1e760b98d5e8f2f075404f463f8c7e055a2adc5310ab51c963738b9a87670d241d98cb28c630bc404f459982f23812039c59900e62e6c00f8f1319a62c52088c399022116660398b9b0c1a30742cc8df11785185e308869f1cb916660398b9b01620c44308869f0b3239745d8459980e62e6c00f80b10c1a166458a86850c2e138c5dc4617871a108419483ea8b330c44295c6110d3e3a4a199c01f09c5053e1d583130aed01ce7898b1500e60b6c2288bbd02f20ccc5d880b10816336a039c333176202c420583470b32300430b852b00e601dc0758b15085e026c39280350f3a012c0a787968b33033c295c055035e2d540cb8333176202c420589cb139e3c4c2958b1487830c846ff433386a2341478c8bbd02f2005419989d1139a11542268de31b2a33742cc83c107ea02c4186830f003218c40194333974e0d2478c833317793c66178845105a90cce00c8179002a00cc308869f062e0e3c1a4833307ea38a416d84c107813c5e17982d69e2b05e400a8ec29c1b0c5c7068e069e2703ac7874f11962a3c3e7868b551b362974784c1730332006400a8f089cb306dc18b832f1cb21a72786c065009d3c2e19080589e1300cc60fc60d183a183c61b8c1e9e0f0cec1b04f0587023732781c4411a0936c60838db089db041c6da44e789da0c242734d8980da0312271c3191b11137e26f84e306193c062b58592879f0a541e746818a5207fa2c8c6810b2114e629c88c89dff15ac1234efd8b9216d62b285b49df7034c02b4ef98b261aac3754db5864636d46934ef78b420f1277ac56f0b690f3e2b783cf0b6914ce2998ef480430084011866081870e1c06180070dc93bd611d85609de708ec29988c89b1f0c746c74ef1850a0f1a777c00900b53bb60128c5398a6343a775cc9f07593ba607c8d169dcf01744d881de9dcb1a7437145d58b1a175262ccc590d353b8e069869d0c4e30aa770c1dd0456077a76fc0e700a93b7660e869b0dc516962d285209db7037c0274eb5834a3ad276acd2d037e3b52743cc1d1d0d224619088909db306dc76bc6e51dab26c40ee4ed38562035c0994ed1802a337a6afc01f1abe1b8a767c0150c1305cc761452b802a05cc19a869d0d461a7c32086570c22078475a8033056e0ab400d801d02a6055c300852b0c113b3626a86dd03213b2e34d8c1d1be13b260128d0e9a27091424f8d129c630c54208858d1c623b1e65e83ac820b0084082805898df005c6374ec58d1e188c6f84da1802a368236ec6510db93b0e18b8019065e357e6a4803298570e1c08080c08c9f183460e8c6e85ff007c6158d5f1a1d002e17f800b0602030c122864e9d8303c40d6804c8187091406a80c280af040409886350c66189c60e805d00ae0bec00380be9d7f035c6574e7787f239da75ec1c518c53aee083888a9d730c5419843eb863a0faa672c41919c91c0e38185b49b1f009460e86851b1e016a75bc49d034609143338c3b1cad3ad615881e09b97340c0128dcb0d1d3ace00f83591aca0b7a758c38701a602fa670c0d707fa0e046704eaf833a1274756c331006e12ca755c2f705b137fe1c08695183a0ff46d58107002e37fa1f5c685183a0094378805906aa0faa711ce230d793aa600f82e08127024c1b14ea58832336e04d8ea48c6f336c31b4d4d864e3532753c21b041602aa752c0351d47184434f83349d43025c74fc019062e3a7631880309d3731040c74e9985c234241974e9783ce0b2274ac3111d27) (q (ReplayFast.packedGroup 6 0x1d7c1c685cd0ec639143ae4103820600f6033803c82070dcc01e81030232263c49d8213042e07d408e81071011046601f8f0e82070dcc4c7803d04b224ec109821703ea0d1c3ab89890e46249408c8103007620223abc93b0eb2033c069875712491d664c7893b03f207ec6ef801700251d5e109821703ee07ec08e80c48e470eec12f4373807a096449d81f503f6107c4c4806718e600e418b8e070d3a1a6c03c8627183a037c37c8924807700ec639403d86e600f463943739276082410b81f511ea02ac04d8722807b143c104851f042e07d401383650eb21d5c01e82f70e4615841b9875e84cf14a4780425984b224ec0fb826712e61ea44c48413009e037c3b3892484cf1de412cc25904ce2236104821703ea07ec07b80ab00f11f660d8805484cf07d40fd80f700f200e4639425f872630d212cc93b083225cc1098209058a07dc0fa8259116222d4130825f0fc6012c44b425983ee07d412c88ad04d2099c3ef804b112509660fa825704b60964446804b0fb1113e2278d869f0b00247364ec18c6604ba124c06d04923b027bac0d71ee93e0e0048e609f03110404f82d89eff1a8c72e4f7d8b1e068c78f4b4996923c7a1c5c66907152e7624b8b9c9ef7067c0c8407f80de01fa7bcc58507613ac6758833289db067c27642ff802a0bfa7bbc06d1d810bfe0bc82fe860b0b3c1c0830506653d562c48f5498af343c62b84b29eeb163c1d84d198ce2091a157c2af1a313dce20c8ead834212742228eac9d6f0e1c0058eb6845708ac34d4f3b88820b6a766c49f1d993ac63448f3a91b70d6446d408f811e0d9a01bc0371b5101360d6804c9a6f068c7b040bd998602f22d2c19f0161166e2cd85a4939315342a584e713910d2e1a5806f00f5030606083030329032e5cf80ca85070a0c03e46f982021be47584193848607140c94a8780fe34dc03d4a7f950e29dc2028a7e9ee301ac03f81fb044916661c680ef0b313dbe18583c69edb16341d84f6b864231927b4c06d01b201e213dc27b00fd3d9e64b81489ecb041c6ea4f3188b23cc27b1cc19032503860708d069ec3091472b4f5f877e16b27aec6851ca93d6e1cf830c9eb31a8c71d451788c6353446b84e5054e0d8c28b85be995b03fc6564f57804e0bb2489c913122208927aac4970961319600c8c649ea7152c2734f5187020ea22fdc311065515262a4854b0bf5156612180c4851f071c14741cb8a060c9c231855911ae072c0be45598a0615627a7c61d0d1228122acc32708c61bcc24988d70056156411281cb839616e42734f4d8a8615142694e799cf22df27a5c3b90515182e1fe860a9e930c4c6064f4781d601e26d9c40b1b653d1618a8db29e87102c6a08f41806e0caa79fc1b9093e34ba79ec58f01aa0eb279dc69f1cf13ce61ff877687ab0f544694f37806e12e2163c29b058d2cb61598b2c9e6b30a43238f1a8a1715c42854691892e0c6c335450b8d22142a799c3810c713cc60da84e68b03160412844ed848a13b2797c10307120f6a331c3110cc53cb623382ee98a703441228c52831b024403f807b04720632795c19b18513ca609587c89e4f065c7144f25848a03443ee4f2387f228ca0b2c38d02c93c860d4858f1e3f125c25a4d218352163c06b8d209e3b03e41e34f1b8372066c0ef4dc781be371a0aec6ad0d86057278cc3871cd93c4e34d8e789bf337e472f4f1186220c4c5ad4f0f83f607d403e4f0388262dc277ec3891d6d3bd607e81b281470cbc64381dc809b03dc026406b814601ac03d4c258ad230922d9cd190b653bc606783aa9d8303840654ccd8352333275dc49d03420642759c3871d6d37e66518df89d53101c6384e9b8852233a745c0d1195d39ae2c584b49cbf06746114e53870e394a716c4971c5914ae66480df072638a4778852a9ca7034c1d54e4d81ca06ca725cc5f0ca9381674d86529b9b01b406f807a8193039c1c980c89b970a741624dc981be36226dfc0d707fa33843588cae9b6b0e4c6e44da3882a365e15a8130898f0c2c2634d7b870e0e045104d39862a0c4c5ff4d33862a0c445344a8787f210445434d13862a0c445904b3d87f2104459e4d0386260e243324cf18702127c6e64c59870e0e045694c538712040c0604c3583f607dc0654c2b81c2374a613c39d1af5307e18a8e069787194435248a7863e33c2115c0d51a25056e115815a8a231444453462581a618925e0c199183d2ec60e28db4974f0c647594b9b863a372a5aac3211d752c561888e06942334e416d4a0b804a34ca36ac3290da9281618e8d028d83025c36048d5842a2352152c2a51ca527e61498efc93cb019476049c5863a397a49ac2951de924661938e4a8cef1094745462b852a39320aec47102b902462a7809086130c2426344ed893e0652241c39319f110d60e284ec81bb0e4c06e83c4854f0a9c2724163886a120c0b1459988420f0a13bc3c70b0a12e213ac27700aa16644d081f103de033c07580f701be03e44b389c5126a28141588c2b0c5619dc0cd82748b3327e413b85990032246403180508b330c5c13b859900a9190e34d8e068b3307cc06780eb01f2037c4b38a051b7e24d213bc1f303e207bc0cb8b15134209dc48c8019035e284400a8e570b32192c50586430c060564167844113ca21c617882d88ceb038c4384277962a09dc4d0464d85e6) (ReplayFast.packedGroup 6 0x2b0a05fc627017d22d60b988b480a7036c02948b580322f0446c48b3812e22be0fa81fb1e8d22b60bd8ec291473b2c71d48a19c261b9244fc4a51c7d0a1e0fb81f5035a0a1a0a1c03b03ea07ec18b8143112e26740db8e911406224c48a80190d92016a44cc0eb0075225e707803a828700ec4498d75042a085c639802d057e08240c18213039a225c00a8317007622644cb8179111603fc0a1860981d601520a1c209042a060c10b81f703f6065c0d889731b9203ac3d589251a2e050c304489980320c5c0fb81f5033206dc0b986e517822064416882b0c4230f40d88657137a095c0ec4897807635d447a8c73036e066418b82150426082410b8017005a1b9415f86211d06244a449cd4b007521c625e8744857f11444384287857e0a1a446cc290372191c0ee4809862e37fc19847e585f6381a3ebc45109851ebe4d881d88f373a1c373479990121b9a304c1f703ea091430487c10f0709a441c42c1836e390a01dc03b18e61e0c16047298f5e012c394478383ea07ec07b8779007201e23b8c0e50f0d1d9660c8eba8583223401d411981ee015201ec17b1abd00ee01e8119058200ec4e087559bfe326a01dc2c1007a04640ea821304120b1428c850f056200ec3aa8738807700ec01e81d500cd1d5608185ac807700f408c82b1058207541098209058a08540fb81f5039a066c0db803b1142227c3a8826100961f4239cc1f703ea1d543b282630ee100ee1098209058a146428781f703ea014402a808d00763d7c16b43bd82e6246a160c03d023207541098209058a085416083bd11f6060c0b981cd00ce06dc39c43bd86e606044d742c1807a0ac401e819b03aa08541098209042e07dc0fa82c103060ef4304817502e6244c228876d1166226445b826100961f92304c1f703ea207c3e1804b0e790ef60ea81f500ce0ef2160c1d5042a084c10481f51b0607340c282c108820b6401d83bd8e7a05443aa42c1833606dc0fb81f50ea2221c45088a3113e012c2608261077907e66a88032823300f408c88ef06e6252c0c0c1b71d01046600a86090079040e1a882ca819b098c72b403d807a060408c81f90eba1f5c160879906e6307418b81f703f601646d580ff019a24a408189da819b0c5c60e805901fe36ac1b987830826018c16780cd12661e6c34e8c9f18be12740288197035a249c2c78f75096e1f6e1a38f3a819b07dc0fd80cd06fe0e64332849d14111e0e4ec80250f063752160c7d7183a1d740fc83170582242c00c878319510b060fc875d0fb6037c0fc875d0fb624cc2098209042e1b4434e8c9f01ee249c05582c11ee91f6e3c3892d1266146428781f703ea013c02a81ad03ce16b4493858f01ae1f843ed82570fd51f5e34d875d03f21e6c06f87868f371b4449641f98eba07e2396c79b0e571a6c36841f98426085c056811502020c5c28c850f03f207dc0fa81fb1126018c396872b0026005c02c8c1d0d361b4402685ad0fae26d2449c101062e224c485841301a60e1c3cd86330d5e04bc1d580970581224e08083171952202660e869b19351f7660e86428faf098c39a47a180c61ea23cfc6390c351e6e60e8c1b0df11e6600b8c728f0f084c10b81f703f603145cf8c348233060408c803c8f0736ac07f87828ecf067c4014763848a200a08cc31718e6005c0d780551bce07dc0fd87630ece23ac073890b0da21a6c60e8dab00b20464487476798e6005c0808059183a1a6c36880f912151d8e10a82171bce31cc0168017035e01543b18ca91bb236ac02d80ff0ece184434f86d10f06039c498838d038a366449b478383ee07ec496810314011d9e639801719a51d8e10b8213041207dc60e869b0da203e406f80f7022a24b44da80ab02021d7e122809b0f0d1b2660e8db2830300f40c089631bce23bc00c81af062e38a402a80df01ee247c74385190a1e016c02c81b5038a042c4b4895b094a13d47208329195616aa144c3710659060618b8ab70511012603182f703020b5c364804885130a244aa875d9c5207ec0d68cef0412085c0fd80ab1dd10a266398317042a085c1448197035a250c2c7849d096e110422282d912be0bdc178802c8513102c104821700a201541448063019e02ac196869d193e0ec4160c3471e1d0a260fb81f50b0a163c2c4894312de0b04144462d86223aca12cc1a31d6d00f6639893b007a263c12c83f5002e36ac289cc1d0d362272165c0f91d1900f649d82cb11ea00f44c481f71c1a03fc0808dc912490b2e165897b06e7009c63942cb862200f44c4893b1c0e1a940fb81fb0c4618b437c8dd5124a046607f81038732033201ec2590426082420f82cb1356040c01e8259127607dc6da892506e625cc15a80d1023203e41dec7eb04c61f721b9c2150426082428981f703ea03ec7a58f708233085410982090a2607d41de83b91ee1040e1048259083e26ac10982cb007a24ec10b88f50156026c081888d12e5040e0fb81f5056a1e643cf87a104c20ef43c1403d807a040c4d5821304120b2c12c81f502320dcc081821304120b2c49d81f5115e26ac0fc81f503f6004c01c879b03f207ec0098317002e0ad44b9812b024e016460e869b03ea1b443eb80fd13110dce01d83728eb30c443abc32d0e472e3c34d4373820626ac1098209059609640fa81198eaa07d428c850f042608242af842d085e)))) (q (q (ReplayFast.packedGroup 6 0x190a350c9ad16f22dbc1fc83cb024210ac0568ab301be01b439380670d42359c1a3807b007e1fba350cb6f135a1a845bc40ad820e04841e580ad01a61c1408b86330d5e1cc43dc81310c16012c07b880504da01ca4d6cb6f13522d8c4d68dd7149926b64d683ff1c2926b607f810b1359276e7368f4489770c1c25d49ad8cea2aca4d4c31913b62dba474ceed1261233601b8eb886b732c471f42318342349a084c40b003e0b3c4d689a91cba1a7434d869f183a1a143088ac305be0ccc1ad8b8102222acc1c3866b086601647478109099e057c00f80151b4230d4019823108b9046e292811b1be521a66268df28b9b23a443485cd11992966106821f0155011601382f30086011432f81631ead284601289be93eb11346c349c3813e31aa4dfcdab1c26336a4ddc015185926e61798027008d26ae0b9817514ad23a62d788e884cf098c1334127845a049a4a7c1211d511b062098b3c86db1b041b648bd81be284237bc3230ded22ee0cc8c28850f03c414348b980da37ba1a2c39506890a9604582a490cf00ec4a746c9828627d22bdc57b06191b0e1a68cf487bf033c660423d816208f43618a5905e631ac11e86c314b20f7c0d986bd804e018c378893a87bf2eb41ef8b1100aa1b2418b869d0d36189c60e86f90d791b261ef86d116211b0e1ef8e2116211af606f8abe8b0f1b2444843df87be352c52c43df862e0f7c5d68e0f16a214a62948e5c87bf0f7c610809c87bf0c4c6768ce714b22d4400c83ff135508f65cb823d175a0f7c5888a0106a22afc2cc809d090b042c1c483ff08610f7e5cb831108320cb424283df14b1121634f86111da22e5a1efc69b183a08f45d68b9712622afc6fb80630dce2d4211ecb970622102c196869b183a00944ed8059013a03fc6098b970622102c196869b0d0a35641ab89c508b2009460e8e8f02be06d44ed809d00b21a743138c9f059e270c4df8abf070e1be43358b11092a10cc2678bbf0652363c277823d0b6e0f7c039848507560ea406780af0ace161c6cd88b911761ab417c82d30d8611b435e88bc890b0d1c16b82db090a352c17c47dd86221f743d1413987260d4433a8867027231224b4c0191143071474746d780da037c1cc80ff018d18c6377832c8b2700942db83290aa713ac27281b508b235f2294c019062e228224cc31713b50f361e68f5c88f30c8460e8665001236aa148c32918f904a61a68cb0813b02c404e8499169a06fc23c8197062a26e44dd849f1762349c61d8c41186e188435186530dae30cc19881df1dc2135c09485cf05220084692449988f2065c04e8631035e2ed46938c410d9636a422084451d562eca23cc63100aa01440308b0d08f2027405883151c0e1a7434d8627183a1be455d44799c522ea211ac69d12d21a6a04ec0b1176e11e45da8631137226ec18b809d1766111411a806100c62c345a681a702ea24ec197841917261a74351869b004a327c62f86570c0a3074342805905be12cc25c81e108f60d5c181849b0932048c2e8836b0aa60eac2c94235976a2ecc22280b1062e32e40b8c49d16110276318809d1a962c3204ecbb70c62393c5c9802501620c44755844108da11e45da89b91376347c5a681a71936390c34e86a30d3606f40dd8c5f183a1a1425984b9020a27146ac849b09320d5c22e86c30d8e1ab433485230a52027415b81710469347e024863088f318c46f38b4d1b062ecc0ba84788ddf1bbc34d4d0d82021ee223cc0b10c62360c5d98d4b161a326c351869b0c0a30746868b93004e0bcc193864d05d6110423c4d0d8c62379c3738b4c889f05ec75244498892113a52ac62f021d18c605886311a1a2c340328b4d1d9e295246ec17311b934360588e2114a9334e1978d491a15072e17881ca9577037c55d4c7b9c76318663d869a8c6331845a68d730c611dd600a8d5111b118c60588bb50eea2edc71d869d18be1dd45db849718c232e42598441088a0b643188bb29973065c028477594aa31845a689cf176613e4318877498c329540b987ab161a02c47528a54986b0c4474e4c1b8a36115a5e0c1a702ad2e7e6d48c610f452e3e15381cc956f13941538cd894bb0ae403946d98db2156c16d4a09864637ea501cec51d91235e46b8d6e86373b24686845b092e0c6c26a48e990d2280c2e6c5cd11d1280e2e388ca91d31744474451f842e147c1b147af836e1ebc3724a0186a214aa3d3c61b0f4d09261ce82489277193417980270a2224ea054c06d01c60d44054827b84f629724edc3ff065a3424502414f87f20e040a746a18d661a8473b49c181b6366a4dac2db00aa13041e349b185b6130c1a38d8c886f0b6416b853b086e115a284c32909de13a42db8508935f0e646d249ab9c4e1b924c7c41900ad25ee0cb805492df06c444749698c4e307437c4963864a009c17581630089257e32981de92b70e541cb830b065216dc2798e85098a13942ce8e0092ab0b5c4a5ccb91c7d250e2098e070d3a327c62f8d20927719346a18f16826732840994937862a3972499c7cd00961d22498c1011ba924b668f84b684f703ec036827b1b6924a60cc8f3e88630c841ac8d651ab1049e0938e4682bb1514218815c894f129c21f49159bc619321efc3e107be0c322cfc59f1d09243e028805501d6019a47dc0191e1523be298855e91d719440ca48b79c66) (q (ReplayFast.packedGroup 6 0xc744e989d90d6a0fbc31089e901921c021f7c589081a0ea41788d30819303fc19089ed061e07dc064838d09b624ac1f781010842219a4ecc2fd03ee07d41f88657096a35040ef85850b1627a415580b101fa0a2a2d3c4f709e213e42d3475381e206ca2d3c6c90b4e02b44c18317007633b43a989888b4f393c3648215042607342d38a108ea712747a145a78a32143c01d8ced0b4e01843b289e7036e27642c487529423274c3b2c1b70eca1b9a4fac2f11a9a12b416b82d9067633d24bbcc370c72003416fc0bb1cad0a2600c83170c1e1a1c34e8d0b05120b7a312c4550c491bf657e86fd15f5258e1cc8f76853f0a7c2df48ab81a634323dec1010f791fd61d388aa8fe30c5c669472788521fba37ec3fd07f22be237cc6fd126911d63fa87f108ea1f122b7c56f047a035c06a8a9e8d070ffc638456f847a2ccc0688ae0886300ac1938f2c853b08e429c41e78f52079c71440cb81962c3c55e80d31755032e0658a9d01aa2cc2065c0d701a22b7a062c29d022a032c06241298ade1bfc0dc8e50813f027c09487ab15e90f863718d091ab10dc61b88d58878304043828ec0808b258c022412982522d2c04f87a8825304a40584193820e0ff41c084308253027c3508edb154502be35b863d025d027e04f8061015e1a6c60e80b1062e0f845a5869d0c4e2bd437c8aa30d0a027c4bb8973117a0d4c1a6812905e60bdc5a38b4f004a2814687809d1b7a2d4a094c0af0d363074058831707c22d2c34e862715ea1be455180df00aa065c45e834d06a630dc4bb8973025202746de839916a6371c24f819282530f845a580af0d360e045cd8479168e127c1e0832716a502be05883e10d9a2d2a04fc09f147a0f845a582d9016202bc5a38311025208f42288b4f0c2e3682094c2cf05b211041f08b4b02522d4c71d8b9d0d36065c78c805501be2a8a094c31107c22d2c72e801f05b20b5c4bb89730d3e1844341809d065204a41868395072e33d439341298a7625dc4b981288d070c4434e82cf07c23ccc5a540af8162027c16c844105ae14ec1a383e1169625dc4b989f5057e08f41a68cf5015e02741fc838114222d4c1938dfd19621a0c2be8dbb002e06d473b8e131d1d28464668eb9032e1a7402a8c9f1de100de01b8e3a93eb02c451e8b4f07c22d2c00c80af013a270e73b88d38d3e184461e40af864a019c0588317147a00641f08b4b013e0b6416b853b068e25dc4b9840b1cba1a7434d890f02220d3464f8c37183a065c551862500b20e1c11e83ab015e395a04fc0b1147a00641f08b4b0816227434f8611013e0bc4393cc3d169d0f8639383e113851c9e1f088d3168d0f864fa8b5307c2027405883ff1bae28f4393823d1a0a110479388cc8e4f02c419a869f0c220afc3938b4e93eb25dc4b98a11168e0c9c5c582d705b20d3c1a48dfd13ea0edc6954b8b94222d1c1788b4f05e628f405883e1013a0c4c03380f300aa065c5c5823d1b320e4c55186d1802a05e43684b8b865e12745c3c69d18be2ef2508c2dd18d6027c469c3e1013a02c40308a1115e90f861f08b5309a30ca45bc43e196f22e1c2108af501622e045a3841f00e6324c34d8685183a13341f080670682271476484d1169e0bdc6c1850711a52e1e07c835119ee2de25c0c32516f30e3407c8d0506a226d41e18f1d083e15d46714b6f820e3daa1f4c31d1ab2164c1aa830b07d1154e012831d0aa52d8e0738b51835e01525a6c3171c351cae02c8c1d0e552cf60838a089623104c5d28e06961b0c5c391c1010e460cba375cde90dd52c2600a86550c82054a582cb0516e605cc53c4b0582ea05e45214aef986e3d82572c24518a6330c72b4abf9832063a55dc10715cd2ace0e2831a8a370d4c16d44398872053228ac51b0a2a0e7a496cc9f18be24b2526c015187d18de24e8637096d10f611e8245153d0c1618c830486cf053428d8515087a3d6a172c10702022b9204ac09100260b9404a8366935b01cc1228aee935303dc3ec472d8642353a368c10b111518de47586d28c4b37746e04171838a22a2056c0ad16dd042647586b68007034c3128101000618dc09740ad815a2e040b8810916f203e41a8838d136904260b883170d9a1a7c30886d1149a00543968b87057e2d8c66f810916091b46366869d186e05c43688197015a2e046a58b051a4e1a845c68da715651cb6366869f0c221c9e00a817911b11b4602a80df156603ac58286a1862e1cb20b8cb8b0e4e2de40b88055019e03dc06f80eb00e62acc582858f070e104c76386d082e31c9c5bc8b8b0d4226b416c89a9170e11140b849ad888205c60cb831702e22e2a4d4c31705ee0bc4526806702122d8a393cb8b015a2e046108e2901f20d44682838d160a065c22083c71936161479b407f850a01fa350c7ab160a1ea45bc877900e63b6c55982451dc61b422c3c4a51c7902b64d68b7916de0c4c3508ab3015a161c52640ad815a352c58246a1815a2c144d68b7916de0fe4189838113522d8c3508d4b149a006403988bd068e397434e869f193e18441d4858f17160afc61e8b868d4302b458280eb0fb22e2c0d089ad16f22dbc18986a101fe0fe46a58a4d0a2623ea350c0eb0fb22e2c24e8d8904860654321cc3b1efd02b64d68b7916de0fe41e58121085602b455983130702037c35080d700e61f645c5849d08f2) (ReplayFast.packedGroup 6 0x163c2208d05131103b671d8982818b260c01d809f058603b44d18983028607dc0fa828b0b0a3c7c3658c411a4e268a059c0c903ee07d40a880b31346260c01d8143018a027c16180ef051616146598f1e81df027c076803a818b03240598983028612bc282846d02a21464287825501de03144c485ad0b1e046a062c98301e600ea059c151019203140a184af0a0a2264059411b83f20b1409a8860816711b40a180ef093a02ca077c1f703ea07943e185ef026a03bc13182650f7d03be0fb81f5107209cc3e040b388da17140fb81f5016603bc42488390f8217942f785eb0be221544288853109615942928df3074e3be2077c0b308da050c01d85c5019204940e7813f01de04a410282950236217c2f28882827f17142c285eb0bb2179c25a871110c6217c365862b1be6340c37c41298166032401d8125039e11b40a184af0b8a07dc0fa80ef027e37cc3748129103e0a2c0d941298b8a032416185e5138e04a40d98828825304a445d864703b504fe2e280c910be1c5409f88810586179437a856b138e220c37f8129048e16d40ed8dcf0ca503be2e285ef0bbe17b4431885b031603bc37a41cf88da171433886730dda1bec6f9818b027f217c2f5813e831717142f785ed058a216c2058266827f171442f87cb110217c413383a710e904960fa883b058604fa059c03b024203240fb81f5055602cc41c8125051604fe4e38215042607d40dc81cf1055049614685c50bd217642f3883d108e210c11782bb0cf603be37f83ff126902ce155846d007604840a185c5044e03bc14682bb0cfe19ec33e865d0dda19b437f86ab1be602cc2c285d90bce12d438a88830d9618ac68189348167050c2e280c9042a084c104821703ee07d414589c7062a04944db826704be1c5c3e68927016638b2092c6810e2e1f344408e2d0bda0e8c43b40ef855611b401d8121019208541098209042e07dc0fa87c101de214c145813f138e26dc18a8124827f0aac0fb803b024211b40778853044e1714212884b027e177c42a83ff13f2316c724413f884a146410985f7189e170a092c1f70e1e0e9c1d28e1081df089c2e285d90bce0ada062c1510b8a03240fb81f513f6062c3648505092e11b406282ab024a04fc09080ef03ca02c4444828b13d217642f384b50d9607ec113827f056f215442888691c9109fe113828d057619fc33d86ed0dfe37cc38a88831e0a24d20fdc1f703ea1c3441c8843108e3c141178e4918b624d20f2c1f703ea079412d878283cb07dc0fa87bf04ae1f02077c5190a1e03b405881f901de16b209fc0c510ce0ac405882b7055603240c5850508da05442e281f703ea03dc14585a10bd2179c4f4840f107a046c43a4125818a0aac0fb81f50b0a079405880f705150316064818b0a0a054409f80c5091617bc42b40c588da02c42e281f505f6171410b81f703ea07ec16185f110ce0b0440d883d04fe1efc09280c50ff10b0610b81f703f60b04413887504fe1f2c09280c50ff90bee41d885f058308a408d413f82a204fc16082c58bde179c43042c182a2062c0648505027e095423685190a1e07dc0fa81350f86218442f85e90b5a216c1df837510b104d612a85c5042608240fb81f50bca17ac2f882c5110a214c422888110ee09846f987cd0dd204d437f83cf0ffd04fe12a821304120b042f785f1058a07dc0fa82fb107220f442182650f7e0dec09f879085f7098c139884b10a21f0409f837b0f250b060fb81f51076098c424418b819227ec0a884fd031627c20fcc1f703ea32940f2c1f703ea097413588388317032427e84890a1e085410982090372073c40c8831097a20bc2378561106505460648519042616f428384af028627ec4c189ff0192085410981b91176073c40c8837188212fc32988350b92076a064c0c9095e050c0f284f5081a005445a898281931b240f280c902a200ec4828c73002e27c400a8179088a07e20a8c0c90412143c0c584fb0aba079428e8519042a019414385a90312115c0a8844503ee07d43ad87690e9a1dfc3be81e904c610843b6415183ea283c4de858b0e921d840a8877e83170794064818b132e24444f88019062e0bec76c418b841208540f280c90316147428782c10b4e11ac31082fb08ae1d02235c1e501920b042d38209042a062c0bd851d0a1e115c23545a78a32143c0fb89830076013c3d680f101b626242d68973124a163c64e42c1858211ce47a8f1513050b0610482150316147428781f703ea0bec22b8c73002e0b047678445187a208c41f884d0c1e18540258c5f0cae1f1c25c81e104c21614155828b01610b06160890488d711143a044218ba201ca0f2c8930e86169c364851d019208541b9846b0a1e08244c189f100c613ec2ae8457088a1dec3a6877d03ca11cc210474386e603243a384af02861d0a3a3c3730e8e018401d874393a6009418e87428e8f1de40db81d5042a084c0e681b30e951d0e4f881b702ea3b5a380cc191d1d1ad60db8e5f1c960772310c2150426082410b84451225169e25784f509b7050c4c144218e8e1d0c2378740881b050c48243ef81e2013a17dc173042a084c104821702ea244a064c5a7019213e417d84f11cb21b2217dc03b11ea005445987f08193169c48284f9130606dc00c80c902e63b5a064c4f9130606dc2d3890509ee27fc27886c905f6))) (q (ReplayFast.packedGroup 6 0x35c1508b708b871714216437b856a03443f142038b862bf408b8aab0b9204045b8880d0f721ea4095878d00ce00fc408408b80da371c06388b9023a0dec045853f040601e22e4cafd022e22ac55545c395fa03dc06f809f022e2aac15a8101101916fe7098b3c8543038c1c9806d0d7222e433a87a91b8a0f141f1813b054115ee66c857b0b7d16f61888e988b6b05d4545426b82e605e45bd4227844e09aa2d6c2c30bf909be0d5826e8b4f0c442fd8d0905c116965cd8bca8b27289453d86a1146d15b60128488842308445d0428185023a5a2b2c6df0161155e07287d88a5b035c0a7422f8a4608bc3758556896315cc29685d684d709ac34043b384d212c207ac0f50765024e19f809284bf0c9c12f455f863a164a28bc3270a2d15760d786bc8a870b3c348454181ae368a28ec10b0051146661b8d368a1f091406045038a9a0874110854b18ed136e2cd83c689b33ae434d8c1d038a39ea258c25704d61f82249cdad195d0a36146869c86cb0d8c4d78364891705ac62184e488d30dd416c4219843216e42344489864234f2239c2f11a9911be57d840b15f111ae2a185411105118624e8648877f0efc15e4421871a0f12206c311059e18e477243fb98ba372a0b5c4e502d613aa1f3c4a509e213921e7c4151ed90ef6159819b1e690ede45d8a268767109477b42eb85ee3aac16b844b08a60d2466e859b07890b9e2a7854d05cd0b561c7839119ea0b541a7830706163374230843f00220baa1d3c4f51c810e8e66e8cb486f7083c105811c85070a0c03d427b86a209ea1bacddd0b0d0cee24e81a109650bee18184b0858b0e042c483fa848f0664123420982e6005410442c181be3b6c5a88066857703940d6805481270f9c04942b78b62229c26c830308b20f5c1aa8f5685270c5c395428d993e19ac71783ac850f07140d08dda84ff009c17a804684e701b435c426f834e027a0c5c33f07ca0e7a0c1cedd1ba902fe05f861a805300a40c58a93033a066c0c18a9e84cf05ec76a402980522a62131c18710c9097e015846705d500a60148a9d04be3c5450a425f862e062c5498029153a05d412f8ed703ba00040128655152e190469f864c84bf062c0db8a92848f06e476642178702351c13783a8805300a454f818b1526360c7848a148413006446c86191865081671d81fb8d3a07e661b88ba816706fc36586d307e202cc34b86590d461bdc0ef85cf1d7100a60148a9703161d94549402985e20b642208029142a393c54c8037154100a617882d905ae062c549817300523b54550402985e2248c48f86f313ea35341938029061a0cec67a839706c5062e0c58a1503f2379c54f41f99532062c50a8317065e1a7462f8063009a1ea454a8a9b03cb12740d18cd68317062c63d8a9883b7006434d81cf983a22820c5ca991542062c0e78a9f035e35ac78a8a9c839f2a6454d83170032005448e89211d86390c19787f102de05dc34e869b18be30dc60e8059052e020c300866f093a06840ca84b50b1e3bfa0c5ca9901f201540cb81af153e127418b8b87065d06261dd83b7077e32ea0c1c9a9152905460d78e288283125c62b413f869e0eca09ac5371c5504a648a834d1e2d049616d83450c49046e19484f3195503b679487948173014477a804e805b023444b8e0f0172274c1678c73042a085c01680631bce0c7402886c9035a02c476d892b1d6603b205cce0f0172065c02a811b0ee2169208dc86706e624141098209042e07dc4958115020203dc055875f016102e670780b901db1d744f440b98172015407b8373120a015410a820903ee02c408d86c9057e06244f8817901da207208dc0b10742146428781f7095e163c2d6889501db091406f892a81730e8470785190a1e084c10b81ad035e16b405c804b0162219c364878701ae163c49581150f7902e628c83a10a1e16b40fb80b10d92163c3b582451db624aa052c1a10c0e25dc301861b0c96016405c8e56811b029404689830076050c6cd84af0ea5029610a8209030611cc4cb80ed014a143c10a82130412085c63981cd005a0bc42318d4d05ae124c2738d6f0b6e157a076c473132e03b417888d481db02340cb88f51306050c4d180ed1b52110416c40ed93061b2c60e89a3062a0064076805a8193037c02a408d8192146428781f703ea26744c1803b00a20154079814101e225cc2d681ab0119032625784da814b029406484af0286067c4d480b0819302940d086c8814b02941918c73002e37b2052c0c9014a046c48d40a5819202944fd803b00ca0a1c4e38143095e146428781f703ea3c545068503142616a42c5874f0ec21dac0f482570e71046e064889313f503be43685cb0b9217442e988e281db06dc0e289a2818b06fc1918ed6814b03144c180c913f602940b681bf06463b5c00c8025120a0dcc4e940c5814a08541048893030502ce18a84970d961a5c7a686d30cb230740df86f7186601740ef8ee105263e141e980210ada1c0a052c0c50166032405289fb02e624140768d8305ee0dcc36489d305b211045cf40ed82ea27c2052c03b0192050c25785070166031428280a5111238a47018142814b050c01d8215042e22bc07680a5077a31cc01682f105b2110420588cc81db22bc05281731215031606489a31306050c25784970a0e031407783f10d4603b2077c4b50966) (q (ReplayFast.packedGroup 6 0x2bdc1678b0115f618b404f4339818600a41e1838706722c1c58f81f381aa163c18b81f2879b102c65f43c3866e030e01480c315ee2bec04f838701aa0e0c056829f0dfa2bf41c5c89d070b1c1434d40c380520e140c080c3160d0e160c08b18853f129414f43838b1a1044763889c86730c4401281991a7a06dc373843d157d0cde72c8b3281870c5c197869d0d36189c60e80c2853f13cc2af420788823aaa0f9c32f0d3a102c77541c99a2600a40e4818116422c1c58c849f0372066c1c3800b1a5d07266898af716062bec167849f1be20e1c66a41c1836e2afc37341778c52348a0b7cb351d0e1e8a0afc3110b9d05662c18250807b30ec7ac403189fa35da006c15903823674006895d12c2020a006c03b007a00c4006815d89f21ea46828e2918d612040f18f53053d003601e803103820564006810f835a046205dc5f7016f005400f82cf017500366ce800d016d02ee34d81f300671a6c08786850a8a2b0a006c4cd001a17dc00a801f059e1a6c0f98032801b003424c8b2e801b254c4ab81ab002a007c18882cf07960a2461b80cd0c72003472b844708860ce405d850a816f13341888945161625040af40858a9a3d4a018c1c1002a056400f8311059e05741d08f27040e38ec5a48d5f116e1a7434d869f02de05dc2a28c1d0d0a184472a8031010a390c6ea854303e617fc0e48337016e0f442b4838a840f259c4b58082838f06b4447415d838200540ac801f06220b3c0d0815d1c762d245ce8d5f116e1a7434d869f0a4e110c0b781770a8a1a143088e5500620214721854303e6072419b8c2482bb36741888b3512ce25ac0af40338342005400f8311059e1a7434d869f0c720334342861107060e142238ac302ba00ca0e0c159005e071c0e08cf30882081c59f8da10c1e19047148197149907060e38015007a056400f81c31c52065c0d684b503822d0a14fc4f9035a070c07c87a91a0a31ac1a881e308a6112c24084e7053e33741e385730bb616a20e0c01f059e0a2424c8c37001a2ce40348e3f092a0654121843d01ce070214fc3c31c3a33dc73e8cdc840f054401e41ed833e17920e3c207002a00f40ac81c71b222cfa0e3c015062206bc0e383a7094a13d414f81ed1cb90a7e27a84a51ada0e9c00a831100762cc44ac8da102f20dd40f6860d11162cbc1e6832c838f0c442f3829705fe25844ae8e5d002a0c44167869d0d36307434283411baa2b0c72a8d5f038e133c0e4808702ee19ac7828620852f3c545a0415f9cba043e00a801f06220b3c34e869b0d3e30743428611068237545618e550066057c14b808702ee1984334862f0d8e1174219866b1cc20e1c087420782b2081c01e41ed803e1a6c34f8d8f0c061844183832909be15cc019816d03d9081e00a861909f217ac18886e30d361a1472a8355183a3ac459c83291baa180c6c780ff040d07b60f685dd053d1866371869b183a357c0b688b708b21862310c661070e295230cc03b0c3237c45a14619835e13fc22882db0a360d346c94617870e0b3c313866b1a461254085855f16710fce6db83f28c07007c60e86851d1e3cc456145fd8c4630022fbc3111cb915ae1c08e7707f20a3201ec03d0ad517be24e81a30965177e03387a8807b177c0ac803d003e361457f8da105fe18345818685113e138c57e45df9396056225dcc6b06a203e468284bb136900f601e856b82b2272c580893d1272020a01ec159007a00542b589cb1b222bfa2b5c4a5062213c422885df0ad611bc72e869d0d36327c34289b106660dfc2c38afc8bbf3c2457d456b8622177a01ec159002a15ac01e82ff0f3a2bfa2f3cb3505fe2cc22b5c4510ad6179c16d8015003e00ec6af86e302e61a7449f846f193e146c1a68d95096a0b6c1a380550992033c7bc45e786222c0c2efc617137515ae59a820915f500f6581803d168112d60cb85e482b3056478a8b1c85a3163c25a8c991e8105662ef8b1f129a252404140cd893a317c3208c37096e03340ac408380320c5c00a8ec30fe20cbc721816f02ee1a7434d8c5f186e307402c8083052e18040d0849d1cae12d4259856b0a4e110c35682d1001a0ce431c45df8bce177c2f5c1af1ad5179e63d8b20826b04d426545e5838a1c0469345df9e122bda2ecc50d073d0ace64a82b31911175e2208cf28b9f0cbc2e5c69d18be07922e4c2450a733b6c014441580da004a0f9c1f30bfd0a161428538879f351416c437b8a76332a16fc0f91c520e4c04540a5832e0c7400f82cf002a02941448c3705be18e2101cb6708260f3c5ad8f111d5a2df41bd81b104050f3e1e7812105e6019a1e7cb6708260e842368121079e2d6c1798a45030e10a4135873e879f2d9c20983111d5a2df44e88203813e035c3508025155638e45bf88bd094a0d1c1698203162202b42c28e7286f72d9c02a86a101be2aaa101c20306f61a7464a4203882a0484067820286f7327c20a8df507560f3c5be8387013e155c555420386f62df41018b7115fa01540cb8b670b8716242e183470b9212d417e8303066232f41d445c98d9e0fc435986a30fca0ea22e1c2db08823cdc64942038b86171471487a914020d441e4828104050dee57e85c50fb20b241bd842b013e0ad42e282a1155603447928c4504a221bc12587ed07221fac10585c71e3a23bc3f4437b813e0ad41bd87e31556) (ReplayFast.packedGroup 6 0x27a2ebcd010d5d15a62c784130ad1172e36685a98d3a1a6c61b8c1d1cae37541218cac8b4f172c703433987d60a8c06186a107860ce45758b830ab3018c76d433981862e6c06186a10ab20ce46ea80ff0092037c2c3c06d191a2df22b5c44b007630bc19484ad190a0dec6dc455980922aba2a1c199036e354a21ec0df1a560fc61a6824919e90fae15180c307d6300c3b28b7300c601440cb81ad175610f476d8ade87d70fc41f544618116015222ec0d101390fc675584410342127425983f10d46326a21ec43d12610fae01289bf17fa3a5434d8c1d126211746ea42a381860fac2308025128e2a245a68a230a8a295c4a384130356170c54683111286291c143849d1516142c27d8a810b6e0a8c703446187d6030c4a38a7887d7030c230894707d6150c14385450186104c18885590356163c2b4c0d7113a2c4434e83471e7624b22afc58f05ae0b641a3844118ea3dd22acc41314b61d940d0849d013e170c28584f900e614e404e454585760394033804e8a8700945a68543050e289a2a1c025169a104c3b281a1093a285c2e1850b09f228a451085398b6e144e36682a385461a6a285c311059e0e0466a8f6487d7030c012859307d62a3c3ee8a49057613fe0f6823c87d713fc52482bb09f208f45cd8a83033e0e646178329092a1b3434d83eb054513fe0ea8067009e393402844fd8826202226fc58f1921132e06f84b580da22e46e2446f868e394a230c0c3128e326c012869b183a36ac4988dd514ee1b5c50f445d8dae2b820fdc4ab03630b6c28d8c66826b06c46f381350362030c209831108ba0be4703869d193e0b5c1a38e53128e07ea22ec1af0622030c27f845100aa0b6c26580cf068e11ba0fdc2c1144504d60d88de70362030c09a841903f60cd209ac1af018600ec27f8947121a11446ae813505b50ede1948575096907ee34d8c1d12620b0456f41b183f60edc0d88d83018611845cd86a108b9118606183110dde381a0d8c0c308260c440d882f909be0b5c70383470d3a1a7c64f861113520eac06b809f1376295a0d8c0c30826129418884f11c0e1a7464f84511ad61f5c4d882db036216141bf8381068e161c58880d701390ede0fd80c3076e10646c18b9b17f6369c56f851312610ede06183b7128e290a1dbc799018507ee06181fb0622030c1db8d831c0e1a6c60e84611be22e12230c3111c0e1a7461b841311761a9431e869d193e360c11a8aed0aae2eec06b8ebf01fe25d468a88bc876f030c1888e070d3a30dc1db8947151622ec52343b781860c44703869b183a0edc4a38df114950ede06183111c0e1a7461b8c9f08c2114416d83470582104c72983b683f713f46c18c0516e607ec64d44fd9352106427e8a43002a198a27ec41906220cb434e86a30d3e30dc32b861109fa26ec1588f1b14f9111e2238bfe89fb22ec5d744e38562297226fc37f0702161c5bd84611501133e53c8b0516e62eac00a89bb034a183c32085d702ad12d61948e6f18720c32237c5851621118658a8d49137511765bd8da71559114e06b80d314310a766e6829d1991111e07f810118262b8a1f9c30b07e631a21f5c5b7085e0faa221c1a708c110f6577861a881b067c69342a398821a140c88f311389057e0db8300818700343d4800d062e01440cb80c31ae606b40af8b19163e111c583415f801a030c151840d087a3b6c0af443d9db601440d68b0b032e00a41228e5718761a8c371440d80a206b46b9804f019e3b6c11e8b33062e00a421e83870d9a0e0c34e8b4509f6185a151c025001a030c6b98051035a065c18b840d08860a8c223ceb70a71110e25a8b42881b2cd41438b32866f090c6e3415f80520e1c206400d82be018c19b800d00760576635815d05f100360af8063001a28e4006815f00c6228c516433782be043c0af8063001a28c45158337146e0c5c2e7433782be018c0068a31145a0b3c18b88f1007606bc02a80cf066e28e427a8d6d06ea15ac5194337804a38e451a845105b637c420583470bf9057e01d80670186057c57b893f066e25bc4478b01032e0a1c24e8b0309322bf44aa82f71c162bfa19bc15f15ee030c04f844316020c440d1849d11462c0c371869d066e317c73580ac888700940cf85e51606227c2234337859e1a7434d8639183a1a146ea8d5901fe0f4433c8afc82bf030c0af896f111e065c22183370eca00940db86e70c36187461b86890322138c24a8e3f167110ce7a786e6866f00943b285e516850a8e2f28b1282bf030c0c082a3160e110c0cd81b7113e2c6c0af8301848a2afc2bc42a3830210ca0afc2df0051030e061815f15ee26a45808afb054600a424e8311059e1b8c731869b15fa30741cc8c2b1ba90a8e4d48b0115f60c4416783870c721a7423785fa82bf030c4d4815e82df0c04322415f88860f0c19b40c382de2bec04f80c305462c040af8af6888f126457e42a395ee009422384a51b4e1bf43ac85fb0b4e03fc34d8459183a0d046e48975036a0a8c71a444795ee0c44223846f0659111e5818ecb15ed05be0b78e59062e1e6c58f44439cb22c7a0b7c0c302de369c0c08b0716362c6473b869d0d3630dc60e80df00da06dc0cd8e7b01fe15640c7416f82de0f0c219cb21160e38ec34e8c371e550f0e3738339983a072634d86cc82df344c0b78b18818700a40e480c30672))))) (q (q (q (ReplayFast.packedGroup 6 0x21c01982dd030e2c1467980bb01d6019c0aac87100a102ee01982dd19e6021c5828187016f015425e82f910c90296043803305ba04d47078b73014a396460140a585ba04d470780331a9626a42674087810e02ec05b831105ba05540528d4b0376030a052c08700c6013401280bb1c7202dc18882dd047a352c0278edb0186033c70389bf05261a8434d8ae701fe2bc460e868506520d046ac81b506aa0fcc1948291061a029457941bd85b606c41a384ab07560dfc1864155804a0b746a580c3137e0a4c35083111c0e1a6c60e81550377104c756415581fe055406f83ca82ab0d040db8587155d021e04380bb016e0094019831105ba383c06184131c0e26fc14986a1128e1a7407f8cf30882055406f80f714320ce42c9415588263ab42c98c8f1505021e05b831105ba021c07580df01ee030c2098e070d42251c34e8a190b26327c62f8222810f00cc0c380bb016e0c4416e808719e601542208197065e1a7434f8c5f0c2236846118a48810f02ec05b803305ba1b8c0ba83e11d021a74351869b0a8e06f40dd86410cae181460e8dd5010e33cc02a8441032e055423d81e103de14941148601188e07fc113825504d20b3449940bb85ba04d46a582dd026a383c16e8135016e00cc075812105ba06045238b8319e601542208197173a02ea05bc033016e072401280b71c7226a418882dd1bce352c06184131c0e26fc14986a10d461a6c07f86a9183a1a141a089c5036a1164373809f05ca035c252820306520a7c2778287015a16bc2ea42039a96080c55580df0e4d07260128e39095e050c16e81c916a235cc70780df001a26fc35089471442289c476837519e507260c080251c7212bc0a1831105ba0cbc78a869b149623e460e8cf3094a37541ba81c9148a12f4083805501d6030a0e4c69b0d3e30746c786111baa0c1c6d080ff12ea29140858a16816f12bc0a1802500660b7409a812101d6352c7078055032e0724523899b19e617942208b85016e1dd41ba8e7704d5072601283b703923c242f28a8a876f0c44208863083933c243738a8d183a0a7c34d8e771501058614f83570b5502961bf838280670b7423681351a960b7423681351c1e0f0c4d4803309e212941db80a502860b74236813501d611443eb851b03a6058436684a50d3a1a6c64f8c1d1b1e375418380ff1a0e35ec20589b082c3072401984a509e21f5c22882db135202940a182dd08da04d40758c1d0c06363c6ea854b0ae612c427080ff02c10f0e1db80a509ce0f0c52444e780660b7423681350242133423680ba891f03541e643b7814a050c01983b7094a13c44d4848f08a21f5c28d81d3093229da247c2dd08da04d401980a50286123c30689a9006613c425280a5028611443eb851b03a626ec24c8b70891f03ac4d484f1094a30743428dd50682271407f81b508b2114416d87d709ce15cc258854b02c306c46b0848f094e16e42ee85db02c23d9a1dbc0a514f63c245ba42898fae146c0e9c32906ae0edc2d5845f1a21029616e846d026a352c16e846d026a383c16e846d026a00cc1448e5906220b3c05286cd0932127434e8a4514a2044450b40a581d6074c02a8311059e1b3424c869d0d3618e460e80a506fe37546e98aaa83a71b340758055032e1a7434d8c5f183a1a146ea89c501fe116436a80ad0b12074a1cbc34711790a261448e5914850a2601282dd08da04d418882cf1cb212645b8811115520054151828886af0ca41ab4275872e0c32019c03305ba11b4707813480670b7423681350066228c0758d9b04e900ce16e846d026a03ac02a81970f560194019455f8c8622ea13aca4b078629f2019c1210066007c2f2403384ea3c245bb80330d99138e6438c9a895b13ec60a43cb8dce2aba1abc397095a0c32111c22305f71f6c7ba42e59562304c5bf42238b1e0bec26f41158446087408a8c84826b04d406184e306ae2e6c64d89470d3630744988dd507960b7c66282e487970b7c51043578186157c71f8495079613341d08311059e326c34e869b18be30dc3358c1d0d0a24c46ac89c506ae068472b85710d261b1471184b28abf0ca42af8e3f092a227c01d80b90ad6255417b8543170515ae4cf85438a861b9a2afc1c716f102e603380b88ab31a7462f8539892a03e471483511a0a3dbc0cb8d568a27189c61b80c08a170ca41c68c831c7e03e465b8e1c89ef12946bb44e3826a228c271426f832e223c13744e38186251c2718a01198a2c3457644e399361a6c60e89311402289a1f5c025137e2a0c20c838d0eb203fc080897514490e9607c835113690a1e27180ad056a027a09ac135050d0ce60d5858f01ae24b2151c1a112ed0a1e18880c305460fac19c83a509ee13f40d0849d0a160a1c15d80e516f616a47494287862206842b4849d0a16104c2e18287013e027403985b709f6144a143c2870ab22e1227bc0c30d420c4427e8aad00c601342d38abc874b030c15183eb067214e40618eab05ee0b5c27e841300760a1c0d0849d0abe170c28585e70576039405685cb074a264c1f843a589ee1274220802508260c4416783990ad616dc07f8dd51aaa186c30f81b518be18e465084e7096e0e940988d1d0b0a0aac2fa45cb893a142c2e58b7e8a73012427e86a108260a1c0d0849d1562170c28580ad155613dc29c455f893a068c2af45e78092) (q (ReplayFast.packedGroup 6 0xf5c06b81bb16b10f5e3f7803f00820b4c68b8079047611d21b3c09f02ea066a1acc0d10e0a3c4a16ec013073e0cfc218428982ea08fe0e08334843706dc4d9418584be197c4dc8185041e0d8a106c1751cee07063518657033706646b8404385e6010c68d825f047d05de06a80ba82c31a7464f83c2826f0ca425284f30846086a065c4a50652256c186401f803e06bc09b8e29019504de2f5801e826b10246cb40d9863a0094254401f801a129409a80cb09e226a406c808d130e007c5b3832906ae0c341ca8136803f00341b380d91482007c09a80cb09e205dc252831907020ccc1fb8359174e1a2c34780ff0d76188c1eb8d790b5e2a9c2a9830712e9036609a836701b212944d480cb06520c341ca84f11cde0d5c16e88d5026f314414440d986ce036416089a906ce058206cc00d026a26a40588367019613c416e84a50f56066c0b080d90486070206cc06d01d637246e38137060e0e741cd8e7111aa036429f820d0a42117c2424161801a02c40b0850886cf0d9c09ac00d094a04d471f8b670a1e133c52080151a6a04e457c450f801a04d42528e3f16ce00945538d790c36187431386890a1e0ccc520450f99da2be44b78c53016104d609a8da702720b7a267c9c105bd04d609a85df094a04d471f800d099e14267848a6e899f04d40068161042202c20b0c16107b306640af4161801a058209ac00d19da25bc058813509ce375430f86bb0336150c0db830306020f640144135801a25bc05884a51c7e33b45698b25034a04d426744e7820e14720e4c0250391122e164873c853f0a7c16d40d980da036468b4177801a2d94006817706cf360c065429f8aea38920bbcf0914d905867848a1c8197032c006817706ce2d944d481af1aea02c46b683a716460b0429a816115a2133c5f1861b0c4e314a0e4cf4f1af105de065800d06ce379c5b240cb86ce00b4012831d001a0b7414f84e709ea13dc245817715aa2fb44d48d75021602c4065850882ef35d40e4831d001a05dc51786d1005105de012831d001a36ac083861d0c22368450e89a901a6239c0bb4509848a05da0e4c31d001a29bc56981c91649122e679844d094a0ca4737848b0b76389417c82d689ef35d416044e785ba0a7c6798367005a0c74006898714820f2c00a88d911160dd430680ff16ce30743cb810b15f22a9c6f28d28853f379c1b3802d001a261c5b484e71352352c1ba8af9053e0b6c2ad840f015a0fac164842f1189139e1b3800d16ce352c271cb9b15f1138606a8245021605da267c025001a36ac4988ad2895304040bb43d1894a358c26284c909e60f421b3c00d06ce2f94012831d135202c40cd81751e121ebc53682b1091b352c5914367891a003418e8025135202c4784836714e1085e1fb82168933084403389d086cf069437281b70c36187c61b8ca1031e091456a8da713822fb4593810707fa3afa1a1c1b703323b5a009c39f06ce0d0c009406f80de01b41cf448d833205d4012831d1db112165c784e88437046c2db816b0435111e02587c487db15d42ec85aa8437196c0e683ed04363152208cde506190fce4d5809e87d70fcc05843cb87960fac53843f3850e2cb457c43eb879605d452043e185b6130c29b83d18aea16aa099c1330c250f2e0b9817916d10f1627984f687870fe47a843b7870e3cf213ac4a904e90eae222869d18be0cea05fc0bf1ba90e16220848c83f307e430d43558b3a130a08dc4a502350d062cb83c486230e041fc8ec71ced0bfe06d8f0c85cb12740d08c16852726844d280828523252c2cc426983360302114c69b1925089e20980c2842303c43ec418180c201441f781b281770e1473b408782e62ab2006c2dd001a021c09c80c30cea03fc18884190ead021e10880870302126405d41819842003205dc181001a339c05d82111322263404141358c36189c61b80c08177084405d8087801a341422082dd1c52065c04381348177060405d800d19ce2abc610848516f90846108800d1a0a110471481971745084616e82110186060405d800d0f52089c0318b0d155d089e05d83eb001908460c0800d19da339c50b8c21090a29120ffc1971cad0306080824501a2030205dc00d095e050c05d8181040607fc6ce8182840703e45a8899b097507fe00681ef895e050c07c896f0f5231ac1a88d05097600fc1088080830703e45a888f9097502ee6c2800c814b138c75a4087803e30f43078641149900ce0d381a50479003605d80a5010e00cc16e800d0dc6060c34e8c5f1c1e030c08081ef01be03dc55c84450bdd07be02a8e89032e33cc2208c22801b02ec00680a5010e00cc16e8e0f018607bc02a8e89032e33cc53d844103f705e43ba41ef819e037c07b8ae1047a0404498861b0c3a189c61b86111b4229ec0318051032e143a05dc08705ba02ec07580df018606045868aa88177021c052800d004a00cc18882cf00aa065c0c0808d16ea262c37181831c862acc24e83e10b7a1a740da8b770cd6116462f83d109662dc4220850906ae07ea006c0a5010e00cc16e80bb16a235cc6f38e0f01be0034257814306220b746798723143e0bfc50f8ae3125e00541ba817916aa2b720e4c015020205e444540bb810e029405d82dd1a96030c01283111c7226fc1978e810d3630746ea8931088e06dc5b88da7155106ee0ba8eb48177) (ReplayFast.packedGroup 6 0x3541ba82db0d420e0c061813714d5006e00f80c1094a298c00d8a3f041a299427884510fae0b6c2c2834702c1006e53181af074e35d4064811709ce286c527819f10de1d8a009c00f095e050c00f8053005605ac257814300a600ac2528329061a0e541bf83571b4e003c00f801309e239bc62884c303a6167404a8f0900362a9204acf09013d004e257814300a600ac2528329061a0e541ab8da7002a003c060801f012a03bc45689dd002503be257814312fe004e6f183d1032e09447848012812b2e54456809e80571294194830d06ae13d40d78e6f0055014e00780c1003e0254029816902d613c400f84a508a21f5c16d8585068e03bc0b0c1611ced05a60b4816b9e122d620b4c16b062e05a400c89c309c22b2a0b5c317002a0d940cb8cf3088205a400c89c316ba05cc31f86e482d30c5c5ad826b00320d0a077cf0916b5014e00f800f062e03bc5e780530bd62f42029c01502f2222c5aa810b0186014c56340ef835e0e9c2c2801f001e02540af80ef1c1e030a077c31701ae104c0778e171591057e0d780c881df15dc30540959722027400c89c3172a17ac1b3809e80272d64552824501aa061c5ae81790f821cec025881c801f057c00780130182369c07783571b320dfc19384af02861294281815906ea0f440cb8095160a294c50f8a43036e0914702819a812b0f440cb82db068e12942818187095e050c04a816b031605d40b482b309e6123c514418b891e288a04ac09f012a321c366401d89e600720b5c2db068e290c50b80d5081609140de8c0111d61acc17e8e6882bf0304009829d01de061c0078d99064e056409e815f034a01cc0ba816909e629fc1f684271096208443b873f04ca111a0b4c745104a213c02587c904c2096c132884110ba21fc11b828482bf290c50b8177148904f604e809f14320fcc18b810b0237066410d40ef9b320c9c2528cfb09e205a2065c1d906a902561f9819a810f019c21486830ee501ce540815f1445003e6cc8013053a003c1ca835706fe0c9c25781430182129448781970a0605646f182bf05b606c428d8187068e119421f84a709e612fc008814b0db224641f283dd09de06d40e6820b053623240398b0502f2021c24783f280e701f407780eb00e602b43e181dd07662c2203ec06705921cec3a4873d0e7e174c12e80728057032c208401d864e12947378d99072a0d5c08d85b709ca05ac23281cd0a420a6c2ce85f50a5e130a00dc0ad01aa0e0a007c02b09e60afc36c8bf3084e0c9c6cc829d07da03040098187095e050c25285030036003c00b801d02b201f47518c3c80fb061c04a818b1609007628a857d0af60e7c71281b10416143425e88c900a2015403e813d00cd006e19383ed099a0b742b1857d0b060cd434d869f183a18441778179187a3784425887910ee21d4235801b003a08cc0f882950b8e16ca177c09502e6117c1354095909621e443b88750b8e26b2015c327094a39bc0608013057e061c6cc829d0a2a12bc0a1829f08aa0c9c7378515012a00ac24282e305ae38942be857509d60734105829b0ac217d42138bf306e5025619382dd0afa15d4272816b09d610ec0e6809504160a6c640856105a617d421385cd015a05cc1b7418b810e0fcc06a82ee80df15d41f6839f00de167419e8a8682d3118c0c5816909090dce2e680ad02e621ca16ec32705b90bbe0b98b0504d60fcc1b980ac83170c9c23183e705de15f40c54411898a312c263429d80260a74257814303b10d96028805501b6019a0eccd99064e129406f88bd01920d4c28184bd184e07642328011094d07661cd839d073206c4037891902fe07641b24355864e12947378d9908220f8421f8354853b0c9c2528e6f1b320e6c00984af02860a74218846508d110c61938485043e0d94218429d864e12947378d99002612bc0a184c3087e0a74613443f864e119421f814b09090a7629b829c88d3309c29e853b1991004e060846916a2037c6cc84af02860c9c25284f51cde06bc2638575098a14d42d580cb073e0cfc218833d16a2033c2c2837f1aea0b5c009801705c613a427281b50b5e0c5c747861b0c3e327c35d84a9143e29dc341810b07b512a61d6847588263c8a234cd99095e050c19384a509ea39bc0d784c70aea131429a85ab019611a41cf833f08620cf400a8d7505ae004c171842909d213940da84b106da318a234c4a51cde12bc0a18410853f0a7c261435588220d54613445f91222ab21b9c58d06210d9e18b85288087393c0214185820222ac0258804818303041b98184847f18d43198627183a399a0c2c185064e0bcc1738468830b129467c8de71c9e009c78b82f3067a061464041d9841e345a060cd83135203020ddc175083208fa060cde71a96007c1eb81bb01622d5c5e48b17056205d40db81d90caa194c3138c37183a03040c78191158a090c17e805d01fe37220ddc01f1bce0f5c0dd8d4b01860d9c5ae8b9515960ac406881b7131d0d9e22f889f083211d40ba83350d46195c75a836688eb027c5ad83591549117e204817508be2e443508ab488bf0c5c75a86550cae189c61b86a31c0e0304563440996b21a8455243d7833e066404f41bb9a96379c0dd40a582ea02920ddc0c3094a30bc00f8edb0542037c45e806d08520d1c0dd8bd1172a14b45eb41bb929e0cd4351865706ce))) (q (ReplayFast.packedGroup 6 0x8dc5d0414b837a10a40a583f702ea21ca0fac2f3119d078620183f7164506f65938b9b179105b62868c1a82972f145cd8b22826700cc099814b05e20b5c0c5816c812b109404a834119e905b617882d908821cb453a81a70379055e1c083f70b1e0ea20a5c13300661cb43b28a5e826700cc17b816d03c204cc0a583a107ee3a6a0a5c14b1c9e07841908cff08522c8c5f48403020e069c24b81bf102a055c15288a882db352c17b82d700663c1c662842902460fdc390838105b211041908d8082d7065c0d4888f0161048e214812282af06fc17b827f02da077406286550ca60004320869702ae0e1426a413385ee04cc4dc8f170cbe3d5c23f8eaa82670904755412396462f1420188da806704cc0b5803302462dec78a8a448247352c0068b5b1bae00345ad82f3024505ae0b581f51e122a0a0b5cd4b02d507de0808e8a82d704cc01981f518122ce40b5844f150505ae09981f5001a2f641798b390832233c6eb8428806704cc0b58b7d006600345ad82f105b2110416b818b16fe38ec24b869d18be03ac4bd84b282d707dc099800d03ea05aa0fec88901ea0b0c2a4809483ef00cc09981f517fa00345ec81e106ce2a0a0f0c0610295062e1788463064e235c2394033826600cc0c5800d19fe2d6a0c5cafd16e2062c52280671c323b6c555418b801a2d6c17a812380563a6a019c133031607840fa85df1c9e0c5c60681bf1672048c04e803305623b9c08082df15cd048e4478197181a06fc07e81d111762ec43ea8c410246257a0face5902650786099800d1cb22f620c5c13303a604cc0c582f508521a0c46741d380ce007e214801e8317030c0068bcf09fa2f620b5ccff17b1052e7558e4f02d504ce0c58bef0266052c67681d314dd052e5f78b6703c22fc4662814a83c32d9c0f085de8267062c5f781331a9629bc7848b6683cb0edc1b483ae83a72d9c0d381730eca3b545e381d317e104ce5b381e503ea02745378be3164a2d9c15880d7002a05cc09988d883eb2d9c0f281f180ce1de20f2c1a71d5611040f081bd17e107867278765178d074e4f789ed08c60c9c0e941d988c6074e4fa82f104be12120e6c0f31a5506f66d486cb188222ea0cdc2b1035207943698659194d062e5f78b6717da06260ba80c1888a03020bfc64d02d7011478b40cb8d461a6c36d8695019505a60e881b71149057e164828711850556189832d02a71a6c60e879682a3003451f414b841229ba09fc49f11761b7426b413d860e2ada06cc0d301b104de0b985b48207174411740538b8a014a077c54f06f5032e18f82b68183067435a40b7834218da04ac2f105a90116169804481270684572407d844208740e6808480e702740a780b080df030c58b4053883a1b042028b2e80571bf42038f02803f1a0c3bb40138f021edc1bc87ba802309c413688b0801f26a400f8011001e004c0298b568027003c058801f0022067c009889f178e12840d783a716c6139c4378ac5022e1d8a009c9a9003e004400780c114be00ac00940538022003c00f80c11e12297a015c1af01920044007801f158a02c40cf824513a606bc1d3802b1aea21bc5e3811709ce200a009cf0916ad004600884a5064e004c281801d820612ea009c1d5005a014a008c2bf1352003c060801114da3664058801d030e0f2c0378a1d01aa02c44878159198e004a037c00f018201f400ec00f016203040088909120a36640d78d6d005635d46f28a6f02b2045c2738cc70ecd00464d4801080271cec02587c08023024c00780c100260f2c0c3806f06ae3664060890f02b212941938503032e005400780b100e600741ba809507c206c407584bf08ca129c46c80110296183c48c864107ca054c27781fd0766073414d87c280df024c0608013001e0f2c0c38d990a2a03044878159064e065c00a800f016202dc075806f11b2183c30a86410cae1dd40a98441076639d42138bf303c21f145b280d5154d02de00780c1121e01cc2528503032e005404a88d909e6183c14f86411a7d025603383eb0915024e00780c1002601f61e5818701820d940cb8d990732003c05880cb03ea07dc1098215005a06dc63989ed039a005c19087af105a095c41540739e1200b2009c9a9002a07540168327035e0e9c2ba84f51b32003c25280b10056057c1cf833f067a01446ba82d705ba045c171842909ca12c4009832109ce0db4632401388522f8c5698b25033e103c0c2400f801e36144d48013001e12bc0a180c1003e01cc48084ba80e7030400f800f002605440c3889f00e601f40bc8cf302aa019c07980b680fb2e545eb8acb07b22d72039c2a1001d004e007889f095e050c25283271b320e3c03984f1002639bc22483c480e726a404a84a5001e120c06084af0286014c0498187113e04f40d2807302ea01f204ac00f0182024c25781430305024e4d480c1095e050c0078053030e02540bc807d9b3212940078483018212bc0a1805302b20c9c281838f0722227c6f182db078a0d3c0c4813f076a337403e84c308ca129c008891902fe024c1b184dd0292083c16384ee812b003c78484af0286080a029cd99064e227c25284f5035e0e9c737859f0b46119455b401b8b060932007c9a9001d004e19384a509e2118c55b400f801e12bc0a180c1003e12940098a611202293c00d83291b4e00ac1868a1b06fe) (q (ReplayFast.packedGroup 6 0x3972050c05916022dd45b58407133e00b40508b5f004e0bcc78b864d068e14ec2888203155e034c38286af1ca502860068b6a80b301646768a4916d60ffc70a80ff021619d4557405996d60c4c5ba83f91a96292400c86cd0d363074075889100b2015455780ff1b9206cc13c8f69002a3a8203dc00d1bae2d7a030c0e301810176030801f0066017403d85df1bae003404c8cc516b902661ff83131d5901ee57c840309c62d5c6eb8a4100ce026c02780cf01ce0f04553405d80c2007c019807b001a00ac04c8afb085201740fa8b58813301ec0308033013210a40e982f3026502661c08099018501ee030801f006626144c08af916ca0ff40118107016201ec5ab84290142045c40a40a18a8a24ec0d08e4f17622db203dc2cf00f502661898cdb137e1a74004863880bb101c08f402386420ff41c08ce100461abc24b84788047041c1c08ce101ae1abc35b8c1d0d2a11e431e8dab020a01741ed849b0262008c7288299055d01ee083831907021e7c6ea4061803e00b40568033029201ec04c806100ea1094079831307fe0cb434e8c5f00aa065c1a8820e80eb31ec5bb406180c2026419380a1084a01f40e682c30b4219dc0b580dd0bf20d3c03a83a281430c9c189898b07fe0064196869b183a224447d805b155203fc0da80db00da25d46e4830b073613a42758cfd08ca119c10c88e5192e14fa04cc061037a290c21281bd07fe0c4c196869d18be07340fe818080c301840a88313001a2d641ff832d0d3630744488a0115490186189806119da27041f78b591552027c1678efc80f700cc00f80ad0292055c08683f907020c4c090807b05e20b6416b8441068e062c0b0858f013e03c4161805503a212740cb88cd1342269472e80150d3619943ba8e9f0e321c6c04c815a80f7052473b869d186e01ec050858f013e03c402a8197139e029e6938b84814339dc34e8c5f193e0fe41c083ad02c2033c1a3805505b6065c674407b8292055c4e783271cee1a6c60e869d193e06f4189802d08be266c1b280db003223ec02d80ff036a25d46e4830b00f613a427580a1014e11942338219044904360de88f311ee0fe41c0831302420764525812713b63ae400487070d36051c09d8145183a1c74385870900b60434116828e83b306f473b869d03b20bc40c582d683b3317c0c0c2e5148d055e0a481810626397434d8c1d0d3a30dc006802f112223ec55280ff1b920d9412181fe80f701b403d8f69068e09e40ab809e830305240068d4b147d05260a48a410c12065c1908019093a37b45b681d916ae06041828b6483b3261c016832703b229045b483cb037711143ba4181839228045534155802a222a0a4c06119da2d941f789c10086027c5538b57059e0c64759411f82aa290a07ac54d05d901d633b853101ea0e4416185a1084a03cc2dc8253051601d411d81490ac2047c73f821f0cb5049e39089da812b101c04a411d88060c841c480d10239048e0e4806e823b08fc74540c19a0e22e4035811c812b16fc19a40358642041c5dc87a6803f03041068035012a007c0068103808233145ee404199da06ec061401f812a00d410686c90066030408180c3001a2f4c4f1801f17ba0bdc75582d7068e053c06b80d3047a0fc4566401f818608bc0ba8429003e21cc02081228207060404ac035041a03040068f0914cd021e0068bd2806b083401980c1006a010c0308dd705e608bc74d4035841a1b240608033010e00d417882d704260bc416c82d7069203cc0818917012a2a42081c18b05e20ffc4678335084a1a6c60e8232806b021c10680c10066177c1ff80351522109410e4035866a1a7c30886a30c0a0d440c38215043a00d42128237181d021e10680c10066049c178808705e20b5c0c5824d07fe0d1c0a78e77019e1a7434d869f00aa013c64f8c37183a1a9c0cb8241068e0f0c0c582f108da08cc38f88cf1cca04ec0a385671026230410b810311a20df42f083d4849b29ec1048c068483349c54742339a5a3042093c20d00660304093842907fe08760c3821510e5049e060820d00660ffc1198187042a087443981450276051c3ca87fb10ba049c60183671511049e38983ff066a1a8c302869d193e08dc1a382d310f609040938a7a84830ffc19a869f0c222372093ce6502c2085c2b385270b22049a11bc2db10d611041bc847a84670854131422f87f2101c599421d830e1d1410ac17302ea2a22109c067009e0eec79c420f85b633ac1e4420d818200cc1ff8808841705d42228bc083c327d428b413387fe233a060c0330182078459481330b4a2ca449d8e4f17ee07e459e420381be309c23041e19a9604ce0608f0914e503b60db8442818303b4099803303c20f2c06041e18e5a29c20dec061008503b66a580ec82d710942d085ac81db00cc09980ed037a177c2148b2307ee05aa0dec1bd0f5203b403341bd806604cc0768429080605ae0c383cb10e5048e2148403119d03b6099893b01d9010e78b864d00860112076c133006603b4219806e81db03b478383510852048c201872107020c840c98bc9088a36020a5c1071b7d03b607687a9085207843bb40ed85ae0b6c2208041037a052c0b58203009603b403781c9140a00a4343839318be09da076c2d7007e010407682da84073b7c2738117100d03b60ba8825009603b4040885d04fa) (ReplayFast.packedGroup 6 0x4960808f2f08ba04ba04cca35013228ca08fc101176100de0168065019603340e38ce7170238a46828a010306065c2208037023e2a3c11e8a83144a0714180411f940206d452d8a8506b2289a01bca39006e28da066c0cd062e003c53d810914f2383c7b98a30819b29f47078a310832043c529890d019a29ec5a881250582033c53b838b143d03360d588cd0882111416c82f114f1032e0668e0f019503360ab8065005a03340a4800f038e08f46738109064e072c6828e2916f211040cb8015023e0c5c0a9816b02f20604445416b95d6026c06881a082a7054c3ba4149801e04246018019062e30f43068c1d1c1e2ccc6ec8ae10576072a066c02d02d6071c6738109064e13343d481cb1a0a38a45bc8441032e07ac0f1801519ca3c5400a8149166e033430d807282ef382428c861a82d7383c0848015139e05aa0abc06502ae05dc67380ca836b34147148441032e00da0abc06502ad06860808daf1bb1055e0168157034206d400c81c701f228045a8823d170207b45788c0d01a233020dac019038e339c07c8b5109fe2d0a0d0c1b50342281c6038b51019e33045ff8125821e04920d0c1b5002a06820dac10f1c1e2ccc4ac82c116a2049401480cf0d060e2c59741a181363af20abc15719fe38846738d051c5211040cb8037052d055e7078e2102ad06060808aba826704cc306417d862a3d220bbc00d18f62f520b5cce5166103d62a780f482af31ec59a411f87fe106459c407389ce23ea032c06500e6047c18b800f149200b40068a3f01de054652383ab065d047e03280731496047c50b838702a206f45244151942e0c5424c817d013d047e52581b5148a0d940068a3f135e12540cb8a4b038a00f40c8407380e6019408f800f001a2d7c041c97912fa020a08fc07300ca003408f8b6081770e1c0d180ba814f035c06a802880e70194039802d01de029c093cf151332265404140a78032003c0a88b8280e70194053806700e61a8476d8156814f01940538317024e26844d280831711049e0ed832e814f084404f80a702ae0e1c06a8177024e0c9413a8383015a108c12880eb048a102c3ef415798f62ac2053c2bf06ca065c0538111024f31ec5bf40a79cee006434e8c371386029a039cc7b16050196039812700ca00340ab8a1b02d6293c4f2818082d70c5c007825914cd055e0078a6711fe23f417f85450186293c0ab8a6302c30e6419484ca82af035c0ab802280cb00340b58a69143605840328227034105866b9805114ce065c0d681c502c106860d08a671d721a8434e80c3193e27941db8a4e834335d40c0c6a1018505ae0068a6905fe030c2a28a4f02d6307a093c073005a049c08783171c1e102c0c0800f0342383c0c081cb864e037c76d88bd099601541a9830b073207ac0f18e6f09d211941014181862e06040e58a5b13ca151451c86a1144d072e0e585a71471072e17f8259144d06065478d7514721a841608a26824f043c18a802d0302049c707840b034306840e683310d3a327c62f81ca839b28ac3508a188397088c0e541a1946e1a845124127805a060409383250289049e0938e0f08ea0c541d083310d3a1a6c64f81a108a615bc51581cb876e00a20d0c4751af60e841d685930b1e3e1451589bf0139049e17f847507420bfc06f8edb08520154045819703d60dfc0938a37086a2a0a0c0c3a11aea060427b812511e21a84476418196a2033c0d78d75062a0e8427b8d7b034238c4214818108ea0c541988721051906f62058eb913b61a6c00481ce836b0c5473b869b183a07147778cf083430c5450c8a2b046a307a0c0c5011cba28a411a8a3a82fb08ac366416b97861032039c11f00e504960d7832504ea04941a9834d1b2a378c26484c50a0235820b0cdc31946125c2598f7d1f01056e76d8acc82af1624188415382f22cfa0a3c575077e0b3416d4109828e0c9c17882e70211051e27c832905e211cc23182e706be0d744fa84e5054e16ec0be8cf50921042627c82f103960782065ce21018502ee08484de80e7383c0168073070e051c35080c302a62d0c4b681af00aa033c1e680bb068e2cec16d83450195054e00c80c3001e03bc59f815191a61b320a3c073070e00b470c8147021e07cc58941479c32030c077840b0d9a1a7464f83b71e2a043c5874073805a01cc0a382bb001a0544061801902a60b045f04153801e08f44f180d7117a0d1c1a9834d1bbe36f45ec4151803238840a882c11685054615d800f12ca22f41a9834d01de36f459f89c3167103be17882d908960b5c239818b06ae03ba039c073028f38840144073862e01ca0a2c399099501ce2e782bb093a00b40648197002a273c03980cf009e078c0f58149028e051404e41499392030c5898cd1161d01ce0648197028e0aec1cb8072828f12741cc8e5d0d3a30dc19b819480170e1c24f84ed033e30ec0058666828b39744b88f830d3904261228108826730744b4410d821a3aea08fcc61126d04360da84ac820b221c3e8804b0ea1039e79081bf0da6196466640dd81ae0ff408384931679036e243864c81970c9431240c185a232641818ec7065502860df80ca80f7163c167838714a2199434386af03c9017e0068bd480bb042c55340598d1e188c02f40338066007c02e8b6b00b2028403d85de81432dac02c8b0106262dd40508a4902a6)))) (q (q (ReplayFast.packedGroup 6 0x14e026805308320c5c198869d18be0034404803d00620b9419d820716b9014e0188d4b018601360138031064e31e42328e4f05e6003c1e7403d806200ec01e40478d120b8201ec0cd007a00c40318051004e003c2ae80c30092011c043800d0d42056a023c03100c601442ae8047044e013418b800d1d5a2e52026c58f0062018c02881971d12033c060404781860c5c0068f7317a1010621788de8057393c49d4027809a00ac0188d83008e0104013896f0062352c061800d17322d840528bde809b00ac01880471a960104061800d16c21d545f04041801a00c401381ef008e00ac0138031009a014c5af804117b9014e0238083004d01366628030808f009c01ec7a1006100ae0188dd7004f009c015805f0056011c013800d172200f420640478056009c02f89a9004e00ac0068bd3008e2d6400689d70062069c0598da908823aac63f4047806200ee031804c805700ac013804700a6033411380c3062e00345cc80d700762d843508e07159e1a9431e8caf01fe041c6098bda80a70334023802b004e030c00685570d422b3a023c0cd0056009c02380c3062a381c34e8c3713520f5c6934047805600ee6f380308057009c01580cd018500ae0158413004e003401d8b6110122f8201dc00d0056104c013831500762d7c19a8095046a1a6c5ec8acd183a1b5c504403b8056009c2098eb90d3a30dc0068d27032e01541eb80e510121022015c02b004e00c40068be1062e018c0288197035a15a45cc402b804e0c5420983310d36307434e8c370062018c02881ad032e00ac01d840d047900ee18a841306621a7462f8c9f001a088c4668445172900ae0188063062a31bc3784027807600c40668d83004e032c0158afb166a0494598402b807600c46c180cb0172009c69c802b17fe2ddc602810702ea046a015c03b0172009c01580950062360c0928bfa8057033406580b9004e00ac5b8810709b100ee06680b90196009c0298c0716ea2ccc5fe8b3d008e30741148032804f00c4013803b1b06033406580b9062e02745818b3b16820fe40ba81c10661027601880270076033406582f305b2038c05c809d019e015425e84c103a202840df87f51151028637e8170813b009c01d8031019a3c5c6c180cb01720d1c0a78afd024a2cda01dc0cd019602e4029803105e62ce45808b43045e011c19a80a1003d009e06d803105e60b6422a844d1e2e0d1c06680cb0172009c07a80bb062e00c46c1841300760cc434e86a3193e195c72980c9029e2dfc6058ae902ea155c75a809c8193033c06b87d904062b0205dc41300623c5c1a380b9062e032c198869d193e394c61b82f305b205fc05d80e3024e12f402a80cf029e032445d8aaa824f07444548127019e035c3ec81bf013d049e1d887f30b0a012c18440e38172033421440db81720334029817d0826032c01882f306621a7416b8047193e0d1c0198e530b8a10ac0af80bb060e036c06780550116045c55d881481b7053c3f980e515cd02ee17982d705b2009c63c82e902c602ea066cd4b0061014e05c831700a612bc065802b06621a7464f8c5f008e00cc06685c516ee2dc457d842b0b62041c40a82a911c103362578047006600c417982d7068e03341628b7e819b12bc01882f305b2011c2208f550065032e018804585e6018c16c804505ad014e05c831703aa12bc01882f305b21104023803300a63aba023c03105e60b5c16c80270a0a036c23e80470cbe3d5a05dc65f008d02e6018807185e6009c1928c7905b20b5c0b1804702ce01c2051c1b71bf10266239851f013100de0b980c4806300dc72c80a3017603340068037014602ec0188a6502ea003c0658a68806302ec0518901001e29a40a1803708a20b6c05c8a6112de387c5278031077a29aa05cc0bb014600dc0078a691a66157a051c0a3017604bc01b814301722a0c1ff80e3151e026409340b98176028c0978917028600dc0ea80e3151e0a4405c412f814602ec0718a8f14f600dc0a180ef0816049e1448a88824b05d406540a3801e0afc01b80e3026e0c5c0cc81b70145038e10280368197066444640bd837224a409f83d3176102ee7678036814f0e4c07184b4800f091408085130c36382400380bd032901d605384531455019624e80ba806f01d401b80651486003451f8317005a032c007809902a22922065c03700ea0194521802d0196060c52440cb806e01d452580651486020e137803d1a4d01d601b80750196003c006802d01062d7c04c8b8300320c5c007801502f230f4445861101fe1a7c20b80ad0cf239e2041c00d0106032c0168099024d032e00680cb18f62d82065c0cb19fe00640c38125025e243c00e81970bca269a097c505170600cc2aa81790b8a1b6443e4125836a0a4a065c0cb19fe0e341d2801917122e0c0998c3c81970c941c6830d062e15641974075806e019403a800d16b200b40778f1516e5026623982f10a9e0b5c4a5818a80eb019403a8037819601940168037013205740068901003a29a40da8a66819b00345334099801a298201bc0cb00ca00b406680370212003c0e38ce71702280404c8a37047a28941ac8a8281331ea471481e303d6071c5c08ce7013210645008d0506a203e45c08327001e0c5c64d869d0d361a9462f86950c7a14e427584e90b5e119422b853d0102025c0928ead1445) (q (ReplayFast.packedGroup 6 0x1de17b8eab05ae11040628077016204640cb80a3019101de0df8076818b110406f80550f0e06cc1f880a3039d02b60df8edb0ef202c403bc2b101ce3bec099405d8346019c07387790161010e3d181fd1411005e08080c48023005c02e800700b602540be801d1b06038c20789a9013e035c08980e5070e04040468009064613340ff823f008601c478b81290a8204c42148117015a0aac45581850b2a01dc00888168227001c00484cd01be07440e282050fa601c42144017802e0176003805d02fd005e0038183081e125c02d80950646005c071893b03f6070c22280df004a25ec0a0401782fa023417b8eab05ae0d1c00b843d01c9031e03387a902fd006e06f806d018e006c6e441058742017202dc0070012016c08240d58836103c0b3405b80320c8c02d4007800e0064191810f03ea02c2044c58f01ae103c00a8d9f0c1e327c19c87db076101ee0bb811a80b302c41d0802903be01ea029cdaf195100c606981a0802f034c0808d691ca5001e00b80090062027408780b10646127c0cf8bb1000e03fc0838c1302b500c60248030809b2944022c61b1c1100c61d08009064613346f38063021e011476d80b103be002c2078037004a00c40d78113027d00de0c8806501e900c60e280588017062c005806e802f133402e80a1008a01246f3804c80172acc06540098016002400c8d4b040d002e00580091a960254092849f01b6150c15f80bc801735d4004cd4b0016002400c8017016203c402a8197006d005e00c81a5006d002600b832302b6068c24480090061005e00b89a9011206fc0ea8d4b00a6243c0cb81f280a702c404481bf03aa04840298d4b099a0444075810301aa07840e887cf093e150c0ac85811b4a02f2044c0171a96022400c8207864635d448781971bd902266ba8094802f002c6a582090646068c24b8001048e150c04480db08b202f400b832518d9002e09080531a960c8c00580191ab6279404481828017025417f89e50206002c058415f8242057a045c0df011502160428cd0803f075400f413d861604f2101c9a9054105be12c80b0800b00140b74113892e01ea044c32301110416104814280bb014c02e8104800f001c08141058242177c50081c701620c8c7148197093e07147bd80070c96040c30889cc80bb331402e40c9823e04ca01ec25502420404068803d07f60412062c107024d02a615881130ca63c6a02ec0c500ba04842ef405d80ba02a4064801c815302a41014205824a280c05942039bae25bc05881ff864607ec0df8175034a1c944d981fd820203d20fdc0b311d2039202ec93b099a141402e80e3035e1d9405d405d8646070c22d87251d92060c343868d092e11141378c5f0db6017425c84d30aa215542c285af015a00cc20f85f2838702cc0008190818b1e8419181c7016238a45008c6b032e0be45c08bb1020e049c24f800680b30c6c02c81010265016602c8ec8815700545b74089838a30c41184027811202aa003c0d1000d00060ba81a7004e0004062402782ea06fc0d3802680c30e4c030405d88ee38dc764405b802a193c6cf405380a604dc707817f1a960824050405380a6017467f8c6b00b60bdc2ef405b80b6070c0c5405b80de00940e380b11402016c01441f5838a30c4206405d80a6352c02e41f3864600646f5405d80ba08247078139984204e467f814901ca0724059405d9c1e02546108cff02b602f47a787a2801b003402e41ef801a0f2a0f6c00d07d507960068c5883c3003466341df801a15920eec00d15b5076e006890283b3003448241d3801a2fda0e7c00d13ed073600689ea8163003405841cb801a274a0e0c00d165506f600689fa837300344fe41b5801a25420d7c00d17e9068e0068a72832300345e5418f801a2fba0c5c00d1651060e0068b6a830300345b6417f801a2d920bec00d130d05e60068be682e300344f4416b801a2f920b3c00d17d5058e0068be282bb0034592415b801a29ba0abc00d17e1054e0068a7482a300345f4414f801a2fe20a4c00d16cd050e0068af8827f003456a4137801a2c8a099c00d15ad04be0068ad8824f0034569411b801a2b42081c00d143903d60068ac481cb003455340e3801a2da206dc00d14e103360068bec8197003459340c9801a27ca061c00d179903060068bc6817b003452f40bb801a2f2205cc00d178902ce0068b56814b00344ea40a1801a29b204ec00d145d02560068a4080bf0034483405b892e0c8c0e281a3048a3d8c02d4053801a014c5f28b2300be29b40758e0f16ca25ec133405f801a1234029c00d00a62c9c3d48e29032e017c5178067035e2ca4041c44503f5017e00680f91d12049457c4053801a33b4707805316d20824538405399da383c714819700a6006461e8d8b0c1d014e00681251481009e0ee80270ca901360068be5178a2acc5f3403d8e522002018c1990179009e320820a804313ec1f4400d809a020c12a8053006200f46a580c3001a009c007805f17a627844ef8b5f062e381c350869d0d461a6c5668c370cae30740728055032e06dc37281df1dc206440c782ad0042128c68c4083804e003c029823d006200f46a580c3001a017c5e9808316bd021e17b8eab0d860b5a041c419001a0c5c70386a10d4a2b3431e8ebf01fe041c6098bd880bf00c401e8053004e003c006810316bd) (ReplayFast.packedGroup 6 0x1c0e9800903aa008407b804f00ce01c400f4021800e00040a88021025e034c080840f01ee00e2010c001000e074c004803502ae0e640708f7701fe090c2bf8a0b02a601c4061401f8eca030a00dc5a1003603f40b2401b8042006c1d085c50002001c0de81b9001207540ab801f08061414018806701fa0baa010c0070002006c09781d30012107c0ab888f032e06dc69d8c190af1006e2d080e902ca0b7a00bc1010239002e1b0808f0695001e00481d5000e002c033801b01623b6c02881df032e005c20780210c6a189c61b802304d204ca011cc9f0b1e0bec4964021881e3b4c0fb8102802f0ac40b880a10236005c04d810101de04b40b5863b02f61afa00dc00903aa07c4005c0070012008c00580b103be00ac00b840f003604cc0c88101070e07dc18e823e8037066c05840178562046c05c81011262187430f868919423a2c1b8812c8017008c0038009005603dc02a801b081e005c09981910202034c1c3800a802f03dc02a8197002e0404069838700720d5c010800b926202fc005861b00d2025c64f846f0505008605281cb010e12740db80210c9100e608b84290f71008e003800903aa00ac06f8055007202c445e8161056210a4011808b073a0af401d80d70fc61fdc667858f0f72041c0c7403b81722e6c0b1403981be1e1c01580070012092400d8039007606440c9818e8073037c12480551db601b44b18c2f04f212ac66480791c4a00e4110814d082900ee06f878700aa075404583070616140c0438765031202ea010c1750175006e0bc87650171005e3b280f480270edc35881f6800f00240ea85df18d60d440098329071a001c08a87a909a20b2c01f801a80273314682835118d600240308017022e03e43d48cef00d600fc0b68091010214cc1bb8013004210b409585c5003e17c44058379101d00c62e28017022e1cc42f685e90be2178c39987350e5e1cdc29182b1055a075a011c403081e058a004c001004600240c0402780020602004c0090046009c1d080c6804f00240118031004d00de07e8dd1078d00c671f84ab071a0ca40be808d01f21ea4714850b196e107c2958f1d050200c403f859a8063039404f858103da3c92013c023029200ac02140238012008c01387a10002054c0e98019038e02c45008b79025e0c3c0bb40278046002400081c71402074c0ab80b1012604ba011c00903ce03e40e38e89054202c407c83511a0a134408b8017031a008c04b8ea714b2092c21c8027047200c406887b50f66095c3d84031824e02ac08140238162020477980130042034404d810280431e3c3c4836b0f15006e1a880fb0b820d2c100835a801300240bf80090002060400d8149004200ac0c980b28043019c04a83df009d006e0c180010302103c00d808d02fa0d5c04380e3030624ec22280b3004a0c7401080b102c20ce402280e48043009418e82cf06ae05f404680f700aa127402680e5185e0e646e384ab04f23894664401b881e019c04a804f0136033c07b80df0162014c07240098012006c0bc806300a200ec2ae80b101720c740128edb00f5006e004801b00c6014401d855d0162064476d8133048a036200dc0090036018c2078051007615740588edb03ca00dc26f82cf063a175a00dc063081e00040278051007615740588edb0092006c032812e8037103c05880370b1e065c1948357028e094400d84fb03d210bc46388bf056a077200dc40f0042009418e858f0082127400d402180ca04fa00dc58f088a0ce425b86870d960b8462084590219002e6d78dd4801300240bc80090346026c00c800103a6103c0018133057602c406b8db102c2063a004c05b003600c4004801b0136002c05c831d021e05840ef811b1262068430e83f501aa1a24010400b821e002a004c01b0012008c018c0a1081e043c058816100ca040a011c02302d6043c05881ab0105008e018840f0136006408780b102c2008c029c101015e0eda011c40f027e111461e83390c1d006e00d805300ae02840ed805f020e043c05880d719c2008c358813480af00643cb861d0c22015c61e816a80af3304018c0cf0061014e0b1815b081e026c02b8003024d006e004801b00a602840c980bc80a733043cb80cf0c3a1a2419980b90063015406b81ad0161006e21480c102c6056c18e840f013600c409382bb0162035c02980ff01be006c753878480b700040a98151081e026c0008057000604ba02bc2bb001702240584009805a0422003c27b014d0006003800100b6002404e800b1b060494065400b8316028c2208eab0c9a002a003c001000e00240a14011881e037c10189a90162035c3e9842918260f8c0084043973602ca008c9a9028900060008011037e26a405882b10086360c0828057024a05aa02bc9a90162035c15881bf081e015c06e83a10086360c266805d0e4a01d4038811301e901d6089812680bb26a405880cd027e069460980ff1761010e4d4805b000e00241608043020601d420780568087019c3d480a08003004402d8105008602840bc81cd02e2069c000816b05ee3aac16b844b015238940588249023e046a021c10500b6001c004840f00ba01dc49d80ad03f2010a056c0771276133428280ad037e037c0368055032e031405881d1115210a4609839912c60f8c13c830d00f200fc21b40c5837e0ac407387a50321))) (q (ReplayFast.packedGroup 5 0xc7415186990c0e186c3288dd5016a0652004c02f0015001e003800303aa352c0ec8765017a03bc0f780ec800f000c7078008800b00140088007029200360b980ec800f001c3968004800f000c0758055032e001c008800502fe00b4017849d060a02cc077800b83de06ec07140078022001400980050022000c3d68a01001a0d441658d0518d603cc02a81b30cee1b84019807d0802001c04c84810896002c09e8d7f09b5001e190802f030e07bc0038873021604ec3fd400d864200bc0018139001a07bc0aa40078032001c09f40139e120522008ce0f0005001600180051a96056c0ec80ef017a004405080030642004c2b6800880270bfc00d81028023000c6a5815b03b203bc05e800319ce10cc0044005800600440ad80db0642004c0508381002e040c00d800903de069c22280051b01006e4f2816e802f036c17f81890011004e190800319ce03cc02a8009032e2804081810b03de086a008cd4b000500266a58094800f05ec0ce8ed88007000400181c10012000c007886701de01bc008809d000e3c240a140078006219c00480ef00de003c0c5849d000e04dc008809d060a0574012831d021e058402c401183161274024854302850026001800902860044784809c8023000c0078009028606640db818b019600ac037831d004a1b9c0518ed70c3a11c402340098006032c0038137001e062c0048063139e0272004c051035a02c4222858f0b9202da003c00300020704001800706520e3444f8e3f06ae12ac3d48e2910ce06d44a581b116f200dc0d68cc500cd001e00182df005238a40cb87a906a20b2c6828441000e00bc0ae8067039201cc0f581e300de186c0428641149a032a003c00f00060b7c0148003013a057401581228007001c00480130022000409781510006054a003c013000e00040dc801c8013001c6f389a90012004c0088001025e05440ef80b1002e0604080840f070e07dc038823f063a030a001c09b081e000a004c0071bce26a40098011000238a40138197025e02c40e882b10011005e000812f02ae02c400b81808023004c00380010406037c0a88b51030207440db80108027003c0034009836e00f2003c0130556000400381d31cb60022009c001000e074c004801b01620ac40d4801f02a2103c06b814b0b1e055c6458021002604ba010c39901be09ca00fc001000e074c004801b016206a415881d5003e141c0a7841b0b16057c3b7889b1196012c1dc87e701a214ac097401f8012006c05882b10002001c00f812f0202034400b8157083e03e43da8421049e3c9200fc2a10037001c00481d50002007c00d8507029e0ae40b4401f8002) (q (ReplayFast.packedGroup 1 0xc70781831a963c240d14005800a356c0014005800a001c0068003184203c402a819713ca0064016817f002a127408880e5070e002407780b3059e) (ReplayFast.packedGroup 0 0x1400080070006383c7848180800f000400180051a96054a002c00f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23400 : (runProg 6 (evenMask 217) (s23400,get4 s23400 0) p23400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h56 h70 h71 h74 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u101 (R u98 (R u70 Z1938 70) 98) 101)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5208,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u74 Z1352 74),Z6654,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2441 44),Z7836,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3319⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5415,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1541,Z6874,Z1541,Z1541⟩,Z2676,Z3619⟩,⟨⟨(R u7 Z726 7),Z5996,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u37 Z1883 37),Z7431,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2900,Z3882⟩,⟨⟨Z1034,(R Z6461 u104 104),Z1034,Z1034⟩,⟨(R u37 Z2278 37),Z7681,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3149 121),Z4904⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z1391 91),Z6774,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2465,Z3388⟩,⟨⟨(R u74 Z592 74),Z5521,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1591 91),Z7305,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3692⟩,⟨⟨Z777,Z6235,Z777,Z777⟩,⟨(R u37 (R u7 Z1973 7) 37),Z7459,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u121 Z2945 121),(R Z4659 u56 56)⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),Z6485,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨Z2329,(R Z7708 u104 104),Z2329,Z2329⟩,Z3200,Z5010⟩⟩,⟨⟨⟨Z186,(R Z5348 u56 56),Z186,Z186⟩,⟨(R u91 Z1429 91),(R Z6821 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2541,Z3489⟩,⟨⟨(R Z642 u5 5),(R (R Z5713 u36 36) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1647,Z7351,Z1647,Z1647⟩,Z2797,Z3763⟩,⟨⟨Z817,Z6305,Z817,Z817⟩,⟨(R u121 Z2106 121),Z7484,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4793 u8 8)⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),Z6522,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R Z2376 u102 102),Z7731,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3262,Z5076⟩⟩,⟨⟨⟨(R u70 Z390 70),Z5371,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1506,Z6850,Z1506,Z1506⟩,Z2623,Z3574⟩,⟨⟨(R u74 Z703 74),(R Z5849 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1788 u36 36),Z7385,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2849,Z3833⟩,⟨⟨(R u91 Z964 91),Z6335,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2217 u108 108),Z7658,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3102 u108 108),(R Z4836 u8 8)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z6591,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2416,Z7794,Z2416,Z2416⟩,Z3296,Z5136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5237 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1378 91),Z6678,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2445,Z7843,Z2445,Z2445⟩,Z3331⟩,⟨⟨(R u91 Z541 91),Z5431,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1548,Z6878,Z1548,Z1548⟩,Z2688,Z3645⟩,⟨⟨(R u7 Z738 7),(R Z6000 u104 104),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u101 Z1896 101),(R Z7436 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2911 u104 104),(R Z4107 u56 56)⟩,⟨⟨(R Z1039 u82 82),Z6470,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 Z2291 37),Z7685,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3172,Z4928⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1398 27),Z6778,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2483 u104 104) u108 108),Z3446⟩,⟨⟨(R u74 Z605 74),(R Z5568 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1598 91),Z7337,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2734 101),Z3738⟩,⟨⟨Z787,Z6258,Z787,Z787⟩,⟨(R u101 Z1998 101),(R Z7465 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2953 57),(R Z4770 u8 8)⟩,⟨⟨Z1110,Z6489,Z1110,Z1110⟩,⟨(R Z2350 u38 38),Z7718,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3206,Z5029⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5352,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1483,Z6826,Z1483,Z1483⟩,Z2568,Z3519⟩,⟨⟨(R Z668 u69 69),(R Z5747 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1656,Z7365,Z1656,Z1656⟩,(R Z2804 u102 102),Z3799⟩,⟨⟨Z826,Z6313,Z826,Z826⟩,⟨(R u98 Z2148 98),(R Z7635 u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4797 u8 8)⟩,⟨⟨(R u7 Z1168 7),Z6528,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R Z2381 u102 102),(R Z7772 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3268,(R Z5084 u56 56)⟩⟩,⟨⟨⟨Z406,Z5383,Z406,Z406⟩,⟨Z1512,Z6854,Z1512,Z1512⟩,Z2642,Z3579⟩,⟨⟨Z707,(R Z5871 u56 56),Z707,Z707⟩,⟨(R Z1813 u97 97),Z7390,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2855,Z3858⟩,⟨⟨(R u91 Z979 91),Z6342,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z2224 44),(R Z7663 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z3111 57),(R Z4843 u8 8)⟩,⟨⟨Z1242,(R Z6606 u104 104),Z1242,Z1242⟩,⟨Z2429,(R Z7806 u104 104),Z2429,Z2429⟩,Z3304,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5270 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1382 91),Z6701,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2449,Z7852,Z2449,Z2449⟩,Z3353⟩,⟨⟨(R u91 Z554 91),Z5443,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1559 27),Z6882,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2696,Z3661⟩,⟨⟨Z754,Z6014,Z754,Z754⟩,⟨(R u37 Z1959 37),Z7441,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2936 121),Z4271⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z6475,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u101 Z2310 101),Z7699,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3180,Z4939⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5335,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1402 27),Z6787,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2490 57),Z3465⟩,⟨⟨Z624,Z5601,Z624,Z624⟩,⟨Z1620,Z7341,Z1620,Z1620⟩,(R (R Z2774 u38 38) u56 56),Z3743⟩,⟨⟨(R Z801 u8 8),Z6274,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7475,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2975 121),(R Z4777 u8 8)⟩,⟨⟨(R u70 Z1141 70),(R Z6502 u104 104),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z2355 u38 38),Z7722,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3219,Z5060⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),Z5360,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102)⟩,⟨(R Z1498 u85 85),(R Z6831 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u98 Z2579 98),Z3525⟩,⟨⟨Z674,(R (R Z5783 u36 36) u56 56),Z674,Z674⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7371 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2824,Z3816⟩,⟨⟨(R u18 Z898 18),(R Z6320 u104 104),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u98 (R u74 Z2161 74) 98),Z7640,(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,Z3052,(R Z4815 u8 8)⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z6532,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2395,Z7783,Z2395,Z2395⟩,Z3277,Z5104⟩⟩,⟨⟨⟨(R u74 Z489 74),Z5394,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1518,(R Z6859 u104 104),Z1518,Z1518⟩,Z2651,Z3593⟩,⟨⟨(R u70 Z711 70),Z5972,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u98 Z1847 98),Z7395,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2886,Z3866⟩,⟨⟨(R u18 Z1000 18),Z6449,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u44 Z2230 44),Z7673,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3124 57),(R Z4857 u8 8)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6614 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2433,(R Z7810 u104 104),Z2433,Z2433⟩,Z3310,Z5172⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5313,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z1387 91),Z6768,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2453 44),Z3382⟩,⟨⟨(R u44 Z574 44),Z5458,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1571 27),(R Z7299 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 Z2706 37),Z3670⟩,⟨⟨Z773,Z6021,Z773,Z773⟩,⟨(R u37 Z1969 37),Z7455,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2941 121),(R Z4383 u36 36)⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),Z6479,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 Z2317 101),Z7703,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3192,Z4980⟩⟩,⟨⟨⟨Z172,Z5340,Z172,Z172⟩,⟨(R u91 Z1423 91),Z6791,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2523 121),Z3472⟩,⟨⟨Z634,(R Z5665 u36 36),Z634,Z634⟩,⟨Z1626,Z7347,Z1626,Z1626⟩,(R (R Z2779 u38 38) u56 56),Z3750⟩,⟨⟨Z810,Z6301,Z810,Z810⟩,⟨(R u57 Z2083 57),Z7480,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z2979 121),(R Z4785 u8 8)⟩,⟨⟨(R u21 Z1152 21),Z6513,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2367,Z7726,Z2367,Z2367⟩,Z3246,Z5066⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z5364,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1502,Z6836,Z1502,Z1502⟩,Z2594,Z3551⟩,⟨⟨(R u74 Z698 74),Z5799,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R Z7375 u104 104),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,(R Z2831 u56 56),Z3823⟩,⟨⟨(R u18 (R Z908 u17 17) 18),Z6328,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R u44 Z2175 44),Z7654,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3096,(R Z4830 u8 8)⟩,⟨⟨(R Z1222 u8 8),Z6578,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2404,Z7788,Z2404,Z2404⟩,Z3292,Z5120⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),Z5402,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1531,Z6870,Z1531,Z1531⟩,(R (R Z2670 u36 36) u56 56),Z3613⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z5984,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7426 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2892,Z3875⟩,⟨⟨(R u18 Z1005 18),Z6457,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u44 Z2239 44),Z7677,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3138 121),(R Z4886 u8 8)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z6621 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2437,(R Z7817 u104 104),Z2437,Z2437⟩,Z3314,Z5195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5210,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1355 u82 82),Z6662,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2442 44),Z7837,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3321⟩,⟨⟨(R u27 Z518 27),Z5416,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1543,Z6875,Z1543,Z1543⟩,Z2677,Z3620⟩,⟨⟨Z728,(R Z5997 u104 104),Z728,Z728⟩,⟨(R u37 Z1885 37),Z7432,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2903,Z3883⟩,⟨⟨(R Z1036 u82 82),(R Z6462 u104 104),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z2281 37),Z7682,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3150 121),Z4910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1392 91),Z6775,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2471,Z3390⟩,⟨⟨(R u74 Z593 74),Z5536,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1592 91),Z7332,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3694⟩,⟨⟨Z780,Z6236,Z780,Z780⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z7462 u104 104),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u57 Z2947 57),(R Z4738 u8 8)⟩,⟨⟨(R u21 Z1104 21),Z6486,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2333,(R Z7709 u104 104),Z2333,Z2333⟩,Z3201,Z5021⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5349,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1447,Z6823,Z1447,Z1447⟩,(R u18 Z2548 18),Z3491⟩,⟨⟨(R Z643 u5 5),(R Z5734 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1648,Z7352,Z1648,Z1648⟩,(R Z2800 u102 102),Z3786⟩,⟨⟨Z820,Z6306,Z820,Z820⟩,⟨(R u121 Z2109 121),Z7486,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4794 u8 8)⟩,⟨⟨(R u21 (R u7 Z1162 7) 21),Z6523,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R Z2377 u102 102),Z7732,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3263,Z5077⟩⟩,⟨⟨⟨(R u70 Z391 70),Z5372,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1507,Z6851,Z1507,Z1507⟩,Z2626,Z3575⟩,⟨⟨(R u74 Z704 74),Z5851,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1801,Z7386,Z1801,Z1801⟩,Z2852,Z3835⟩,⟨⟨(R u91 Z971 91),Z6338,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2219 u108 108),Z7659,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3105,(R Z4837 u8 8)⟩,⟨⟨Z1230,Z6592,Z1230,Z1230⟩,⟨Z2417,(R Z7803 u104 104),Z2417,Z2417⟩,Z3298,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5259,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1379 91),Z6693,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2446 44),Z7844,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3341⟩,⟨⟨(R u91 Z544 91),Z5432,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1549,Z6879,Z1549,Z1549⟩,Z2690,Z3647⟩,⟨⟨(R u7 Z739 7),Z6006,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u101 Z1901 101),Z7438,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2929 57),(R Z4239 u56 56)⟩,⟨⟨Z1040,Z6472,Z1040,Z1040⟩,⟨Z2299,Z7686,Z2299,Z2299⟩,Z3173,Z4929⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5327,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1399 27),Z6782,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2485 u104 104),Z3447⟩,⟨⟨(R Z616 u108 108),(R Z5582 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1606,Z7338,Z1606,Z1606⟩,(R u101 Z2738 101),Z3739⟩,⟨⟨Z789,(R Z6262 u104 104),Z789,Z789⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7466 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u57 Z2955 57),(R Z4771 u8 8)⟩,⟨⟨(R u18 Z1113 18),Z6490,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R Z2351 u38 38),Z7719,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3207,Z5033⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5356,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R Z1494 u85 85),Z6827,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u98 Z2570 98),Z3521⟩,⟨⟨(R Z669 u69 69),(R Z5748 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1657,Z7366,Z1657,Z1657⟩,(R Z2805 u102 102),Z3810⟩,⟨⟨(R u65 Z872 65),Z6314,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u74 Z2150 74),Z7637,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4799 u8 8)⟩,⟨⟨Z1183,Z6529,Z1183,Z1183⟩,⟨Z2382,(R Z7773 u104 104),Z2382,Z2382⟩,Z3270,Z5085⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5386 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1513,Z6855,Z1513,Z1513⟩,Z2644,Z3586⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z5966,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨(R Z1814 u97 97),Z7392,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2856,Z3859⟩,⟨⟨(R u91 Z980 91),Z6343,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2226 44),(R Z7664 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3112 57),(R Z4847 u8 8)⟩,⟨⟨Z1243,(R Z6608 u104 104),Z1243,Z1243⟩,⟨Z2430,(R Z7807 u104 104),Z2430,Z2430⟩,Z3305,Z5146⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R Z5273 u36 36) u56 56),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u91 Z1383 91),Z6710,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2450,Z3355⟩,⟨⟨(R u91 Z557 91),Z5447,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1560 27),Z7295,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2698,Z3663⟩,⟨⟨Z766,Z6016,Z766,Z766⟩,⟨(R u37 Z1960 37),Z7442,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2938 121),(R Z4299 u56 56)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6476,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z2311 101),Z7700,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3181,Z4940⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5337,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1404 27),Z6788,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u57 Z2499 57),Z3469⟩,⟨⟨Z628,Z5602,Z628,Z628⟩,⟨Z1621,Z7342,Z1621,Z1621⟩,(R (R Z2776 u38 38) u56 56),Z3746⟩,⟨⟨(R Z803 u8 8),Z6282,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7476,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2976 121),(R Z4781 u8 8)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6504 u104 104),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2356,Z7723,Z2356,Z2356⟩,Z3233,Z5061⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z5361,(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨(R Z1499 u85 85),Z6833,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u98 Z2581 98),Z3545⟩,⟨⟨Z675,(R (R Z5785 u36 36) u56 56),Z675,Z675⟩,⟨(R u98 Z1752 98),(R Z7372 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2827 u56 56),Z3817⟩,⟨⟨(R u18 (R Z904 u17 17) 18),Z6325,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u98 (R u74 Z2163 74) 98),Z7641,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R u44 Z3066 44),(R Z4824 u8 8)⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z6570 u104 104),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2398,Z7784,Z2398,Z2398⟩,Z3280,Z5108⟩⟩,⟨⟨⟨(R u74 Z498 74),(R Z5399 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1519,(R Z6860 u104 104),Z1519,Z1519⟩,Z2656,Z3596⟩,⟨⟨(R u70 Z712 70),Z5981,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u98 Z1848 98),Z7396,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2887,Z3868⟩,⟨⟨(R u18 Z1001 18),Z6450,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u44 Z2233 44),Z7674,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3132 121),(R (R Z4861 u8 8) u36 36)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z6616 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2434,(R Z7811 u104 104),Z2434,Z2434⟩,Z3311,(R Z5174 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5314,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1388 91),Z6770,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u44 Z2454 44),Z3384⟩,⟨⟨(R u44 Z583 44),(R Z5460 u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1584 91),Z7301,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2708 37),Z3689⟩,⟨⟨(R Z774 u71 71),Z6022,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u37 Z1970 37),Z7456,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2942 121),(R Z4515 u36 36)⟩,⟨⟨(R u21 Z1097 21),Z6480,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z2320 101),Z7704,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3194,(R Z4981 u36 36)⟩⟩,⟨⟨⟨Z174,Z5341,Z174,Z174⟩,⟨(R u91 Z1424 91),Z6792,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2529 121),Z3473⟩,⟨⟨Z637,Z5673,Z637,Z637⟩,⟨Z1629,Z7348,Z1629,Z1629⟩,Z2784,Z3754⟩,⟨⟨Z812,Z6302,Z812,Z812⟩,⟨(R u121 Z2093 121),Z7481,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2980 121),(R Z4787 u8 8)⟩,⟨⟨(R u7 Z1154 7),Z6515,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨Z2368,Z7728,Z2368,Z2368⟩,Z3251,Z5070⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z5366,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1503,Z6837,Z1503,Z1503⟩,Z2600,Z3564⟩,⟨⟨(R u70 Z699 70),(R Z5819 u56 56),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R Z7376 u104 104),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,Z2834,Z3824⟩,⟨⟨(R u27 Z941 27),Z6330,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2179 44),Z7655,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R Z3099 u108 108),(R Z4832 u8 8)⟩,⟨⟨(R Z1223 u56 56),Z6582,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2406,Z7789,Z2406,Z2406⟩,Z3293,Z5125⟩⟩,⟨⟨⟨(R u74 (R Z507 u66 66) 74),(R Z5404 u56 56),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1533,Z6871,Z1533,Z1533⟩,(R (R Z2673 u36 36) u56 56),Z3614⟩,⟨⟨(R u74 Z716 74),Z5986,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u37 Z1879 37),Z7428,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2894,Z3879⟩,⟨⟨Z1008,Z6458,Z1008,Z1008⟩,⟨(R u44 Z2242 44),Z7678,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3142 121),(R Z4889 u8 8)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z6622 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2438,Z7833,Z2438,Z2438⟩,Z3315,(R Z5204 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5215,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z1363 27),Z6665,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2443,Z7838,Z2443,Z2443⟩,Z3326⟩,⟨⟨(R u27 Z522 27),Z5417,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1544,Z6876,Z1544,Z1544⟩,Z2685,Z3642⟩,⟨⟨(R u7 Z729 7),(R Z5998 u104 104),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7433,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2908 u104 104),Z3891⟩,⟨⟨(R Z1037 u82 82),(R Z6463 u104 104),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z2284 37),Z7683,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3158,Z4914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5323 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1393 91),Z6776,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2477,Z3441⟩,⟨⟨(R u74 Z602 74),(R Z5538 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1596 91),Z7334,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2729 101),Z3696⟩,⟨⟨Z781,Z6246,Z781,Z781⟩,⟨(R u101 Z1995 101),(R Z7463 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2950 57),(R Z4744 u8 8)⟩,⟨⟨(R u18 Z1106 18),Z6487,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z2339,(R Z7710 u104 104),Z2339,Z2339⟩,Z3203,Z5022⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5350,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u21 Z1455 21),Z6824,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u18 Z2554 18),Z3496⟩,⟨⟨(R Z665 u69 69),Z5735,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1653,(R Z7362 u104 104),Z1653,Z1653⟩,(R Z2802 u102 102),Z3789⟩,⟨⟨Z821,Z6307,Z821,Z821⟩,⟨(R Z2112 u97 97),Z7487,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4795 u8 8) u56 56)⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z6525,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R Z2379 u102 102),(R Z7770 u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3264,Z5081⟩⟩,⟨⟨⟨(R u70 Z393 70),(R (R Z5378 u36 36) u56 56),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1510,Z6852,Z1510,Z1510⟩,Z2632,Z3577⟩,⟨⟨(R u70 Z705 70),(R Z5869 u56 56),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1811,Z7388,Z1811,Z1811⟩,Z2853,Z3840⟩,⟨⟨(R u91 Z973 91),Z6340,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2220 u108 108),(R Z7661 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z3106 57),(R Z4838 u8 8)⟩,⟨⟨Z1240,Z6593,Z1240,Z1240⟩,⟨Z2420,(R Z7804 u104 104),Z2420,Z2420⟩,Z3299,Z5142⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z5261,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u91 Z1380 91),Z6694,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2447 44),Z7846,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3351⟩,⟨⟨(R u91 Z546 91),Z5436,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1554 27),Z6880,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2694,Z3649⟩,⟨⟨(R u7 Z742 7),Z6008,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z7439,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u121 Z2933 121),Z4263⟩,⟨⟨(R Z1041 u82 82),Z6473,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z2304 101),Z7687,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3174,Z4930⟩⟩,⟨⟨⟨(R Z139 u71 71),Z5328,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u27 Z1400 27),Z6784,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2486 u104 104) u108 108),Z3449⟩,⟨⟨Z618,Z5591,Z618,Z618⟩,⟨Z1614,Z7339,Z1614,Z1614⟩,(R u101 Z2740 101),Z3741⟩,⟨⟨(R Z798 u8 8),Z6270,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7467 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2973 121),(R Z4772 u8 8)⟩,⟨⟨(R u70 Z1135 70),Z6491,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R Z2353 u38 38),Z7720,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3209,Z5039⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z5357,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R Z1495 u85 85),Z6828,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u98 Z2573 98),Z3522⟩,⟨⟨(R Z670 u69 69),(R Z5749 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1658,Z7367,Z1658,Z1658⟩,Z2806,Z3811⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z6315,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u98 (R u74 Z2152 74) 98),Z7638,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4807 u8 8)⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z6530,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2389,(R Z7774 u104 104),Z2389,Z2389⟩,Z3271,Z5086⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z5387,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1515,(R Z6857 u104 104),Z1515,Z1515⟩,Z2647,Z3589⟩,⟨⟨(R u74 Z709 74),Z5968,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1815 u97 97),Z7393,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2857,Z3860⟩,⟨⟨Z989,Z6344,Z989,Z989⟩,⟨(R u44 Z2227 44),(R Z7665 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3117 57),(R Z4853 u8 8)⟩,⟨⟨Z1249,(R Z6610 u104 104),Z1249,Z1249⟩,⟨Z2431,(R Z7808 u104 104),Z2431,Z2431⟩,Z3307,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5294 u56 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u91 Z1384 91),Z6764,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2451,Z3357⟩,⟨⟨(R u91 Z558 91),Z5452,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1566 27),Z7296,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2700,Z3665⟩,⟨⟨(R Z771 u71 71),Z6018,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u37 Z1961 37),Z7443,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2939 121),Z4303⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z6477,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z2313 101),Z7701,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3186,(R Z4948 u56 56)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5338,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1420,Z6789,Z1420,Z1420⟩,(R u121 Z2516 121),Z3470⟩,⟨⟨Z630,Z5656,Z630,Z630⟩,⟨Z1622,Z7344,Z1622,Z1622⟩,(R (R Z2777 u38 38) u56 56),Z3747⟩,⟨⟨Z806,Z6285,Z806,Z806⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7477,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2977 121),(R Z4782 u8 8)⟩,⟨⟨Z1148,Z6510,Z1148,Z1148⟩,⟨Z2361,Z7724,Z2361,Z2361⟩,Z3234,Z5062⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),Z5362,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102)⟩,⟨Z1500,Z6834,Z1500,Z1500⟩,(R u98 Z2584 98),Z3546⟩,⟨⟨Z681,Z5789,Z681,Z681⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z7373 u104 104),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R Z2829 u56 56),Z3818⟩,⟨⟨(R u18 (R Z905 u17 17) 18),Z6326,(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z2170,Z7642,Z2170,Z2170⟩,(R u44 Z3069 44),(R Z4827 u8 8)⟩,⟨⟨Z1201,(R Z6572 u104 104),Z1201,Z1201⟩,⟨Z2401,Z7785,Z2401,Z2401⟩,(R Z3288 u56 56),(R Z5111 u56 56)⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5400,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1521,(R Z6861 u104 104),Z1521,Z1521⟩,Z2662,Z3602⟩,⟨⟨Z713,Z5982,Z713,Z713⟩,⟨Z1854,Z7423,Z1854,Z1854⟩,Z2889,Z3873⟩,⟨⟨(R u18 Z1002 18),Z6451,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u44 Z2235 44),Z7675,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3136 121),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6618 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2435,(R Z7812 u104 104),Z2435,Z2435⟩,Z3312,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5315,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1389 91),(R Z6771 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2455,Z3385⟩,⟨⟨(R u44 Z584 44),Z5462,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1585 91),Z7303,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3690⟩,⟨⟨(R Z775 u71 71),Z6233,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z7457,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u121 Z2943 121),(R Z4539 u56 56)⟩,⟨⟨(R u21 Z1099 21),Z6482,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z2322 101),(R Z7706 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3195,Z4984⟩⟩,⟨⟨⟨Z176,Z5345,Z176,Z176⟩,⟨(R u91 Z1426 91),Z6818,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2532 121),Z3475⟩,⟨⟨(R Z639 u5 5),Z5687,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1631,Z7349,Z1631,Z1631⟩,Z2792,Z3756⟩,⟨⟨Z814,Z6303,Z814,Z814⟩,⟨(R u121 Z2096 121),Z7482,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2981 121),(R Z4788 u8 8)⟩,⟨⟨(R u7 Z1156 7),Z6518,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨Z2371,Z7729,Z2371,Z2371⟩,Z3259,Z5071⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z5369 u56 56),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1504,Z6838,Z1504,Z1504⟩,Z2616,Z3566⟩,⟨⟨Z701,Z5820,Z701,Z701⟩,⟨Z1765,Z7383,Z1765,Z1765⟩,Z2840,Z3825⟩,⟨⟨(R u27 Z945 27),Z6333,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2207,Z7656,Z2207,Z2207⟩,Z3100,(R (R Z4834 u8 8) u56 56)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z6588,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2409,Z7791,Z2409,Z2409⟩,Z3294,Z5127⟩⟩,⟨⟨⟨(R u74 (R Z509 u66 66) 74),(R Z5412 u56 56),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1537,Z6872,Z1537,Z1537⟩,Z2674,Z3615⟩,⟨⟨(R u70 Z717 70),Z5993,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u37 Z1880 37),Z7429,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2896,Z3880⟩,⟨⟨Z1022,Z6459,Z1022,Z1022⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7679,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z3143 121),(R Z4891 u8 8)⟩,⟨⟨Z1307,(R Z6624 u104 104),Z1307,Z1307⟩,⟨Z2439,Z7834,Z2439,Z2439⟩,Z3316,Z5205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5218 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1377 27),Z6668,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2444,Z7840,Z2444,Z2444⟩,Z3327⟩,⟨⟨(R u27 Z531 27),Z5420,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1547,Z6877,Z1547,Z1547⟩,Z2686,Z3644⟩,⟨⟨(R u7 Z733 7),(R Z5999 u104 104),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u101 Z1895 101),Z7435,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2909 u104 104),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R Z1038 u82 82),(R Z6464 u104 104),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z2285 37),Z7684,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3170,Z4925⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5324,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1395 27),Z6777,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2482 u104 104) u108 108),Z3443⟩,⟨⟨(R u74 Z603 74),(R Z5544 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1597 91),(R Z7335 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2732 101),Z3727⟩,⟨⟨Z783,Z6250,Z783,Z783⟩,⟨(R u101 Z1996 101),(R Z7464 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2951 57),(R Z4761 u8 8)⟩,⟨⟨(R u18 Z1108 18),Z6488,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z2345,(R Z7711 u104 104),Z2345,Z2345⟩,Z3205,Z5026⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5351,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1470,Z6825,Z1470,Z1470⟩,(R u18 Z2559 18),Z3517⟩,⟨⟨(R Z666 u69 69),Z5736,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1654,Z7364,Z1654,Z1654⟩,(R Z2803 u102 102),Z3792⟩,⟨⟨Z823,Z6308,Z823,Z823⟩,⟨Z2117,Z7634,Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57),(R Z4796 u8 8)⟩,⟨⟨(R u7 Z1167 7),Z6526,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R Z2380 u102 102),(R Z7771 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3265,Z5082⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z5382,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1511,Z6853,Z1511,Z1511⟩,Z2639,Z3578⟩,⟨⟨(R u70 Z706 70),(R Z5870 u56 56),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1812 u97 97),Z7389,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2854,Z3854⟩,⟨⟨(R u91 Z977 91),Z6341,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2221 u108 108),(R Z7662 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z3110 57),(R Z4842 u8 8)⟩,⟨⟨Z1241,Z6598,Z1241,Z1241⟩,⟨Z2421,(R Z7805 u104 104),Z2421,Z2421⟩,Z3301,(R Z5144 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5265,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1381 91),Z6698,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2448 44),Z7850,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3352⟩,⟨⟨(R u91 Z548 91),Z5441,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1558 27),Z6881,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2695,Z3651⟩,⟨⟨Z747,Z6010,Z747,Z747⟩,⟨Z1958,Z7440,Z1958,Z1958⟩,(R u121 Z2934 121),Z4267⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6474,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z2307 101),(R Z7697 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3178,Z4934⟩⟩,⟨⟨⟨Z141,Z5334,Z141,Z141⟩,⟨(R u27 Z1401 27),(R Z6785 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2487 u104 104) u108 108),Z3463⟩,⟨⟨Z621,(R Z5598 u36 36),Z621,Z621⟩,⟨Z1618,Z7340,Z1618,Z1618⟩,Z2753,Z3742⟩,⟨⟨(R Z799 u8 8),Z6272,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7474,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2974 121),(R Z4773 u8 8)⟩,⟨⟨(R u70 Z1137 70),Z6498,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2354 u38 38),Z7721,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3211,Z5059⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),(R Z5359 u56 56),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102)⟩,⟨Z1496,Z6830,Z1496,Z1496⟩,Z2578,Z3524⟩,⟨⟨Z671,(R (R Z5770 u36 36) u56 56),Z671,Z671⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7368,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2819,Z3814⟩,⟨⟨(R u18 Z894 18),(R Z6318 u104 104),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u98 Z2160 98),Z7639,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4811 u8 8)⟩,⟨⟨(R Z1196 u85 85),Z6531,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2392,Z7782,Z2392,Z2392⟩,Z3274,Z5103⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z5390,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1516,(R Z6858 u104 104),Z1516,Z1516⟩,Z2649,Z3591⟩,⟨⟨(R u74 Z710 74),Z5970,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1817 u97 97),Z7394,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2858,Z3861⟩,⟨⟨(R u18 Z992 18),Z6346,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u44 Z2229 44),(R Z7666 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3118 57),(R (R Z4855 u8 8) u56 56)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6612 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2432,(R Z7809 u104 104),Z2432,Z2432⟩,Z3308,(R Z5150 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5296,Z88,Z88⟩,⟨(R u91 Z1385 91),Z6767,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2452 44),Z3359⟩,⟨⟨Z565,Z5457,Z565,Z565⟩,⟨(R u27 Z1570 27),Z7298,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2703 37),Z3668⟩,⟨⟨(R Z772 u71 71),Z6020,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z7453 u104 104),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u121 Z2940 121),Z4307⟩,⟨⟨Z1095,Z6478,Z1095,Z1095⟩,⟨(R u101 Z2316 101),Z7702,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3187,Z4959⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5339,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1421 91),Z6790,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2519 121),Z3471⟩,⟨⟨Z631,Z5657,Z631,Z631⟩,⟨Z1623,(R Z7345 u104 104),Z1623,Z1623⟩,(R Z2778 u38 38),Z3749⟩,⟨⟨Z808,Z6286,Z808,Z808⟩,⟨(R u57 Z2076 57),Z7479,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2978 121),(R Z4783 u8 8)⟩,⟨⟨(R u21 (R u7 Z1151 7) 21),Z6512,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨Z2362,Z7725,Z2362,Z2362⟩,Z3245,Z5064⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z5363 u36 36),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1501,Z6835,Z1501,Z1501⟩,(R Z2589 u82 82),Z3550⟩,⟨⟨Z687,Z5793,Z687,Z687⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R Z7374 u104 104),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,(R Z2830 u56 56),Z3820⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z6327,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u44 Z2172 44),(R Z7652 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3074,(R (R Z4828 u8 8) u36 36)⟩,⟨⟨Z1206,Z6577,Z1206,Z1206⟩,⟨Z2403,Z7787,Z2403,Z2403⟩,Z3291,(R Z5117 u36 36)⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5401,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1525,Z6869,Z1525,Z1525⟩,(R (R Z2668 u36 36) u56 56),Z3603⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z5983,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u98 Z1860 98),Z7425,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2890,Z3874⟩,⟨⟨(R u18 Z1003 18),Z6452,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u44 Z2236 44),Z7676,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3137 121),(R (R Z4885 u8 8) u56 56)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6620 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2436 44),(R Z7815 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3313,Z5176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5316,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1390 91),Z6773,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2464,Z3386⟩,⟨⟨(R u44 Z585 44),Z5510,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1586 91),Z7304,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3691⟩,⟨⟨(R Z776 u71 71),Z6234,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u37 Z1972 37),Z7458,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2944 121),(R (R Z4575 u36 36) u56 56)⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),Z6484,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨Z2325,(R Z7707 u104 104),Z2325,Z2325⟩,Z3198,Z4991⟩⟩,⟨⟨⟨Z185,Z5346,Z185,Z185⟩,⟨(R u91 Z1428 91),Z6820,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2537 u97 97),Z3488⟩,⟨⟨(R Z640 u5 5),Z5691,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1646,Z7350,Z1646,Z1646⟩,Z2794,Z3757⟩,⟨⟨Z815,Z6304,Z815,Z815⟩,⟨(R u121 Z2102 121),Z7483,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2982 121),(R Z4792 u8 8)⟩,⟨⟨(R u7 Z1158 7),Z6521,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨Z2374,Z7730,Z2374,Z2374⟩,Z3260,Z5075⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z5370,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1505,(R Z6848 u104 104),Z1505,Z1505⟩,Z2621,Z3572⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z5848 u56 56),(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R Z1787 u36 36),Z7384,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2847,Z3830⟩,⟨⟨(R u27 Z954 27),Z6334,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2214,Z7657,Z2214,Z2214⟩,(R Z3101 u108 108),(R Z4835 u8 8)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z6589,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2411,Z7792,Z2411,Z2411⟩,Z3295,Z5131⟩⟩,⟨⟨⟨(R u74 (R Z510 u66 66) 74),(R Z5413 u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1540,Z6873,Z1540,Z1540⟩,Z2675,Z3616⟩,⟨⟨Z724,Z5995,Z724,Z724⟩,⟨(R u37 Z1882 37),Z7430,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2898,Z3881⟩,⟨⟨Z1033,Z6460,Z1033,Z1033⟩,⟨Z2276,Z7680,Z2276,Z2276⟩,(R u121 Z3144 121),(R Z4892 u8 8)⟩,⟨⟨(R Z1330 u10 10),(R Z6626 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2440 44),Z7835,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3317,Z5206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23400 ok23400)
