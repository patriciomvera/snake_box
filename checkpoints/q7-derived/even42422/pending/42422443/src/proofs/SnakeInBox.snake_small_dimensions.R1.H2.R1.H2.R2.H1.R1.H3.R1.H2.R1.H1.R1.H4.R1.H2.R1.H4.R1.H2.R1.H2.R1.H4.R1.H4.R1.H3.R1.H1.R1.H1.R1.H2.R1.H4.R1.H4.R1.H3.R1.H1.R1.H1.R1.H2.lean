import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s22080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117010368419266646) (lf 57349) (lf 57349)) (node (lf 1466535) (lf 900818887963639860) (lf 1466535) (lf 1466535)) (node (lf 138553297944732) (lf 6936669407425293664276) (lf 138553297944732) (lf 138553297944732)) (lf 70926889590881)) (node (node (lf 117108525670547) (lf 756690505747988508) (lf 117108525670547) (lf 117108525670547)) (node (lf 139100905906333) (lf 1144046260975550548) (lf 139100905906333) (lf 139100905906333)) (lf 1108012517094375590) (lf 3309873)) (node (node (lf 121508719730843) (lf 963864888861179934) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489704943750) (lf 1112510066856788028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372026984762097385646) (lf 3285391)) (node (node (lf 15503532199) (lf 9150620980841263448104) (lf 15503532199) (lf 15503532199)) (node (lf 16443416725) (lf 108864805060676) (lf 16443416725) (lf 16443416725)) (lf 8523833403) (lf 900827139132686376))) (node (node (node (lf 1597575) (lf 1117019164512288870) (lf 1597575) (lf 1597575)) (node (lf 8120639513) (lf 1035930175722487866) (lf 8120639513) (lf 8120639513)) (node (lf 1004422578034032798) (lf 990873288056635412) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 141303956250817)) (node (node (lf 5838725143) (lf 7379508363183486566428) (lf 5838725143) (lf 5838725143)) (node (lf 12953575611) (lf 9298276031209849946212) (lf 12953575611) (lf 12953575611)) (lf 1925227) (lf 3440961)) (node (node (lf 14966841503) (lf 131951999320094) (lf 14966841503) (lf 14966841503)) (node (lf 1925327) (lf 11006148620) (lf 1925327) (lf 1925327)) (lf 2023603) (lf 3416479)) (node (node (lf 163834346553390) (lf 131954281644096) (lf 163834346553390) (lf 163834346553390)) (node (lf 9076798001593970114710) (lf 15972810832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68726792364093) (lf 16107536451))) (node (node (node (lf 1105927) (lf 756688306724732952) (lf 1105927) (lf 1105927)) (node (lf 138001528610971) (lf 1080980471687053376) (lf 138001528610971) (lf 138001528610971)) (node (lf 8634112179769926238370) (lf 999883785980477466) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244301)) (node (node (lf 1253525) (lf 900805693824106524) (lf 1253525) (lf 1253525)) (node (lf 12953559225) (lf 16577232932) (lf 12953559225) (lf 12953559225)) (lf 200119438647402) (lf 3178833)) (node (node (lf 15235063971) (lf 9150368779262130241576) (lf 15235063971) (lf 15235063971)) (node (lf 1827023) (lf 120956211920916) (lf 1827023) (lf 1827023)) (lf 7852564533) (lf 878307490654584856)) (node (node (lf 20401618990) (lf 136350985551968) (lf 20401618990) (lf 20401618990)) (node (lf 1794139) (lf 999880487445102604) (lf 1794139) (lf 1794139)) (lf 139104664395965) (lf 1144021519816441908))) (node (node (node (lf 1812111379) (lf 900803494800850968) (lf 1812111379) (lf 1812111379)) (node (lf 68723570810909) (lf 1135017065582428232) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081079461) (lf 990899676335702084) (lf 134706081079461) (lf 134706081079461)) (lf 3326235)) (node (node (lf 1286173) (lf 9150620974244193681436) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 107764152565772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13503584176538449985582) (lf 3162463)) (node (node (lf 99517413499013) (lf 9150485872852442087464) (lf 99517413499013) (lf 99517413499013)) (node (lf 64327672045637) (lf 107763145932836) (lf 64327672045637) (lf 64327672045637)) (lf 974935) (lf 131954482839580)) (node (node (lf 134702859460773) (lf 8486529190285791756334) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057755) (lf 1062957271447273484) (lf 68725987057755) (lf 68725987057755)) (lf 141304358887615) (lf 954873085252239432)))) (node (node (node (node (lf 155655) (lf 126456924258400) (lf 155655) (lf 155655)) (node (lf 1368215) (lf 131953475715124) (lf 1368215) (lf 1368215)) (node (lf 53332690034719) (lf 8117306064141126238228) (lf 53332690034719) (lf 53332690034719)) (lf 14167680482238421467232)) (node (node (lf 99516071190661) (lf 9150341751067296202780) (lf 99516071190661) (lf 99516071190661)) (node (lf 9298023808194401632412) (lf 131956831207520) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 6913040457) (lf 3506485)) (node (node (lf 121508719730837) (lf 6862999530218191224862) (lf 121508719730837) (lf 121508719730837)) (node (lf 5436416071) (lf 1112519962998456388) (lf 5436416071) (lf 5436416071)) (lf 16175186156) (lf 3506547)) (node (node (lf 15503581351) (lf 864790096044884020) (lf 15503581351) (lf 15503581351)) (node (lf 134704470204565) (lf 129755526299716) (lf 134704470204565) (lf 134704470204565)) (lf 16980598971) (lf 1035935127954047016))) (node (node (node (lf 873787397950718084) (lf 138554572824700) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16711622837) (lf 8486529196882861523002) (lf 16711622837) (lf 16711622837)) (node (lf 9371950412022486253726) (lf 8707854076080038838292) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1157564759124345024)) (node (node (lf 14429642899) (lf 7084387479601361141788) (lf 14429642899) (lf 14429642899)) (node (lf 12819325103) (lf 1135043461646352504) (lf 12819325103) (lf 12819325103)) (lf 909419) (lf 3195205)) (node (node (lf 10671595673) (lf 9298194927933650157598) (lf 10671595673) (lf 10671595673)) (node (lf 128657491869890) (lf 655372) (lf 128657491869890) (lf 128657491869890)) (lf 1859795) (lf 3383707)) (node (node (lf 15839109284) (lf 109962706288712) (lf 15839109284) (lf 15839109284)) (node (lf 16711868617) (lf 130856648556636) (lf 16711868617) (lf 16711868617)) (lf 141304224768237) (lf 139651064365182))) (node (node (node (lf 1368199) (lf 6862999526919656341528) (lf 1368199) (lf 1368199)) (node (lf 1126003273486450842) (lf 1144019866924875840) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6778806309) (lf 7231970443788607258660) (lf 6778806309) (lf 6778806309)) (lf 3195157)) (node (node (lf 10404368998033204142098) (lf 9298059818845317169180) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1597507) (lf 13289021510) (lf 1597507) (lf 1597507)) (lf 132507057823917) (lf 3293521)) (node (node (lf 10773348927599102173218) (lf 9150395800859894513704) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 184723389923400) (lf 140747421515796) (lf 184723389923400) (lf 184723389923400)) (lf 16712114389) (lf 1116999920173121560)) (node (node (lf 1482931) (lf 139654084264062) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 891797393312530444) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345000124) (lf 1116999922454822970))) (node (node (node (lf 10403111059) (lf 9150620972045170425880) (lf 10403111059) (lf 10403111059)) (node (lf 103916399665325) (lf 9150611991234194735176) (lf 103916399665325) (lf 103916399665325)) (node (lf 1099008066820260004) (lf 8191345268403510935620) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490079)) (node (node (lf 33537051025421) (lf 1144046257217454108) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026930679425286276) (lf 891811142442729492) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507192058031) (lf 3490145)) (node (node (lf 6641602578041397330052) (lf 9298113868637915480104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12544308438262509764628) (lf 122056797306916) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2023639) (lf 107213927727134)) (node (node (lf 9002857885867424759956) (lf 7379535397975390371892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057693) (lf 999907975236206604) (lf 68725987057693) (lf 68725987057693)) (lf 9445881521099734106334) (lf 1035937878545055816)))) (node (node (node (node (lf 548899) (lf 138551552344160) (lf 548899) (lf 548899)) (node (lf 4362543157) (lf 1135039059573309492) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 882786896194338836) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002353)) (node (node (lf 6641530511650192507012) (lf 864785696924631068) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592303) (lf 139654083887200) (lf 4362592303) (lf 4362592303)) (lf 6912811049) (lf 3424567)) (node (node (lf 1288081174635470870) (lf 8486340030305348829214) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 745551) (lf 1112510067527876678) (lf 745551) (lf 745551)) (lf 958547) (lf 3408249)) (node (node (lf 101166412513444) (lf 1135006073687605300) (lf 101166412513444) (lf 101166412513444)) (node (lf 12618104422856248672278) (lf 120959567364166) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846119099) (lf 1144021519011135528))) (node (node (node (lf 4630618117) (lf 1144052856904466556) (lf 4630618117) (lf 4630618117)) (node (lf 16711622825) (lf 9298194943326812946490) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 738675006653104154) (lf 70925010313297) (lf 70925010313297)) (lf 3318163)) (node (node (lf 1253401) (lf 9150422815860589019164) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 1466380) (lf 17114325167) (lf 17114325167)) (lf 15906726115) (lf 3342661)) (node (node (lf 1581215) (lf 94569275064360) (lf 1581215) (lf 1581215)) (node (lf 7449747535) (lf 15972810764) (lf 7449747535) (lf 7449747535)) (lf 8389599349) (lf 3178881)) (node (node (lf 385063) (lf 1117002670294368328) (lf 385063) (lf 385063)) (node (lf 16711852185) (lf 140752387571806) (lf 16711852185) (lf 16711852185)) (lf 139105067049149) (lf 878307492533633076))) (node (node (node (lf 147336437276676) (lf 7822257240352062128152) (lf 147336437276676) (lf 147336437276676)) (node (lf 35738222026781) (lf 1144046259633373248) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 8117450201319434911804) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 120407060603027) (lf 1035913683048071196) (lf 120407060603027) (lf 120407060603027)) (node (lf 1614019) (lf 14765416540) (lf 1614019) (lf 1614019)) (lf 1080994218402152620) (lf 3539285)) (node (node (lf 99517413499043) (lf 9150422822457658785832) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430150867) (lf 108861986488346) (lf 14430150867) (lf 14430150867)) (lf 16980549813) (lf 107213927710748)) (node (node (lf 33538661720085) (lf 8486313017503677579310) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853147) (lf 1153006175592333324) (lf 14832853147) (lf 14832853147)) (lf 2089087) (lf 963877535526600768))) (node (node (node (lf 29139004497941) (lf 7895918118056491204636) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557138605) (lf 9371981927318366765128) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820014244) (lf 990900775847329862) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3326245)) (node (node (lf 51129237020685) (lf 6641584558137745408030) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687883271) (lf 1112510064172433428) (lf 56630687883271) (lf 56630687883271)) (lf 140203773485231) (lf 3178861)) (node (node (lf 8412526040113556504708) (lf 1116985074618466344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510330785989) (lf 107764756545596) (lf 121510330785989) (lf 121510330785989)) (lf 13872528070710259515448) (lf 954870333990141982)) (node (node (lf 516119) (lf 8412553066105004310580) (lf 516119) (lf 516119)) (node (lf 12839492374438441861148) (lf 122052099571724) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9408965512754617893054) (lf 1144024269602144328)))) (node (node (node (node (lf 1335429) (lf 1117018065000661092) (lf 1335429) (lf 1335429)) (node (lf 4362543145) (lf 9371846811632964010042) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424395685918) (lf 891794095449096212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358904001)) (node (node (lf 7822230220957683957892) (lf 1135001674567352348) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341883) (lf 1080990369707769956) (lf 8523341883) (lf 8523341883)) (lf 8120770601) (lf 3309885)) (node (node (lf 14966579355) (lf 1080969474288910366) (lf 14966579355) (lf 14966579355)) (node (lf 876635) (lf 1071978769118249054) (lf 876635) (lf 876635)) (lf 2007267) (lf 3539321)) (node (node (lf 12349415588) (lf 131953878990906) (lf 12349415588) (lf 12349415588)) (node (lf 14967038151) (lf 140750776959046) (lf 14967038151) (lf 14967038151)) (lf 70926889492573) (lf 109964250415176))) (node (node (node (lf 11074183301) (lf 774711505085333528) (lf 11074183301) (lf 11074183301)) (node (lf 4094124059) (lf 1080973874617188416) (lf 4094124059) (lf 4094124059)) (node (lf 6913040483) (lf 891797393983979546) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 153935386189844) (lf 864776896805077020) (lf 153935386189844) (lf 153935386189844)) (node (lf 8657575997) (lf 16577101844) (lf 8657575997) (lf 8657575997)) (lf 1941613) (lf 3195211)) (node (node (lf 1581209) (lf 1135001675372658728) (lf 1581209) (lf 1581209)) (node (lf 14966972615) (lf 103364025614356) (lf 14966972615) (lf 14966972615)) (lf 8389566565) (lf 878288798956634136)) (node (node (lf 16040583343) (lf 131955623821396) (lf 16040583343) (lf 16040583343)) (node (lf 136353804877976) (lf 846758097832804364) (lf 136353804877976) (lf 136353804877976)) (lf 141304224653501) (lf 1026927929504596020))) (node (node (node (lf 1433735) (lf 9150422813661565763608) (lf 1433735) (lf 1433735)) (node (lf 68723570860061) (lf 9371900862525073948744) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497681093) (lf 891820483728162884) (lf 130307497681093) (lf 130307497681093)) (lf 3162395)) (node (node (lf 981871590655615122) (lf 1144000075715575836) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 55531042054213) (lf 16577822828) (lf 55531042054213) (lf 55531042054213)) (lf 1957999) (lf 3539287)) (node (node (lf 95119098552453) (lf 900812290893873192) (lf 95119098552453) (lf 95119098552453)) (node (lf 14698569875) (lf 129752707727386) (lf 14698569875) (lf 14698569875)) (lf 9298276040562678857908) (lf 900827138327379996)) (node (node (lf 103916265447589) (lf 9150422825756193669166) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 891820483057057804) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634616894) (lf 131954483134528))) (node (node (node (lf 83417800140907063963435012) (lf 6641584557038233780252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139101174472861) (lf 9372062992111659581512) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143526567) (lf 8707863110767084290118) (lf 131407143526567) (lf 131407143526567)) (lf 3326251)) (node (node (lf 10537361557) (lf 8412471989217083588638) (lf 10537361557) (lf 10537361557)) (node (lf 127008023060679) (lf 891811142845382682) (lf 127008023060679) (lf 127008023060679)) (lf 9372026984762366017742) (lf 3309933)) (node (node (lf 6912598055) (lf 9150611973642008690728) (lf 6912598055) (lf 6912598055)) (node (lf 16443482325) (lf 122058407919676) (lf 16443482325) (lf 16443482325)) (lf 1153058410315284664) (lf 1144021518340046878)) (node (node (lf 1515687) (lf 9297996781644673400884) (lf 1515687) (lf 1515687)) (node (lf 139103053766813) (lf 1153042459476590604) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841345) (lf 1117009268907638868))))) (node (node (node (node (node (lf 155653) (lf 1135024766928781398) (lf 155653) (lf 155653)) (node (lf 1564839) (lf 1080973873811882036) (lf 1564839) (lf 1564839)) (node (lf 1135028616763703452) (lf 7231817312605183361044) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889590849)) (node (node (lf 117110136283283) (lf 8412471988117571960860) (lf 117110136283283) (lf 117110136283283)) (node (lf 7084401006900703232156) (lf 131955757416534) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1108016365720617126) (lf 3375413)) (node (node (lf 12684861589) (lf 94568603975710) (lf 12684861589) (lf 12684861589)) (node (lf 1646665) (lf 1112497972765573188) (lf 1646665) (lf 1646665)) (lf 9372022478413690945710) (lf 3309935)) (node (node (lf 11745419427) (lf 1117024660258488360) (lf 11745419427) (lf 11745419427)) (node (lf 134705007206597) (lf 13153992772) (lf 134705007206597) (lf 134705007206597)) (lf 17114833147) (lf 954870334661230632))) (node (node (node (lf 1335443) (lf 1135033563021803622) (lf 1335443) (lf 1335443)) (node (lf 12953526453) (lf 131953878368314) (lf 12953526453) (lf 12953526453)) (node (lf 1144036915530088606) (lf 999880487445594132) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 1157564759124410608)) (node (node (lf 10671562903) (lf 8486313007608072929308) (lf 10671562903) (lf 10671562903)) (node (lf 12953575599) (lf 1117024664419237990) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 3522881)) (node (node (lf 12819095707) (lf 8486529181489698734110) (lf 12819095707) (lf 12819095707)) (node (lf 1794243) (lf 12616957964) (lf 1794243) (lf 1794243)) (lf 2056419) (lf 3441021)) (node (node (lf 163834346553378) (lf 1116998272247857216) (lf 163834346553378) (lf 163834346553378)) (node (lf 14430150857) (lf 17180917840) (lf 14430150857) (lf 14430150857)) (lf 114852675792889672658419772) (lf 16107724972))) (node (node (node (lf 4764917767) (lf 8486258962213521129496) (lf 4764917767) (lf 4764917767)) (node (lf 855787295844221082) (lf 131954281021504) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 1153006175592775706) (lf 1876069) (lf 1876069)) (lf 3260685)) (node (node (lf 1515673) (lf 8412616103305648078876) (lf 1515673) (lf 1515673)) (node (lf 17248559293) (lf 12617932860) (lf 17248559293) (lf 17248559293)) (lf 200119438647396) (lf 3211601)) (node (node (lf 1351717) (lf 6862999535715749363752) (lf 1351717) (lf 1351717)) (node (lf 1958095) (lf 122055723565076) (lf 1958095) (lf 1958095)) (lf 7852433461) (lf 900827138058944536)) (node (node (lf 20401618984) (lf 138550008840288) (lf 20401618984) (lf 20401618984)) (node (lf 6376104027) (lf 1153002877057400844) (lf 6376104027) (lf 6376104027)) (lf 139104127525053) (lf 878307492936286266))) (node (node (node (lf 10134659219) (lf 9371846792941266337816) (lf 10134659219) (lf 10134659219)) (node (lf 11658900736126696767516) (lf 1144024264971386952) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 130307497435301) (lf 999906875724660804) (lf 130307497435301) (lf 130307497435301)) (lf 3490077)) (node (node (lf 15944730714125) (lf 9298194926834138529820) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 135802974158860) (lf 125908377215173) (lf 125908377215173)) (lf 13503584176538181550126) (lf 3318163)) (node (node (lf 125906229502117) (lf 9298059825442386935848) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132995510293) (lf 108862657576996) (lf 51132995510293) (lf 51132995510293)) (lf 2040055) (lf 1116999920441557020)) (node (node (lf 134702322458773) (lf 9150620984139798331438) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718605853) (lf 1153029265336860684) (lf 68725718605853) (lf 68725718605853)) (lf 141304358756543) (lf 963880284506996808)))) (node (node (node (node (lf 286727) (lf 16106913859) (lf 286727) (lf 286727)) (node (lf 2023591) (lf 1135006070466150452) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 7231970434992514236436) (lf 69825498701911) (lf 69825498701911)) (lf 14167680482238421467200)) (node (node (lf 117110136316053) (lf 9297915703657241051164) (lf 117110136316053) (lf 117110136316053)) (node (lf 9298010295745849426076) (lf 1117019159478976608) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6913040425) (lf 3522869)) (node (node (lf 990895282651873428) (lf 7379508364282998194206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5436416069) (lf 108863664291910) (lf 5436416069) (lf 5436416069)) (lf 17181843694) (lf 3539315)) (node (node (lf 15503515783) (lf 900818893063913524) (lf 15503515783) (lf 15503515783)) (node (lf 9003002017000365523092) (lf 130855037943876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816747) (lf 131954482937896))) (node (node (node (lf 1089541) (lf 139654084452478) (lf 1089541) (lf 1089541)) (node (lf 12953526441) (lf 1080989267377553466) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051153) (lf 8781641052375011262484) (lf 53332690051153) (lf 53332690051153)) (lf 1157564758855909568)) (node (node (lf 14429708439) (lf 7379535384781250838556) (lf 14429708439) (lf 14429708439)) (node (lf 12819325087) (lf 1144050660901109880) (lf 12819325087) (lf 12819325087)) (lf 876643) (lf 3227973)) (node (node (lf 1302685) (lf 810742502201393192) (lf 1302685) (lf 1302685)) (node (lf 1695823) (lf 14764703756) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 3408255)) (node (node (lf 15839232173) (lf 1026930677746794568) (lf 15839232173) (lf 15839232173)) (node (lf 16711868569) (lf 140752253354076) (lf 16711868569) (lf 16711868569)) (lf 141304224768189) (lf 900827139535339566))) (node (node (node (lf 1630343) (lf 7084360455804573614104) (lf 1630343) (lf 1630343)) (node (lf 1126004372998078618) (lf 1080990367291850816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 8117450188125295378468) (lf 7852630117) (lf 7852630117)) (lf 3227925)) (node (node (lf 10404369013426501156891) (lf 9371846795140289593372) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 565315) (lf 16577511494) (lf 565315) (lf 565315)) (lf 139104396091565) (lf 3342673)) (node (node (lf 10773348921001831055364) (lf 837761896110571560) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 184724396580942) (lf 90170288537626) (lf 184724396580942) (lf 184724396580942)) (lf 16712114357) (lf 1135014318682636312)) (node (node (lf 1532083) (lf 1135043457082949752) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 84667764260876) (lf 14967087323) (lf 14967087323)) (lf 9445872513899808129212) (lf 1144021520219095098))) (node (node (node (lf 14161240211) (lf 9298194924635115274264) (lf 14161240211) (lf 14161240211)) (node (lf 103916399599773) (lf 9371972920119112007752) (lf 103916399599773) (lf 103916399599773)) (node (lf 1062975421309026468) (lf 8707854102468317904964) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195173)) (node (node (lf 51129237069837) (lf 9298275991627431346204) (lf 51129237069837) (lf 51129237069837)) (node (lf 8412670170696942895236) (lf 98416223453204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203907735759) (lf 3514795)) (node (node (lf 8412526040113757855906) (lf 1026913080728879144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832804051) (lf 129753378816036) (lf 14832804051) (lf 14832804051)) (lf 2039929) (lf 878300893987373086)) (node (node (lf 9002839869819446395028) (lf 7822257255745224917044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718556701) (lf 1062958370958917644) (lf 68725718556701) (lf 68725718556701)) (lf 9445881521099734106302) (lf 131954818703432)))) (node (node (node (node (lf 9518817198302440767492) (lf 139651063988320) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3825639465) (lf 864793389479493690) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664186958) (lf 8117450179329202356244) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002305)) (node (node (lf 7822122132367603810436) (lf 94568469757980) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592287) (lf 1135043453861691488) (lf 4362592287) (lf 4362592287)) (lf 8121000009) (lf 3522871)) (node (node (lf 10671579287) (lf 9150422816960100646942) (lf 10671579287) (lf 10671579287)) (node (lf 876623) (lf 999907980940656710) (lf 876623) (lf 876623)) (lf 1007699) (lf 3424633)) (node (node (lf 101166412513444) (lf 864793394579767354) (lf 101166412513444) (lf 101166412513444)) (node (lf 12618104419007622332438) (lf 122059079008326) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9372081034554964132026) (lf 107214464712756))) (node (node (node (lf 2483200005) (lf 6862891440528599253016) (lf 2483200005) (lf 2483200005)) (node (lf 16711622809) (lf 1135039059975962682) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457348688) (lf 7305757414586021543962) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326211)) (node (node (lf 153933305790484) (lf 9297996768450533867548) (lf 153933305790484) (lf 153933305790484)) (node (lf 17114325151) (lf 974860) (lf 17114325151) (lf 17114325151)) (lf 16846266603) (lf 3162439)) (node (node (lf 1286297) (lf 1026915284315570216) (lf 1286297) (lf 1286297)) (node (lf 6375989319) (lf 17180917772) (lf 6375989319) (lf 6375989319)) (lf 8121131109) (lf 3277185)) (node (node (lf 516143) (lf 1135017068803883080) (lf 516143) (lf 516143)) (node (lf 16711753881) (lf 130857722298476) (lf 16711753881) (lf 16711753881)) (lf 141304224719085) (lf 900827139937992756))) (node (node (node (lf 17985282052) (lf 7896044216647034552344) (lf 17985282052) (lf 17985282052)) (node (lf 68723839311931) (lf 954873078608461896) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 9445615774628938547260) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 120409073885339) (lf 131951865102364) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630403) (lf 16577691740) (lf 1630403) (lf 1630403)) (lf 1135039063399415980) (lf 3359063)) (node (node (lf 125905692565667) (lf 9297996775047603634216) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698586323) (lf 10335420442) (lf 14698586323) (lf 14698586323)) (lf 16443547861) (lf 878300893853155356)) (node (node (lf 93091568025198314593337380) (lf 837765194645454894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 882808885621522444) (lf 14967070931) (lf 14967070931)) (lf 70927023824991) (lf 107215269396544))) (node (node (node (lf 46731190542357) (lf 711654509474201628) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472885) (lf 1117024662405972040) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 1153030364848586822) (lf 1892455) (lf 1892455)) (lf 3162411)) (node (node (lf 51131384569877) (lf 6862945487022662680606) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768226848834) (lf 846761400327438362) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 140203773452495) (lf 3195245)) (node (node (lf 8412526040113757855876) (lf 1134999473396383784) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121510330785941) (lf 108864268189756) (lf 121510330785941) (lf 121510330785941)) (lf 17249018101) (lf 107212987695134)) (node (node (lf 93696104730989123072213014) (lf 8486340042399976734772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492372788973043740) (lf 130849266335756) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2105473) (lf 116561319559252)))) (node (node (node (node (lf 1597573) (lf 1135032463510175844) (lf 1597573) (lf 1597573)) (node (lf 4362543129) (lf 8412670162993851039802) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612375) (lf 8117459186528457113620) (lf 140202699612375) (lf 140202699612375)) (lf 141304224751857)) (node (node (lf 7822230220957885309060) (lf 6862972507520915324956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243487) (lf 9150621013826612281444) (lf 4228243487) (lf 4228243487)) (lf 1621351947657871400) (lf 3350935)) (node (node (lf 1302679) (lf 900806793335734302) (lf 1302679) (lf 1302679)) (node (lf 1486246157188972610) (lf 1153043562411065438) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2007251) (lf 3187075)) (node (node (lf 7181131823) (lf 1135009372222488634) (lf 7181131823) (lf 7181131823)) (node (lf 14967038103) (lf 14764703824) (lf 14967038103) (lf 14967038103)) (lf 70926889492541) (lf 13087637600))) (node (node (node (lf 13221666949) (lf 6641584554839210524696) (lf 13221666949) (lf 13221666949)) (node (lf 94905178124558541550665754) (lf 9150485886046581620800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504023779) (lf 8191246166121964421146) (lf 15504023779) (lf 15504023779)) (lf 3383707)) (node (node (lf 10268893333) (lf 1080969474154692636) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705601592) (lf 12013748250) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 68726792478821) (lf 3260747)) (node (node (lf 105563720745112) (lf 6641611585233067819048) (lf 105563720745112) (lf 105563720745112)) (node (lf 16040714439) (lf 107762072190996) (lf 16040714439) (lf 16040714439)) (lf 8389566549) (lf 878294296514854936)) (node (node (lf 130854635823270) (lf 117659287683158) (lf 130854635823270) (lf 130854635823270)) (node (lf 1117010369560772760) (lf 882786895388639244) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224522429) (lf 131954483036212))) (node (node (node (lf 1433759) (lf 9297996766251510611992) (lf 1433759) (lf 1433759)) (node (lf 35738221977629) (lf 9371909869724328706120) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307497681061) (lf 8117459212916736180292) (lf 130307497681061) (lf 130307497681061)) (lf 3195163)) (node (node (lf 981886983952629915) (lf 8486529180390187106332) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11953940565910847266882) (lf 15973376110) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 69826438291503) (lf 3195229)) (node (node (lf 125905692598437) (lf 8412616109902717845544) (lf 125905692598437) (lf 125905692598437)) (node (lf 8043744303020015894674) (lf 130852219371546) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991351) (lf 954870333855924252)) (node (node (lf 101716973625493) (lf 1080969475362652206) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846119067) (lf 107757508788236) (lf 16846119067) (lf 16846119067)) (lf 141304358985967) (lf 1116999922857476160))) (node (node (node (lf 83418980840616371454885892) (lf 6862945485923151052828) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996946589) (lf 9372081006510169096264) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407143297191) (lf 9445732873716808532038) (lf 131407143297191) (lf 131407143297191)) (lf 3178801)) (node (node (lf 12684861595) (lf 8486258965512056012830) (lf 12684861595) (lf 12684861595)) (node (lf 8486466157489772093634) (lf 882803944261713956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9372026984762366017710) (lf 3342701)) (node (node (lf 11342766243) (lf 9298185926231953539112) (lf 11342766243) (lf 11342766243)) (node (lf 14832803989) (lf 129754989428796) (lf 14832803989) (lf 14832803989)) (lf 2056315) (lf 107213927809064)) (node (node (lf 1515671) (lf 7822284277342989189172) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 1071978764487606284) (lf 139103053717661) (lf 139103053717661)) (lf 70927023808609) (lf 1135023667417153620))))) (node (node (node (node (node (lf 286725) (lf 1144031966183538774) (lf 286725) (lf 286725)) (node (lf 1564823) (lf 9298059832039456702516) (lf 1564823) (lf 1564823)) (node (lf 138553297895580) (lf 8117261028144852451348) (lf 138553297895580) (lf 138553297895580)) (lf 70926889394241)) (node (node (lf 99516339658901) (lf 8486258964412544385052) (lf 99516339658901) (lf 99516339658901)) (node (lf 9298023808194401697964) (lf 131956696973408) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9076870067985174806694) (lf 3391797)) (node (node (lf 14832345237) (lf 131952939352094) (lf 14832345237) (lf 14832345237)) (node (lf 44535120453701) (lf 990899682174271556) (lf 44535120453701) (lf 44535120453701)) (lf 141303419363565) (lf 3342703)) (node (node (lf 15503515811) (lf 1144046258022760488) (lf 15503515811) (lf 15503515811)) (node (lf 121510330671253) (lf 120959433146436) (lf 121510330671253) (lf 121510330671253)) (lf 16980599019) (lf 107213658783784))) (node (node (node (lf 1597587) (lf 1144040762276560998) (lf 1597587) (lf 1597587)) (node (lf 12416622761) (lf 1135009369001033786) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530023070) (lf 1153002877057892372) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 9482770506747171700928)) (node (node (lf 14429659287) (lf 9150395794262824747036) (lf 14429659287) (lf 14429659287)) (node (lf 12953575583) (lf 1144046262183510118) (lf 12953575583) (lf 12953575583)) (lf 893035) (lf 3547567)) (node (node (lf 14966579355) (lf 9150611968144450551838) (lf 14966579355) (lf 14966579355)) (node (lf 1925315) (lf 13153894412) (lf 1925315) (lf 1925315)) (lf 2056403) (lf 3539325)) (node (node (lf 130304812884133) (lf 1135012670757371968) (lf 130304812884133) (lf 130304812884133)) (node (lf 16711868629) (lf 122060555403356) (lf 16711868629) (lf 16711868629)) (lf 114852675792889672658288700) (lf 136352529481848))) (node (node (node (lf 4765048839) (lf 9150341748868272947224) (lf 4765048839) (lf 4765048839)) (node (lf 1126004373065261234) (lf 1116998268757999680) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7315693667) (lf 8191345245313766752282) (lf 7315693667) (lf 7315693667)) (lf 3293453)) (node (node (lf 32437673631771) (lf 1080973872201269276) (lf 32437673631771) (lf 32437673631771)) (node (lf 17248559289) (lf 13154803780) (lf 17248559289) (lf 17248559289)) (lf 139104127639781) (lf 3244369)) (node (node (lf 55528894308389) (lf 7379508369780556333096) (lf 55528894308389) (lf 55528894308389)) (node (lf 1513262256791076936) (lf 129752305074196) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980582645) (lf 954870333587488792)) (node (node (lf 434227) (lf 139649520484448) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 846761396367736844) (lf 6241869851) (lf 6241869851)) (lf 9445872513900345131228) (lf 900827140340645946))) (node (node (node (lf 10403094675) (lf 131951596666904) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187757) (lf 8486529204579442917448) (lf 106115557187757) (lf 106115557187757)) (node (lf 134705543946405) (lf 1071964470836330564) (lf 134705543946405) (lf 134705543946405)) (lf 3359007)) (node (node (lf 33537051025429) (lf 1117024659453181980) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026937276696404162) (lf 12013142028) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 140203907735787) (lf 3375457)) (node (node (lf 125905692565637) (lf 9371846801737359360040) (lf 125905692565637) (lf 125905692565637)) (node (lf 12544200348022960848916) (lf 11006509092) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2089207) (lf 1135014318951071772)) (node (node (lf 6936804533563976614036) (lf 9298194936729743179822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057749) (lf 108857020432396) (lf 68725987057749) (lf 68725987057749)) (lf 140204578824415) (lf 109964249792584)))) (node (node (node (node (lf 286739) (lf 16107724896) (lf 286739) (lf 286739)) (node (lf 9076653869361316282518) (lf 1080989266974900276) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 7305757411287486660628) (lf 53332690001951) (lf 53332690001951)) (lf 14167680482238421270592)) (node (node (lf 117110136348821) (lf 810742501396086812) (lf 117110136348821) (lf 117110136348821)) (node (lf 9298023808193998979228) (lf 136355548954720) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8121016393) (lf 3359031)) (node (node (lf 1302559) (lf 7822257243650597011486) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 135802974240838) (lf 13490512069) (lf 13490512069)) (lf 17181843692) (lf 3252619)) (node (node (lf 1384489) (lf 98967590010932) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 140750642741316) (lf 1761367) (lf 1761367)) (lf 17114816731) (lf 1116999921246863400))) (node (node (node (lf 1409392645) (lf 1135043458626453624) (lf 1409392645) (lf 1409392645)) (node (lf 16711688377) (lf 9150611983537613340730) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 9445723839029763080212) (lf 70925010329693) (lf 70925010329693)) (lf 1157563659344281792)) (node (node (lf 14429642887) (lf 837755299040804892) (lf 14429642887) (lf 14429642887)) (node (lf 17114325179) (lf 1144052859924365436) (lf 17114325179) (lf 17114325179)) (lf 1007723) (lf 3260741)) (node (node (lf 1302681) (lf 900814494748966952) (lf 1302681) (lf 1302681)) (node (lf 5436465223) (lf 14898937868) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 3441023)) (node (node (lf 129754989961380) (lf 1035937877001551944) (lf 129754989961380) (lf 129754989961380)) (node (lf 16711852233) (lf 129757271130206) (lf 16711852233) (lf 16711852233)) (lf 139105067180253) (lf 107214061436974))) (node (node (node (lf 13355901063) (lf 8486313005409049673752) (lf 13355901063) (lf 13355901063)) (node (lf 1548349) (lf 1117024661869101120) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 990882084149657636) (lf 7315693637) (lf 7315693637)) (lf 3277077)) (node (node (lf 10404369013426366930962) (lf 963856088607408156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 581699) (lf 1466448) (lf 581699) (lf 581699)) (lf 139104127590573) (lf 3391829)) (node (node (lf 10773348927599102173188) (lf 8412553059507934543912) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 184724396580936) (lf 103364428267546) (lf 184724396580936) (lf 184724396580936)) (lf 16980549861) (lf 878288799225069596)) (node (node (lf 1466531) (lf 1144050656337707128) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 990876586591076364) (lf 14832853203) (lf 14832853203)) (lf 9335178535360133824700) (lf 900827140743299136))) (node (node (node (lf 7748434236364146507923) (lf 6198817663272125448220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021037) (lf 1080990367828721736) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099004218327990436) (lf 9445723865418042146884) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227941)) (node (node (lf 51131384569883) (lf 9372062967922403770396) (lf 51131384569883) (lf 51131384569883)) (node (lf 1026937276495052932) (lf 135799618797588) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203907735727) (lf 3539301)) (node (node (lf 8412490009117514285188) (lf 1035920280117837864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295916741) (lf 130852890460196) (lf 14295916741) (lf 14295916741)) (lf 8658034805) (lf 878307491057238046)) (node (node (lf 9002857884217955877012) (lf 7896044232040197341236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839492374438441861204) (lf 1153030364848504844) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881521099733975230) (lf 1117002671837872200)))) (node (node (node (node (lf 1106053) (lf 1035953271707844708) (lf 1106053) (lf 1106053)) (node (lf 3825639449) (lf 1080973874214535226) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 8781532965983954173972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358969585)) (node (node (lf 7822230220957885309074) (lf 131952939335708) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8523358271) (lf 1144050653250650208) (lf 8523358271) (lf 8523358271)) (lf 8120999977) (lf 3359035)) (node (node (lf 1302683) (lf 9297996769550045495326) (lf 1302683) (lf 1302683)) (node (lf 745539) (lf 1112511167039520838) (lf 745539) (lf 745539)) (lf 111830139851395718072385586) (lf 3449251)) (node (node (lf 11342758052) (lf 900822191598796858) (lf 11342758052) (lf 11342758052)) (node (lf 14967038163) (lf 129755660517446) (lf 14967038163) (lf 14967038163)) (lf 2072701) (lf 107214867365946))) (node (node (node (lf 4630683653) (lf 7084252369413516525592) (lf 4630683653) (lf 4630683653)) (node (lf 9150449853405299277976) (lf 9298276008120105762874) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1585337444088922204) (lf 8117414153830718210074) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3416479)) (node (node (lf 1261038683667218452) (lf 7379562406379015110684) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9371810785588751483038) (lf 2023436) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16040943843) (lf 3227975)) (node (node (lf 12953297049) (lf 1035922483570327592) (lf 12953297049) (lf 12953297049)) (node (lf 7449731143) (lf 84672327663636) (lf 7449731143) (lf 7449731143)) (lf 8121131093) (lf 3309953)) (node (node (lf 909359) (lf 1144024268058640456) (lf 909359) (lf 909359)) (node (lf 136353804878024) (lf 140753461313646) (lf 136353804878024) (lf 136353804878024)) (lf 141304224719037) (lf 954870335466537012))) (node (node (node (lf 17985404941) (lf 837753100017549336) (lf 17985404941) (lf 17985404941)) (node (lf 33539064504349) (lf 1080980472223924296) (lf 33539064504349) (lf 33539064504349)) (node (lf 6778560549) (lf 8117459208518689669180) (lf 6778560549) (lf 6778560549)) (lf 3490073)) (node (node (lf 120409073901723) (lf 1116978477548699676) (lf 120409073901723) (lf 120409073901723)) (node (lf 1728707) (lf 14899634270) (lf 1728707) (lf 1728707)) (lf 1135037413930598572) (lf 3408215)) (node (node (lf 125906229436579) (lf 7379562412976084877352) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698602707) (lf 120956614574106) (lf 14698602707) (lf 14698602707)) (lf 16443547829) (lf 878304192388087836)) (node (node (lf 93091568025198314593337364) (lf 8412553062806469427246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846151899) (lf 891816085010481164) (lf 16846151899) (lf 16846151899)) (lf 70927023726687) (lf 1026927930309902400))) (node (node (node (lf 46732801155093) (lf 9371657643955939688476) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115557073053) (lf 1135039060915486792) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449927751) (lf 8191345269503022563398) (lf 7449927751) (lf 7449927751)) (lf 3195179)) (node (node (lf 51131384569869) (lf 7379454321087469649950) (lf 51131384569869) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 882803943590625306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203773452463) (lf 3244397)) (node (node (lf 1368103) (lf 8486529186987256873000) (lf 1368103) (lf 1368103)) (node (lf 117112149942421) (lf 12617121852) (lf 117112149942421) (lf 117112149942421)) (lf 16712114361) (lf 1116999920575774750)) (node (node (lf 1515699) (lf 1080966177230372916) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441811996) (lf 140746078945292) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841401) (lf 1026937276360065108)))) (node (node (node (node (lf 1204359) (lf 1144039662764933220) (lf 1204359) (lf 1204359)) (node (lf 8120705081) (lf 8486457139288823463994) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 8191246162823429537812) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751809)) (node (node (lf 2080579607) (lf 6862999529118679597084) (lf 2080579607) (lf 2080579607)) (node (lf 8523341871) (lf 1117024664285020260) (lf 8523341871) (lf 8523341871)) (lf 1621361843396739112) (lf 3375425)) (node (node (lf 1564831) (lf 9371846796239801221150) (lf 1564831) (lf 1564831)) (node (lf 1695939) (lf 9932275724) (lf 1695939) (lf 1695939)) (lf 2007219) (lf 3219847)) (node (node (lf 163831125229602) (lf 900825490133680192) (lf 163831125229602) (lf 163831125229602)) (node (lf 14430036119) (lf 14898937936) (lf 14430036119) (lf 14430036119)) (lf 70926889361469) (lf 125357413204068))) (node (node (node (lf 13221798021) (lf 6862945483724127797272) (lf 13221798021) (lf 13221798021)) (node (lf 105016045559963) (lf 9298059838636526469184) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772475619) (lf 8707755000186771390490) (lf 15772475619) (lf 15772475619)) (lf 3178765)) (node (node (lf 1253527) (lf 9298023790048298139676) (lf 1253527) (lf 1253527)) (node (lf 12953575613) (lf 16577151002) (lf 12953575613) (lf 12953575613)) (lf 1639378441399517284) (lf 3293515)) (node (node (lf 303139) (lf 6862972514117985091624) (lf 303139) (lf 303139)) (node (lf 1695943) (lf 108861583835156) (lf 1695943) (lf 1695943)) (lf 8389566517) (lf 878300893584719896)) (node (node (lf 4362461225) (lf 1144031964640034902) (lf 4362461225) (lf 4362461225)) (node (lf 136353804779672) (lf 81369229328396) (lf 136353804779672) (lf 136353804779672)) (lf 139104664527069) (lf 1116999922052169780))) (node (node (node (lf 113261375897734) (lf 7379562404179991855128) (lf 113261375897734) (lf 113261375897734)) (node (lf 68723839311925) (lf 131954817892424) (lf 68723839311925) (lf 68723839311925)) (node (lf 125909316706469) (lf 8191246189211708604484) (lf 125909316706469) (lf 125909316706469)) (lf 3277083)) (node (node (lf 981886983818403986) (lf 9150611967044938924060) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11953868501719538221060) (lf 17181335680) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13503584176538450182222) (lf 3277149)) (node (node (lf 125906229469349) (lf 8486403086197690269736) (lf 125906229469349) (lf 125906229469349)) (node (lf 1744981) (lf 140747824168986) (lf 1744981) (lf 1744981)) (lf 1040503) (lf 107212853477404)) (node (node (lf 134702591025317) (lf 9371846805035894243374) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675162) (lf 990899676335603724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358985951) (lf 1135014321366990912))) (node (node (node (lf 99516071190675) (lf 7379454319987958022172) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100905971885) (lf 131955623198804) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108016365720846534) (lf 999920069864292432) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211569)) (node (node (lf 14832345243) (lf 9150341752166807830558) (lf 14832345243) (lf 14832345243)) (node (lf 7896134315035445444742) (lf 882808893070671932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8855513644349823500462) (lf 3211631)) (node (node (lf 11745435815) (lf 9371972902526925963304) (lf 11745435815) (lf 11745435815)) (node (lf 16443416773) (lf 130854501072956) (lf 16443416773) (lf 16443416773)) (lf 8523849851) (lf 878300894658461736)) (node (node (lf 2023609) (lf 864790090944610356) (lf 2023609) (lf 2023609)) (node (lf 138553297944788) (lf 1153043558988234764) (lf 138553297944788) (lf 138553297944788)) (lf 70927023808577) (lf 1144030866671910996))))) (node (node (node (node (node (lf 548869) (lf 125357412614240) (lf 548869) (lf 548869)) (node (lf 2023615) (lf 9371846808334429126708) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 9445426601454356086804) (lf 1826911) (lf 1826911)) (lf 70926620958785)) (node (node (lf 117108525703317) (lf 1080956280014962716) (lf 117108525703317) (lf 117108525703317)) (node (lf 9298023808194401697948) (lf 1117018059967332448) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8121016421) (lf 3424565)) (node (node (lf 14832607389) (lf 1144008873956327454) (lf 14832607389) (lf 14832607389)) (node (lf 4899528773) (lf 1112510067393658948) (lf 4899528773) (lf 4899528773)) (lf 140753663541484) (lf 3391859)) (node (node (lf 11745419399) (lf 837768498280611892) (lf 11745419399) (lf 11745419399)) (node (lf 134705007206549) (lf 122058944790596) (lf 134705007206549) (lf 134705007206549)) (lf 16980599003) (lf 1026927928699289640))) (node (node (node (lf 1597603) (lf 136355549569144) (lf 1597603) (lf 1597603)) (node (lf 12416622745) (lf 1144016568389992506) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915261587614) (lf 8191345242015231868948) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 1157564759124410560)) (node (node (lf 10671546515) (lf 9297969746852769595420) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 9298276032309361573990) (lf 17114341567) (lf 17114341567)) (lf 8255299691) (lf 3178821)) (node (node (lf 14966841503) (lf 9150620975343705309214) (lf 14966841503) (lf 14966841503)) (node (lf 1925339) (lf 13288128524) (lf 1925339) (lf 1925339)) (lf 2056371) (lf 3359103)) (node (node (lf 12617883812) (lf 1144019870012129344) (lf 12617883812) (lf 12617883812)) (node (lf 14430150809) (lf 129757136912476) (lf 14430150809) (lf 14430150809)) (lf 114852565098911132447113276) (lf 138551552737404))) (node (node (node (lf 1237127) (lf 131952939302936) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029082) (lf 1135012667535917120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778806341) (lf 9445723842328297963546) (lf 6778806341) (lf 6778806341)) (lf 3326221)) (node (node (lf 50031738724379) (lf 9150485866255372320796) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231151800) (lf 16577495108) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104396091621) (lf 3260753)) (node (node (lf 10773132748219717271556) (lf 8486313014205142695976) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1513262256791076936) (lf 130851816718356) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114405) (lf 107212585041944)) (node (node (lf 483379) (lf 136355549380728) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 882790193923571724) (lf 8255168603) (lf 8255168603)) (lf 9445872513900345131196) (lf 107214866743354))) (node (node (node (lf 14161191059) (lf 8486529178191163850776) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472891) (lf 1080989268317077576) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008066820260036) (lf 1153029265336959044) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440927)) (node (node (lf 51129237069845) (lf 1135039057962696732) (lf 51129237069845) (lf 51129237069845)) (node (lf 954873085387358340) (lf 1112496870032703508) (lf 954873085387358340) (lf 954873085387358340)) (lf 140203907735783) (lf 3440993)) (node (node (lf 125906229436549) (lf 954855486422417448) (lf 125906229436549) (lf 125906229436549)) (node (lf 12544308438262509879316) (lf 120957285662756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2023655) (lf 1144021518205829148)) (node (node (lf 9002857885867424759972) (lf 1144046258425413678) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555767837) (lf 990900775847247884) (lf 53332555767837) (lf 53332555767837)) (lf 140203773386943) (lf 1026930679290298440)))) (node (node (node (node (lf 548883) (lf 136352529055840) (lf 548883) (lf 548883)) (node (lf 1515577) (lf 9150620987438333214772) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 8117414150532183326740) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002361)) (node (node (lf 117110136283269) (lf 837764099160358940) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592315) (lf 138554572243040) (lf 4362592315) (lf 4362592315)) (lf 8121016361) (lf 3408183)) (node (node (lf 10551960982613777399830) (lf 837756398552432670) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490503876) (lf 990900781685899334) (lf 13490503876) (lf 13490503876)) (lf 1007733) (lf 3375481)) (node (node (lf 335909) (lf 131953476337716) (lf 335909) (lf 335909)) (node (lf 52232641470535) (lf 13288210502) (lf 52232641470535) (lf 52232641470535)) (lf 17114816699) (lf 1135014319756378152))) (node (node (node (lf 2483134469) (lf 1144050657881211000) (lf 2483134469) (lf 2483134469)) (node (lf 12416524441) (lf 9150620990736868098106) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329681) (lf 9445732846229017837588) (lf 70925010329681) (lf 70925010329681)) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 8486340029205837201436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 417804) (lf 12819226783) (lf 12819226783)) (lf 16040960235) (lf 3293509)) (node (node (lf 12953313433) (lf 954857690277511208) (lf 12953313433) (lf 12953313433)) (node (lf 6376005711) (lf 15838576652) (lf 6376005711) (lf 6376005711)) (lf 2007157) (lf 3539327)) (node (node (lf 1433647) (lf 131954818515016) (lf 1433647) (lf 1433647)) (node (lf 14295834777) (lf 130856782774366) (lf 14295834777) (lf 14295834777)) (lf 139105067180221) (lf 1135014320159031342))) (node (node (node (lf 13356032135) (lf 7379535382582227583000) (lf 13356032135) (lf 13356032135)) (node (lf 35738222026805) (lf 1135039060378615872) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 7305793462074738245692) (lf 7315693605) (lf 7315693605)) (lf 3375385)) (node (node (lf 102815008792731) (lf 9371909845535072895004) (lf 102815008792731) (lf 102815008792731)) (node (lf 680003) (lf 2023504) (lf 680003) (lf 680003)) (lf 1135039063399416036) (lf 3490133)) (node (node (lf 95119098552483) (lf 8486340035802906968104) (lf 95119098552483) (lf 95119098552483)) (node (lf 5839167571) (lf 107762474844186) (lf 5839167571) (lf 5839167571)) (lf 16980549845) (lf 878294296783290396)) (node (node (lf 1466515) (lf 1144052855360962684) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 999883785980035084) (lf 16846135515) (lf 16846135515)) (lf 9445872510601273245884) (lf 954870336271843392))) (node (node (node (lf 1220629) (lf 6862900449926877265948) (lf 1220629) (lf 1220629)) (node (lf 139100906021021) (lf 9150620998433449492552) (lf 139100906021021) (lf 139100906021021)) (node (lf 9003074083391570215076) (lf 9445732872617296904260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861)) (node (node (lf 33537050976269) (lf 9372080982320913285148) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 990890334245060628) (lf 1630279) (lf 1630279)) (lf 131407411994799) (lf 3309929)) (node (node (lf 8412526037914533249156) (lf 131952670408744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295916693) (lf 140748495257636) (lf 14295916693) (lf 14295916693)) (lf 8658034745) (lf 900827138461597726)) (node (node (lf 466967) (lf 837768493180338228) (lf 466967) (lf 466967)) (node (lf 12839366271999406669852) (lf 120952453726220) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881518900173848766) (lf 1135017070347386952)))) (node (node (node (node (lf 1204357) (lf 131956697751652) (lf 1204357) (lf 1204357)) (node (lf 8120639541) (lf 9298059835337991585850) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 9445615752638705991700) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358969537)) (node (node (lf 7822230218758660702340) (lf 1116987276057837596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341791) (lf 1144052852273938528) (lf 4228341791) (lf 4228341791)) (lf 6778593321) (lf 3506491)) (node (node (lf 12819095707) (lf 7379562407478526738462) (lf 12819095707) (lf 12819095707)) (node (lf 876611) (lf 129754385449040) (lf 876611) (lf 876611)) (lf 2056437) (lf 3506553)) (node (node (lf 12349415590) (lf 102266124894266) (lf 12349415590) (lf 12349415590)) (node (lf 14430134471) (lf 130855172161606) (lf 14430134471) (lf 14430134471)) (lf 68727732019293) (lf 107215270019136))) (node (node (node (lf 4630814725) (lf 6862900447727854010392) (lf 4630814725) (lf 4630814725)) (node (lf 1531963) (lf 7822320312737077985344) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922192) (lf 8117450182627737239578) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3514795)) (node (node (lf 153935386189846) (lf 7822284264148849655836) (lf 153935386189846) (lf 153935386189846)) (node (lf 1581121) (lf 12013699092) (lf 1581121) (lf 1581121)) (lf 16846282987) (lf 3162443)) (node (node (lf 1581213) (lf 131952939434024) (lf 1581213) (lf 1581213)) (node (lf 7449862223) (lf 90169885884436) (lf 7449862223) (lf 7449862223)) (lf 8121131061) (lf 878287699444989976)) (node (node (lf 16040452263) (lf 963886880033259604) (lf 16040452263) (lf 16040452263)) (node (lf 117661972889752) (lf 693635708220506124) (lf 117661972889752) (lf 117661972889752)) (lf 141304224653533) (lf 107214464090164))) (node (node (node (lf 147336437276676) (lf 8486340027006813945880) (lf 147336437276676) (lf 147336437276676)) (node (lf 68723570860085) (lf 9298113886230101524552) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076771388835266596) (lf 8191246184813662093372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522841)) (node (node (lf 837756402579759250) (lf 1134992876326617116) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1859779) (lf 15839158380) (lf 1859779) (lf 1859779)) (lf 1135039063399366828) (lf 3424599)) (node (node (lf 99517413531813) (lf 864783493874843688) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430134419) (lf 122056126218266) (lf 14430134419) (lf 14430134419)) (lf 16443416757) (lf 878307490923020316)) (node (node (lf 93091568007182266614972436) (lf 8486340039101441851438) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070875) (lf 990895278289027084) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634747966) (lf 1035935129564659776))) (node (node (node (lf 46732801187861) (lf 774711505353768988) (lf 46732801187861) (lf 46732801187861)) (node (lf 139101174472877) (lf 1144046260170244168) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526599) (lf 9445723866517553774662) (lf 131407143526599) (lf 131407143526599)) (lf 3309867)) (node (node (lf 10478164998020038606868) (lf 756691605259616286) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 98531217785703672605851654) (lf 1112496870435356698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773255855) (lf 3260781)) (node (node (lf 3154452519) (lf 1080989266169593896) (lf 3154452519) (lf 3154452519)) (node (lf 14832804037) (lf 120958896275516) (lf 14832804037) (lf 14832804037)) (lf 17249018041) (lf 1135014319085289502)) (node (node (lf 1564857) (lf 9150422829054728552500) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 999920069864292364) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841377) (lf 131955624009812)))) (node (node (node (node (lf 1335431) (lf 131956831969382) (lf 1335431) (lf 1335431)) (node (lf 8120639529) (lf 963872581281824826) (lf 8120639529) (lf 8120639529)) (node (lf 1144036915530088654) (lf 8707754996888236507156) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 141304224686273)) (node (node (lf 5838675991) (lf 7084360458003596869660) (lf 5838675991) (lf 5838675991)) (node (lf 8523341855) (lf 1135039062794535012) (lf 8523341855) (lf 8523341855)) (lf 1621361843262521384) (lf 3408193)) (node (node (lf 1826975) (lf 1035914782559698974) (lf 1826975) (lf 1826975)) (node (lf 1794255) (lf 10334978060) (lf 1794255) (lf 1794255)) (lf 2056439) (lf 3391869)) (node (node (lf 163834346455074) (lf 105564659777600) (lf 163834346455074) (lf 163834346455074)) (node (lf 122609976631495) (lf 15838576720) (lf 122609976631495) (lf 122609976631495)) (lf 68727329366109) (lf 126456924831846))) (node (node (node (lf 107763146588293) (lf 7379454317788934766616) (lf 107763146588293) (lf 107763146588293)) (node (lf 138001394393243) (lf 9371846814931498893376) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504007331) (lf 990876586591518746) (lf 15504007331) (lf 15504007331)) (lf 3195149)) (node (node (lf 12416393365) (lf 7822320292945868685340) (lf 12416393365) (lf 12416393365)) (node (lf 17248559295) (lf 12013830180) (lf 17248559295) (lf 17248559295)) (lf 200118431989860) (lf 3342667)) (node (node (lf 11208532131) (lf 783718700582027304) (lf 11208532131) (lf 11208532131)) (node (lf 16040845519) (lf 9932767252) (lf 16040845519) (lf 16040845519)) (lf 7852564565) (lf 878304192119652376)) (node (node (lf 20401471528) (lf 16107536480) (lf 20401471528) (lf 20401471528)) (node (lf 136353670561944) (lf 990873288056143884) (lf 136353670561944) (lf 136353670561944)) (lf 139104664527037) (lf 1135014320561684532))) (node (node (node (lf 1204243) (lf 7822284261949826400280) (lf 1204243) (lf 1204243)) (node (lf 68723839311901) (lf 1117002666804510792) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079493) (lf 9445624786226239815748) (lf 134706081079493) (lf 134706081079493)) (lf 3293467)) (node (node (lf 981886983952621714) (lf 1080990364875931676) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11953940559313576148996) (lf 103366105989132) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13503516619794991923246) (lf 3342685)) (node (node (lf 125905424130181) (lf 1080973873006575656) (lf 125905424130181) (lf 125905424130181)) (node (lf 51132995625029) (lf 103365099356196) (lf 51132995625029) (lf 51132995625029)) (lf 974951) (lf 1026927927893983260)) (node (node (lf 103915996881045) (lf 131953073061934) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 999906875724562444) (lf 1810525) (lf 1810525)) (lf 141304358887647) (lf 1144021520621748288))) (node (node (node (lf 99516339626131) (lf 7822176177757792567324) (lf 99516339626131) (lf 99516339626131)) (node (lf 139100905971869) (lf 1135039061720793172) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108016365720846502) (lf 1153042459476590672) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260721)) (node (node (lf 103914386186389) (lf 9297915704756752678942) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 891816092325429308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9372026984762365821102) (lf 3244399)) (node (node (lf 11342766215) (lf 1080990365681238056) (lf 11342766215) (lf 11342766215)) (node (lf 14295802005) (lf 140750105870396) (lf 14295802005) (lf 14295802005)) (lf 8389615675) (lf 878307491728326696)) (node (node (lf 1564851) (lf 7822320306140008218676) (lf 1564851) (lf 1564851)) (node (lf 121510666338460) (lf 1153052355081388044) (lf 121510666338460) (lf 121510666338460)) (lf 70927023611969) (lf 117660831187030))))))
set_option maxRecDepth 524288 in
private def p22080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4546208bf101d20c440654c2180060ccc1968d4d01c2308459480e901de2d4c2e78b3e9843308463e80f517e130860708c2117de03b40798bcb1ac62ef2610c0e101d203bc07a8c209a9b000c1968d9306660c4c5948b9d173e35346a78b9a9a9b0cac1898d651746166c6a64d93865a0cd45d04d9186a214b2383c7070a29363e066800d0345363611c8b5298f331e45a94c21987e358c6104d8b8472310a6c4c01f02d919a637586689b0f00c4226862e9b0b0fbc6bcc6db0d851bce379871d0d85000e0018b728c931c743244c3b85a230ec1fe4d6b86ee0ff261dc38306e2192a61cc02d164d1c5603080cc8cb3196438d86a68daf1c5436b4245839609125f5c3cb0801192e19484b5896e12d429640039af2000c5f58b8f0b2a0cbc5f4864b07a235ac61d80550c7a1c6c32c8c39183a359e0828c3d86f6101261cc311183f018411c80cc8c971654188840107fa038408280fd06ba015460e864b18752fae2ca8311079610041fe80e1020a03f41ae8beb17ca30646c28c3897d70cc41888d670b362fac60f8c3d1b0b0154325c02d00c218f4320871b0e1a196432580cd04ae01ea6b3c4070656047c6b34d8382de076c1064d818796359467684249aff063c5b14d7d804a0ca26bdc5e7084935e61898b27172a353c5c84d778bbe13fa3a6c74d02621d5a661c3d1198535d62c482449ae70ca46b8c2d70a5935be21683f09adb08ac163400380062e3a6b5cbe901d230ea6b4c35d07e531e611c82628c8f1a6c3234c5781d2015237cc37707fd000e37c810d065e0c4408f811518ae31e461d8be901d2000a36dc71d0db5359e5c98b97173235961e585b49ab70f2c21246f986262e5426086f90dc619145938b731ab601546a780e9005a03845c88b51167a173e03285ce9ac701941eb80d898f30c4c2608c789ac30d346afc1c31abb1a043644d5b8626351a214c5690aca10a26acc2010a5611fa68fc0e31a3d355e0d781a09aab04cc1df465d8e021972065c0550c7a1c6c32c82390195354e08f85b58bbe10922d5c5ab0b6a14b265cc18f1971000e37886f90e361b8c32c86450005351e6a380529aa303041bf80929a9f168407a8d4d8982325c02a42bf857e0b141064d4b839e07340144d4980a2351e64b84c09a8b03c45a14d439a7a322a340c6e30d01350608f84209a3b00c468e4d3f80760e141734d3d823604741064d3b805a015c69ccc97097d34de37186f8884f00f41754423884e0c7c2114d3586420c9c21044e589d613941944cd98aca0ab466c45ed8aca17b2699c231032d34c60e48085044e07a2121c1cb0485325609e8c948d7f1afc18d4d2f8d521b0a696c03100a634ae1a38d298c8e1a6c36542438556090a693c71d0de534962a485788477071c062823a9a47071c11d47278e521c9a690cd1b00a5000e028800301911aa638e86a89a3f018402880c9193218f268ec05105ba346e323869b0d61346608384009a2f1b8438d86c08d471a8c35287248d0f1c543434d1580ea075234ac7290d29344e0758c029a2306042404d0f80e2343631a81d499af158c66b42ff838e0a5c062855b0442027417f4d0b87321082684c36b0a59341e08283fe9a0b158c1188cd69a070ac427e4ce98a9a33a2680c20303ee065a2bcc563046215e267fc5630af133f6060809099f708ac333c2a7058d0bfe08781f305fe199a345c0f3179918e631c868a83ab07140ea4cf98aca160c2f446cd8e421b3267bc1c904e6088c2a881e899b7159c66d4cf58396163c1254cf380ee0f9c0628c0499e31a84389c7150e2533be31b871683db07240f64ced8b06171a675c1c9044607a2674c4c70b8d303e2a684c708ce148c2e24c01980203ac6074ce78aa21722672c6390d45338e06080928ca71c543294ce18ac6151c66d81f90af1337e2b1854b045215e2369c075016918ee369863b0c9e02d266ec6850ca1336e21d84808d0b1c843424cd98b1e17b2346c63b0d1a07ca31ac6850c6a194405a4c9d83e632743274483831213a42414cd78a8a15e266ac527041919562c1852c8c6f18dc32a4cd3839615942c7852c83cf07240f341eb839207aa668c4a50981333e39486d2999b160c2f54ccb96522c941828b268c9b1c0432645cf87a203620f2c1c903c9172e2e785170b9533260e585890491331e0e58242998b153c2e644718ace061421f847e88d711ac28c84709553293455485f91555330e082838507fd33062a98466997f08bc0cb46ef87320bf2318c6310ddd1bd637a86ab8e1a1aaa65ec22b032e1a4610182c685ff1c54348419985a60bfa0cac19503f2066265dc189087611fa65cc02f00a632de0df8cb58c7e1c7433e46738e3619ca317c0530c8218bc35582de9967113425f4cb18c8632be38086dc8cef18c433b4cad895e0ca2655c6af0cdf1b8c3374ca987a614b233ac71d0ce9329e1eb8328992b00bc64a8052994b12a40da819e994700dc0c7845502951ace38d86b29943129425f4c9f83e61a0c64ec7290d19326e339871b0c79326638d8658992f1be43718644992b052c336c6410e1a19b20f8c1ef03e20aea649c3e50a761692374c6eb0dd132461a78390991f159c0c0820c991b0ab42c7824699170d0c02e4c8983121212643caa30916260a642c48914e502961d080a5077d320e0c082f9090132060a781590051) (ReplayFast.packedGroup 6 0xffc20283c10b2a3a2e31986f1098139e61e58e789d130c9c2684e8781fa0f441ff438986d60de47114375896612c4061c38906e902f606180bd0419373e19f8dce9d0b19d431f84a50d6e015402980c7000a068a741c0f902323562710c4d709a21614710437186e214b2338c6710df53a062ef84229cff16dc1fe4e7d8d36037a73dc6b50d8939e61a084209cef12fc64b80529ceb34a40294e73878a1ada6eec11f1bb939c601680528c970b4c3254cab827a00dc22a8ca319560b7a737c4af09fd399e2aa8e66829704f40a54e6d80c60832735c5890195399609e80371cc9385619a8e149cd30f541e98e5c9b8712946e184be9ccf058c0f34e5986fe3962325c33b0c95067e252819e9c67037471980d89ccb37f46558ca29cc70e6423f8300855b163c15685ea9be700d46f94e618952137a72fc3db07b2397622c845f0a59396e1bb8e59861a366272bc33709bd395625184be9ae716b47118d729ca715342344e51866e18ca659c4a51965393e11381e89c9b06dc0dc820c9c9718f435986450cee35d40058ca49c930d041944e4787960ff21cfc067073e0d6a722c1550051390e09f820c81930f240644e418952067a71fc0470092083271ec03d07b60f646da82ec8d731b3c35c46d59c460ca2366c34f07220d9c36686d49c7700ec1bf8d989c73007c0b74e2f85a638ba71bc04f041938d61ca835a870f16f41c38402994f12bc6534e3385561a6a6c9cd930a5938c62318d529c4b38940284e2f895e36ba716cd1b1b6138ae19a847505e538a601884551c4f014c712cd1b05bd388e2598e21896214b270fc3c107e538760b4816d08c207a270dcd9d0a5a12cc1944e198926222270bc2d10651385625486b69b27019c1ad409b88c6364a04ac09b002e0252709c4ad0341348669082dc9c0f118422d8e069c23045402e4e0f898a0ca2706c3d90a5936562de85ad1b3a36542964e0b822a36fa704c03902da008c0494e079b3a10041ff85ad1a113816154869a9c0718fc6dc4e0181e20d8c68e4dff807635426d4c03d08c636a26fec3071be937ee00582f69bf316cc2964df78b6e133a64dc02f027a015c64d8ca49beb115416f4df386c60b726f8c01505d137be31e80569bdb00f423182ec9bd737641724de9825601726f3c2ad0b1e17c26f2c43b08fd378e30785c89aeb0cd46ba4de1835e06fa6efc37f05d937761a084249bb712cc2588dd986da0df42964dd7878a03326eac64700a1374e1ce80ae9ba3153c2e446598cb237326e7c5df083d373603080e70191372e2c882468cb319646d84dc9827a067a653c33f194d371e2cc84c09b8b129435b4dc38c661bc26e0c0eb00a936fe07c8d589b7b18f402a4dbb827e00a21bac3750a5936e6078802d00ad36de01d82ec8e6703e43994db588ba11942964db186c60b826d0c547087611a26c0c0391b6135ee1e287149aeb11d417b4d5980ca03626a9c03b070a0bb268fc4a50c6532461e4871a990b02ec05f820c98430cec17e4735867a012c02e473380ca024a394c58f055a0912390c02301211c7e1e5833f08491c7619f8d808c5f00c431740a58ad2029238dc02d1a3d1c361968da08e170d0c61045b5867e16d2384c3431aa51c1e19f8d7a8ddf0ce437742dd85960b72170c2cb05c10b6e16582da85bf0b2c16f43918ac20e42375c561192115c62ad8570872715841c945d98aba17622ebc55d0bad0bce16682f285ef0b3417b46a5890e32120e9c1c503a5075e0e281d685eb0b3417a45cf81f2173a34dc1cb1ae9195e352865680271a6c00946798d3619e2338c69b0ce1198634d86608d6f1c7435b466b8e3a19aa367c6eb0d9d198e37586628e031c8438346e38e421c7a332c7290cc91b8637187348d331b8c34c46bd8e021cca35ac70d0d6918ce38d86328d771c6c37045158e16145235cc7090a290c6e35d831a8d6f1ae418d468f8d7a0c6a319c6b7063507ce34781f2802718cc0094d118ace3442666c5651999109e16884268907159c2414cfb8c3233ea65dc56719750c06169830085f70b4c17d45e98aca17a2125c1cb049509260e582488be315942f845eb8aca17aa1adc2d506b517be2b285ee80db073c03641e9839207a2240c567090132262b38c88890b159c242447d8ace11f223fc56708fd0bf616982fc88830b5c22042e585a20b92176c2d105d90bae16882ea85d30b441744c838ad2320a1d0c56907410e0e16883828a4314846ac4d3f85a234fa6d9c61b1a0936c610680bf03b602421c1c03d070611941764daf86760ca26cec3cf1b39361e1658d869b5b0b4c1868d3e9a170ce46854dab863e0ffa381c6e30e0536a6168837705d9369e2528d3a9b4b17542704da386820f2c6a046f58dea12fa182c30500620d24361863f00a1368618483489b3f15342e342e785a20ddc01e82e682e716841f8416b82e600640b54d9d879a14b2349c1f30d4a1a4a32dc71d0cb5366e01180969b330b44173463f8e3a18fa6cbc15b0329365616a83289b270b4401e82e898a731442cc8c52991b072c6464d658fa61f7c2fd87da8dbb1b7438086ac9ac70f2c1ff4c45988a2fdc0768bce988b03a407a8c448b9f04542e74d4d8b1a17b2620c053196a070a610c5e1037213fa123c1cb0556091a065c1cb048d000e00180cb065a2dd2065c00306660cb4610810d023e)) (q (ReplayFast.packedGroup 6 0xc8426a4fa38a2e148c2364fa18ad202ac1064f9f8b723a827cec4551f1d3e6e2e1810717d5369619b8da49f333df43604f7585be34bc74a4659806a19627b6c5431ee9168e30185a29337038c4cd4a65842a2992752c5311d493ac61978eb09cc70ce4731400f8022003a6fec0371bf938061658e009b6300d46d84f65842e3db2757c2951ec90a6614c8eae9c6b0f4c71a4d7b81ce35ea37ac6f505bd049e1a0812705620172534c55114d13e5e25481a29f2b0d2469782de9e6f19142548f369d930c2c7644f9387a203f42004f918b2a100a7c7c30b05be34bc74b4f8d86163a5a20ac3c308293e2e68b84168aab15542334f899cea3a52681cd0309f13cd601c8f349c5b00c47168db89f0f10c41a54f85990a28aa68ec2cb1a393e0e07d823d022e035a08cc11907ae03ec06c4f819b8a1b0a03ec07d00513a561978e949ae30b546b84f7f80961bba7bec2cd07860ccc3194ddf8076377a741c3d71d053a6e1e880fd0df11b1e1e183f287df0fbc1978caf0d8d372e74d8e5c81ab03546e54f7b87320eda702c18f029536ee1368e048a030ce419f847c89f7140419084fa89ef0b4c0278dba89e313c427b83289ef315040ea4f77881a3c5a7bac07707ce212a727c5570116393a7b9c37b03d13dc61d880909edf1a5434146a38a7a07522d1c21d0a62094c2bf82bb0d46168a7b6c53703a53dae2a881e69eb3041c7ac4e378a6e38da7b4c57f1a453d9e15885ee9ecb17e47b1c57d0bb13d8615484fe9ebf34dc66841a18ce632640d0819d063200340664f5d8ae21694371871099e314c46784f5b8b56189a7acc5bb08013d5e112855502ba07aa7aac4431c493d4e11481e89ea308a42a581e69e9f12946a44667845a185c3334f4d996a01527a5c5470af1183615c859d0c1908660df821903813d2607a80549e8f04f46524f458b8214b27a1c04b00513d061ce847b04193cfe192850284c70ae41314eb389523aca271c04b0d92138c381831909b9044e1e281129af335e41f84f3d854e0d042f74f3b8466335a51dc5ff1475362600a8d8888e3007c2388198996f137c382c6790e090c5e21d847c862b32dc02a42638b3a098a007c315001e0c5c08982391e73197c79bc6770345044e11c80ed019901a6034811301b13cd60ef81689e67040c161828c996332c402a4f3188c2116c2964f2f9d8636e2271c33d0d921b0438186bb082e104c086838d00ba0c040d7847309c53cb608f839900ba0c0421181af08e617442714f2b88560cbc1a54693838e0a5c3494f29827e3602793c343009611dc0cc4ee186620d2a6bec3db047e35f2347c30b1dc23bea18dc4a504720c6c347865d0cee03340068ec09e4b0ddc1724f238b2a12f2790c2dd0dba0fb278fcc9f1d553c7665d82e49bab0fc436fcdd50dbd1bbe169830d0ddd3c6e0258f1985a61bba768ced100a90da61e58e7e86cb0da428883648da708543694f1781421baa05cc3e50a760da2059c0b903de02ca71bc2170ae101360268e369a5334a477242098412065a4c9c239132536be1e586f89b3702941da4d2b8046006404b48b78072366c0b8484b869e0d9a363c6c7068d20d645b883500e6212a4fdcd2b00a1212e03889fa906b212c41a485f85a636ba425c84b00ee217a78ac04b067a0bf26becd7d01b93c4e18682e49c73005471c4f118072025c787c02302dd3c3631f86c31e170c2c1a448b7906a227c03a88b69deb042404a45358a6a15c24c4cdb5007a0bb24c3c9871312223412788909313261c12882551311266e030802d1dea03324c3c88f130e096c4c949919e1626944c8824f13353c2e785899304ae2622785c25304ba261a784c40d0d993c1e01880529e0b3bac5c14f03820e3c062dd84049dff18fc77ec6c306913bee226830b05bd3be62828ea29c4b00c47124ef7815200a277ac65d0c86015a779c327063e159c2b285029de318e428a4eef88161baa776c7270dc93bae18583091701285e1308255142d3b8669783489dbf3b8476f4ee9831e2daa773c3270a0a133a46fc48f11bd34860188d209dcb0cb41a44ee3864e0c7c54fc5670aca13e2515c039012118be165862e941b2a7c5158257141939b601c8095012607247364ee19dc2260c24b8a9c9dc3126424989769dbf257c533849514e53b761d082f9077d3b6e25183310c653b661a684bf0606110c1754ed7821a0e3420c4ed582060b0c09d4ed381e236e4768ccb107dd3b3e1e283f09d9b0f0c19786b69d970e9417e4ec98c821aac16e8ec786ba101203dcd7b00f6095c1f94dcd878a3732762c6dd07e53b0e694834a9d8312940d14ebf9a5e0b7275eccdf02d13aee2748eb9831211fa6a5c3d701b5060e0148d4b030608322c2c5850b0e0ca272cc03b1cb13ade14e85d69d6b005400f81709d6706d40d04eb187861a3a73bc02f089e39da757c5811a453ab62be85d69d5714ec10d825d1a293aa62fc8ea7852a0aea698c4e70bdd29be14982ba94d309fc6984a65813a1b4a123c0cf048d2576532896112ba121c4ad4a6594d212542478a6494d329bc2458a689d4b0a4c678c603043a15c467882ba9d4712bc2694ea18b0617b26b7c3c31add3a7e1e58e9d867e0ca274dcd9d0b5a0ff274cc02f00a53a5e19883489d2b10ac1a24d5180ca3542749c2b30be13a462ca83fc9d1f12842ca84d29d1b) (q (ReplayFast.packedGroup 6 0x2adc8318abb0e3604346459065835e32e2831c1cb039e045407d80d6a0c30694142505f8902140a82ec1c9032e05a282dcd27194127d612e825313e9416618c83f2a057072c0e7902a9cc71904355830b1bf92c6629582011cc62c6279bc5df0c5127ee01689fa915322f412b88a8814f0f44053400d8062015c79b863d001a32640894e55992e39527f4c30b170d08fe032823f1fd1415e1bb8e470d6a0b9279ac03d1cb510f621e847e9e470acc39a4dfb861237ea69ccd3900a93a462318dde8e431c8479a4d7386f638d472385bd1ae537ee1778fd5170537366e68b1e8dff0e0c01e82ed0886117425e8d9d1d210e262db8fbf0712133a35ac4431e45137e251833509be1bf437f86750d6a37ec0cf5055800a067a829ce2320853e5e11b8fdc9c8300bc02b4cb7895232dc7204d759dca39ec6ba4d178f2605143ce44199a2e106279cc13d1f2d1c561e480e5047204f42548f390e2941460718c34a03b15a41dc4c01980203a407a8c049a370f2c2e18d1a9e8b12a480e45b18b623d1266ac8b911ae17e446c451f8a3e3352827c25d11314136761805294e70dcc033809292bf29cc536848f12bd3f2e7e58b4d01c62ce261ec1030b8630f208bc105022d3c0613d8096830f0dec78041838306061c1064fc58472412a6c9cfc5174a10bc5d5401980460064695813301310e1e1c384030b5a364a825c3110626363a824c3cb1a0d1b7e01880f50dbe41221fac4310b3a0fd2824c59d1add411e0d78dc8a08b019407c80909f673ecc16f50438b8613526acc2a709fd03fe07f8d589b070374035852c808f00e47f8801f008e360a820c7270bb130fe07a80e9187d360607c8d809f533ea4321503f99be05ba81eccaf07e540ee0118019013136fe07780f5185936060328d80822f0f44034810500720f446df8065022d40e62b185650c553d0619d862d0c5215dc2f0804d05fa3d040cc50379c1a037a75fcebf069140d634d87290c5137be0608720834308e407481a11bdd34261bc8d089a3700c41fe840106ba038468d4fd983be3f62819c3311f814076071901d1bdd40c60be8d329e030424780502f86f63b72816c10508093f7607e83d11f993ef6060837b1fb91c7607885991a91129e253871c99670ccc7de471d8e3a2e7a37ac2d7028200a2253c6f50062014c6598644878f129c1e38632a0570f4406f471d86161c72814c54d08dd3bb62ec8eed0869405e19890168e3b1bd46c3871c9ceb041c202471d8dea40ac38e803120511c760188e75067a012c1a4832f0e3a2eb2815c6f50062407c5ca502980a618fc3618e971765409e1c583baa04b19043558dfc8d1f00c434750238062407a810c32d1e1b00c47868052a03f39d47724659878a196280ec3371f79406e11c8eb2a0330d0408f805c8deb1bd459450178946137a80ac38d021a1052809c1db012940462b485650845403e2d084c28deb0c2c37a500d8d6e1bf2805c04b0e393fb667b816e9fbb04140494d438372350a77ac11f1de93bee08181df01291c761cc811f08460c0427a805c8deb2cbc38e86f516411c7659782cb0e3a2cac77d8b1d1fba012c593832d20163fb4596500b96562cbc1658e83163e0f140258b27065a3bf27eecfdd165a0cbc7f6c3c31f023a527eec341023e3a0c02e8b1f1fba0cc41968b31164e0e6418084f508453f761e28efd9f020d2277dcdf30d561b1474a8fed06923a5c5968431065a2cc408f8b33164e3bd62ef839908451c765978efb0b9e041406080391dea0dec58f8dab080a024c04a801d03c61c74596832f07923bf41658dc48e3b047c1e5871d084a04ec093861319993bee5978b1d006a3f7477d500985460b1a803c5630779401615181baa007128c19a8632a0030a9c2f74e3586de38d277ac37b1de93ffe23d83009c6b019c71a41b18e0206c27fec1410881373e1ca8dce9097012c1cc83008d730d3c35c884a9ff71b0c3548dfc9ff3128c2604ff78bca164a7fac02302e11a3e196868e9b870f0c6e14ff384f605ba7f8c1c9039a05ba7f7c4a51ef907960ab822504f607927f6c03506c63ed27f5c5df0c5535766ae81be9bfb00dc6fa4d2f8e1a34bc6fe41f388ea3f5a0d8c1b1036607ca7f4c0ff01b93f9e2218ca09fcb11d45364fe38e063f5a37ac44d006e1a3c18986f486370f14076831a85530aa40dd4fd789523f5a7f0c02302d13bd60ef8ef49fbf06e439a4fcf867a3f3a7eec6af196734dc6594fdb836a13827ecc06501fe28aa7ebc1b509bd3f561838b8e8b833f4c1ff85c11b393f4e200840506f23672722c1671c893f465cc842f17250c9e19384d29f9f159c2b4804b06013f3608a80da9f9703a40778b349a37015c68d82dc9e6f00c407482391e6e015a7e4c3c507862d5a7e3c331065a2e5a7e2c42b08622ec27e1c32d065e2e4a7e0ce750691390609e8e409f7f133c19383fc9f7b0f243194e51878612a472843f587e20fd418882d9068d029e0e781cb01b9028e05380a314553eee2178346820304042e18fba9d93170c08380311d92014a7ddc3d108013ee603280ff0072077c04c4e0d87b638327dbc443061618ba7d5c63f1f553ed616e8fb39a5e0d327d8c023018228aa7d7c32709a93eb61818f189f571b0c7954fa9995e35ba08bc11709ee3602028cec300a13e9e00d802702d13e960ec816a8643) (ReplayFast.packedGroup 6 0x35a62ca8d68a0ab0d0408f8d5a9fe30c345744933a0aa014a234c4690a5712e483a4469962e14ac28e89330886119c234803d1e862b2456686f399421bcc386493383ea08040cb84a712663fc401e8ac4926707d4100819720c606a4499844f157d42062468818a0eb0cac566468d883a0acc05585ed0a4a0e8214dc29b013a1a3236ac45f0da9363e6c7808918dd414620d8d4c9fff13f42f54f3f8bea2a4278bc8e5110e12644624f0585aa0b44200838a91cf234c47388e49ddb164c6b84c6b854e17b252bc58d195125ce5e38bdd01ce2eea45fc973117d294e7428f0492d325a4635497392e60fac1f38a6092e7295c1f48a5292d3113c625496786720c3a43fc96912ce0fa41f2887e92d325a44b983e71115386630085f71399259e4b3888099fb0c8c0144c2d985a03ac0738bc2985b2fe40718c2c990f0c9426a4c458afa103c14f8eec84770a5c11d4c01881e0a7c7b14bbf8ebe00a246ec759005121d65df887511b92efe5df8883090e22125dfc48f092a236a5dbc31d1e7d2dde24a8964919f18042fb88ec90fb21f446784971c31233e46e84991105230e240849290fb21f446146a58d4a233a551cb55165603a45bb496792ce0fac4b94a9d988a2de254ccb7f16f210bc5ba48ef8bf623ba46bc8d511ae17d446c4a6d809e0cec7ff48e78c02239a533c32307fd1a2e3458a67180203c48284a678d1633f24c1c4111e2d166e2cd8c5316f5166e2ce859b18d522fe45f88c907ca23024bcc239111d257e1688466918f231c4af848d093225fa4aec4f708fd237e47288df110d2336211808916f1231e4af8aa30922260a352c6a5119a29b2345c8c70d162edc0768bbe8d17039434548c781de300243ec87d092a231a249c95d12f2122424b8493130125e6533848d092225e2533c97509322a6a467ca671532123454e48cd89262a8a43ac8e109162222439d075190e2a72438c3eb07d21fca044c08910e2233420888d890e3103c20688ce811321cc438840b10e901f6044807c82f705fc0bd507f89da06ea25bc4b7065141f633a8dc520f706d4008819e9ed7055c7b5417b82f600a283cc25500e23de272ac58b0bd139461658e50995b0d0c656414d9caa01520a4c14d000a0522523c18f16cd282e505824f148d41de294852307b941d683a8977090e25fa83ac495091e2a62338c14b0ce2328236ac2d11cd21b52824c37b209140ae257833f1c2d409670a86c29633337c1df49fb81e227ea25ac4b51631408e8128e40a0170de47234f738372322a7b5c2251ed527160be9022937b08a47b949bb8392089410649078c1e33e2481c61520d1240648089bb120610444e24901937a24042058906937b103420789bc9553402c554902b14a1419e025901896bf063c5af500b8ba2419a7dec5fd1f7932ce1668cb29fab0ce48054e8586163f522d1c28f0b4538561668e14994b116c6524dfd845a3a122a1c5431bf90e7e1e9839e962f0cac58b4f2d86723cb2271c33709c541ce2c58328a0e318fc74c506f87ae04942da4d29861234a402a506d807603041bf8732a00710345bc4e578946395a76cc2cd20053b4676886450c7e0d7469b86c31db13f8e19884750e1a3f8c3644ffb86163fec7854fb3806e0c2c22a8fb28dbb0b7c36e83f0994b050423b8ca4a0d713e46818d4c950306d465c4a7f89d232ea520ca7f148217e45404ff39fe605b2834c4ed056217aa7d4c0f11b7216647d450679552419c815c5fd2055419e2fa8a4ea057180c5565023855e3e827dec5f50bf6291a277c22b201110f62778189087908fe1ed823e870f36741c34e7f8b6e100269dc0ef1a750e261bb838908be11646ce8e7e9f3b0e148244f458dde005472d4ef9824a1092765c5b91df110fe0c2843f09013a7e0ea80f70cc61a22742c62119fd37f610a807503ad363e47488e50bf6234a68dc03903be05c267ecbd71772039c5e24ca58962110258dc3ad1d952c661688e9e9627118c01e816c81530d5c054806c8cc3198433c8d8e961f0d742134aff8c7e014c0038e8495f300bc73b83131f812ba6025833d033125f608280c112f924ae2398fd686570cac4958ac495bf07240e78cfc95b7073c7de4ad79d2e1b0c7e0867514070014652497d86f602524adc5c31ce90cae56b892b06562b6a0e6c1cd039200e40b7432b840207d40cb830b039a072c0e4832b007205a40b78f43034a1324266830f1406285453a825715be408c57f432b8a5614742368abf040207d40cb830b0a4e07fc01b8dfd08aa3e7435786ab0c621b141a4834d06560cbc0c7897712b6127c187804b1632141480585ed163617ec4be4adb95ae2ac457c830b15b62ba257ccab106162be45748fc106760cbc8058ad495b72be4165820103fe012c0dd87352032045455b8ab115b62b547a28aba95f300d455b4ae98062014c7e0901f0c8a18f41978ae90cee32645898e01023e2c3c8158d1b15f13d0e0e681cf05a63d0a053c0fd014d3f162578e9e9cc7398c74c4af995fe2be40748fc49c0b110c702492b92560b440e681cf0052012c56b8ab115920c2480f802f005a2afc7488ab6a0c7063c55f505d840207d40e6905c92572b5c01e8abf156200ec55b8e990c8a19dc0fa82010322072409e8ca515b6418c0d38ac303a2063c4955063895e0d0c70b83c1156200f455f80150076)))) (q (q (ReplayFast.packedGroup 6 0x83c305c48f1079083e04e820f13f2179630083e91eb914960e38265091e252a242c48f10f5095633f88f2841f33bc300848f12a5043e04e810e838f0a9c30c8d25058e071c09b813903f6199c28585830b16163428b852509d61794194885f004a006c1d080911e0a0ee20ebc4e71a62121416983390651071e15386191a4a33ec09b813902621ca4163820f0cce0adc2f690690bd6101c6a584e7038e075c4218443099233a45f5860b0ca22a2c50788e110d2249c55383e904aa14f406280711d3d1946328883b04b2095c451483b96fe2dec2cc8601186a247c06288d08ca3238c49489e50ca221aa12ac25504ae238a305c96d128e26044368866838f186467d87290cce071c30584c90a191af614d889a8cff123c489460b8c162544243894c8c17123c2458a2c806f00dc75f41c7854e18646928cfb026e04e409890690bda101c163820f0cce174415b884d038e06ac2f690690bd6132c5f584c905fe139c523848b10ea123c55083e9150d0bfe71c8c8a852f1a2c43a41c7852e071c2af82ff0c16121c4448941108a05e404e8c9f20f10bfe43c883b12920bfc49d460b90da2dfc0e1867f10821af44448971108a182c06283e919c521064338881108224fc17fc17905fd21b612a8257111633a4441486796fe18040e1867d1a4e130c5bd84cb099225ea426c84d10da23f447888f704aa2dfc300848711fe33a447c484d8916123c49284c90355210e2f584e70bda352c203906903ae210c49388fb092a248a421c84d110a251c421897500e241e404e8634909b21344e88a9b10ce278432888da93a30a5c0e3849513c62384434817704aa031483c809d15e6327a426c9d1141e228c426865182ee0bfa0ebcd3f13e6215c51788af129e288404e853700e233bc05a86010ca228c4342858319d2075c0a28a289a7f1ca44884d25844609c41634ce380e214f41308e9e994713e40c484fe94eb118c2684a15947229d41298a14969b10fc24082d700512d2e01b8668939b095c44649a5934a273259ac3b71a4a0ef257ac569200d2af62578343153e35c46ce8cac897716e40ef81a51e65068e0d18b52873f069482943739aa60dcc6da4375879e161420141a381c62cd457a8b5501ea2d340d18375034a2d2c0178e99027a19143378ca3169e38146ef437581c2038c59a8af516aa03d45a681a3073e0dd47db8b4e846f08dc79c439f86ea00ec1bf8d9906060e7c0338ce2873f0e7c1a08343067a3f245ab8b5b16a2409474a439f957a2aec2318b4b0daa2d5c74a90710d850dd655e8abb073e0c847d784bb169e385c1ba8db68977030425d843108562d745ab82c30de3047c09d44bb80623ecc1858b4b1f6a0d74339439f8b7e16bc2dc8b5d097619cc5a58431157a2aec74c863f0d863cac1a6834b1f0e2d5c181832d16b62d44793839f0a5919ce0ef903b213512ee2dc8b5d0b2a0d7425d8b4b03be3ec484d44bb88623a64321863f195e1b0c1f683110695068e57a8b5516b2068c2528cd11a8e1bc469b8005000e19cc3648eb1033e1c345ab81af20ce2d420d1caf516aa03d45a680e3166a03841f4859916ba0b0c2ca8d87089e12ec5a581df050e08dc0d1904d00a60cbc196864516ae2d4433b8d5720cd068e0028007034619dc3648eb10e1a3b8469f4d87994234dc364870d1dc23cac69fcb5116b63bd45ab4af581c62cd407080c11ace0dec6d58a671a7e2d642db8b5d15ea00c40178b4f1c622d2a69fcabd1576361c5a78d531a7e00ec1818a730b0a2be46da8b4a95eb412457a8b569d932a34547860314853b0e1bb8e7481c7038c0378fcb152e03840168ec30b862d4c73a83771d922d3a761cb5316b2361c5a786f906ee0f2c7818b5715ea2d7257bcec31d312bd6197842f20992a5e07180f116a92a5637e8da48b832bd457b836b9fa617041b585b085f715a42b382fa94932a5454b86031491273e03b81d4939708bc11883bc934b272c4d285f51345272e2fe85f9139527364e789a70c062732780cf01012539a6734902aa13b0f64798509b834a346a183c3071c51348e2d485b31ae11a9e2d785bf1ae119362a881e880f701841e283631be61a9c3568c990c9a32bc03d46dd89a613442ca84430db919a622a814a821f0a5c691810f0cd21a5a678c29119e13a3e1e58f5887e31b6c35b8e8f07e10fbe21583c307dd42662518e76a12f10ac7974d75861235d284ac6170bd5424e2bf823a832305f40c8406b8a5a01ac81b437380ce00e408481df06e60262476c3551e6123660fb8203032e362246ac8d911da17fc46a48d98bfa181c46c4ff9885625ba027c04f08f606621a2cd85068932de0da8cb69b0f0c2c6c344df88ea06d426f46f388861bca1f0c3e11ff14246218834ca0b7416c3614a039406014a6bbc33f0a0a35da622c3e50bee3112677c071016a33bc71b4f5d844214c47ae508f843a29ba846ca6519ba3452845c22d19fd42261538d4c8a2714f412e81d28a1f150c66e86d286cf143c2898366a10f09fc6734f538c2609cc1634ef78a963d4a735c0cf048508a62a5822903d502b60568ef684df09bc735417f82fe3202842c53b03aa1a2431c86cf0e4a0d9c28985a49cab395467c84d29f0f0cc47c34aa5800a015a246c4d90be6175467c8a77154a12342488aab0af22612841ce7b05e5418e1e1842b1ba9) (q (ReplayFast.packedGroup 6 0x3742134c075018d091e2c485cc844f151c233421387ae0d0477c41f180e2096c0ea86890d0a18dc34f81f10169079e29886010ae105ee10a80710a7a098468641298c3a422a05cc2130d2502de2a38a6b0a96281c2a48a590a8a29ec28b8573016e218c0948a3f0172093412b82611432232c15082471ada24744b2817b028a143a094c54b140e02dc43182150a92296403a854514f6097453183e50c0a421205bc5730a96281c2a48a590a8a29ec1d58a6314b604a448e8f770db233940f38a3f04220a4c12e80b70575079e2a48a590a96281c094891d0a8a29ec53183e50756296c297817b1e1201dc09a88ca825304a40978a3e8253152452c81e70a8a29ec2a58a070a5e084412e89cf0251079e1d58a5b14c6152c50386890d9e3db4094c129119502e62a58a070a8e29ac53d853b10c601d410a81d50d1218e4367872514c60f9405c8367089a169a0f2c35d076d05ee04e80a110c60eac52d40b78466335c531860514f5023e53c8a3f0556281c0478227136a079c1268e6714d602dc53d825f119602140f28b76816f089c1268e6714d609f45bb408f936a079c0bd8965147e218c53c82ab140e023c38b86370722277453b80b7013a24741478a1904a609a453d428f9b7609ac53d825f119502de10e80b684d3132c12681ad02c60b220f3ca63147e29e41558a07011e1c646728607043a0aec148828f13ba28644da82691b76189c5bf417b8556281c0bd8157136905ee1558a07044a298c51f8a79011e1c646728607043a05ec12681e70323155c1df417b85760a440c889dc811f28fc5318607043a1fc429a8a590ae214cc535839b12ca3d5c112815d0106023c0bd8192873708742b8853314d6123c53b8a7114fe06f44ee42ab94f2298c51f86071c6e29e451f8a630736218c1558607043a1c646728a6f025a24721cdc2ab0c0e087471b87170e3218dc67281f1016d0aae303824d04b6097412789b5119629ec50c85891c6e1c443428a77099606b40a1813310c6150c52c83fb198909be04f850e819f033c155826e84fb09f47b5426b84d639aa1c8c1bd136a28fc13882231cce0b2624a8a6a841f02842068607211e087435087130dae083a14dc5471bf909561bb8404842f3bfc02a4089826e04c4044420f872214442b840f79ed203dc331869682eb071c16080730c321634098906902e9075e026830082ff152484541758c320a9c2b2846901b613ac79e410f980a038c5e640db9c7e0172039c1c704ea09dc15386191a4a09341328175026201cc27290010bd6162c72440c7842a1a8a039c0db054e186409c82b7004a006c048840102fe40042f585170af63c1406387470ee61d7440887f300e603144388c04818f101c200801b004a024416480db03ae083c0d7810f07ce085c3bb87390ed614f403982150d4630ac60286890c72031c0e086e90e4a19ec2198edb0b4d085e1f38cf3018a1cf40398c04821f1dc43a280c5021d083e010901883af1cdc3a687530eca1d6c10a8a6500ea3374351417f804213b4645417780ee01cc39e41758262071c13b827504ca093415386191a4a05d40bb817f13ee1f2448988b1146a071410a80710d461a0c10b85230b1a162c12a89d9041e28bc698865103ad095630c84ed1c92400210bd0690bd627642738a2f041f157c10b417f82ee0a9c30c81c704ee09d4132824d1a4a05fc14d852f0a2e15242a385ed20d2101c1cd809d041e22744fc89ef13e227ac1f480730d9a27b41d4848913d1083e04e81c704ca093412a81c704ea099430c820e84ab08540e2855f1436275468a81790cfd083e126848b04aa083a1cdc5490a5e2424437890d042a01c468a86890c6e02ca14dc6192115083e10a887b129a01c431a8f7882ff1864153908b0a5e145c2a485eb09ce27cc4888a1d042a42320bbc175054e186409c81c704ca21640bb885709ce425428b908a82ef18640e38265054e04e40ba885910aa3494424883704ea20cc13b885b0a7a0fa40bb884f02fe101c63585170af2124441e417f838e0994153861902723494424883702ea216413a883304ee216c29e822d10aa0fa40bb8565041e213c42d883310aa0fa439f884908d2101404a885100ee309c1db8d4b073602a41068491107a05fc0ca420f8a9237f20bbc3a9075a214c42880a1081a01dc3664175854e186409c81c704ea0994692817520d217ac273817710ae09543054177849a088412a8485041e14dc0e2855b00e207543418177129e23cc49e821782f20a6a0bbc53700e2075434181c50ab6123c48889d702ee0a6a0bac1c704ca0a9c30c8d2502ea085c1108848890b250c24789f2841f12144574175838e0934132827504ee0a9c30c8d2502ea083c4f788ad121e149442a4255832a0694286420f849a083c44e88b30c0238dc38886851eca050c0ca420f8af61794424885b0a6e18041f485a50e461c4c71b41758b161634291855b038e09dc13a8265049a0a9c30c8d25041e095451089ef115a243c42a81d7038a14dc0388175031207544e9867f85361a0a12ac58b0b1a15ec291824d04aa179442b8d3103ae0624328c18b203117962f2891513f2149604e85371a1d09562c5858d0a46156c44e88b3106622bc43781c50c02075c71b817503121af4387420f8af615ac0e3827704ea099412682a70c32349412a8525090a) (ReplayFast.packedGroup 6 0x123c3c545cd85ae0b4416a8fa708da38822bdc32519ae33fc2a384ce8a3b07d428e8cfe89cb1394411455b8f4a1e7c247877a8a031dfc301878c89cb208430187d6898b20a441386030fb112de40688290c02209a242c7b70bfe1f02219cd110efd10365998ba305a62e6481082d1171901ee072803500f50fc62a6846682c30d041ea84b682a305440b0802887db22a4127825d11650e46446904f11210d6e0778e4086730ddc78942ab87a238ba0e5c03903be06940818720819710cc00d8463098a032c0e5832881970aac2198463061e110c06583f10b9a0fb42d48015063e0e4418085671e620d4c24242ab867210cc2318443098e133426280cb06060fc42e683ed0b5216e41558167007200ac00b862b20720eb41d48f3106b60f04272868b021633242808987081a2de2280cbdb17be2f74215889287e3131400d84630866072c19483c107e20fb42d485b90196059c01c802b002e13342ca830f0a560ce47e78f31072213941a985e1021633246ea8485130e2dd42158b78890b187409c83b887e30fb42d485b908660c0c0658039002e118c22183f115e22bbc6098f310bc238921f8c3ed0b7210cc06580390036118c26284cd07e22c145838c5101de072c19484e51992042c4bc8c3687e310cc18184431c4a110c065848507da16a42dc8039002e03bc58085e11e610fb606580390056118c2ca83390a020fb46338c6d0af62f8a1f6c33908c6032c01c802b0b2a0fb46318bdb18c210b42ad43ed8672118c21983030a56032c1f686c30a4a424463443ed8b2a131c26684630072059c065843306060fb415586db170e10bc54883f1170913962c3909c87e310cc065803908c613142ca8d6f0baa17c407880f50bca305460584e50b5e42721f6cbbb17be2f7419783c3085e3a54504880b0d861b6c1f8807707d9140619c84330606032c01c802b0b2a110c16f86ab0d8a182c280861917e22fbc5de83c3085a0d8c7904619a1222fdc292c32f1f7514065fe8bf5178614945fc433988c610cc295830f002a0ce41cc85010601182e2198303088600ac71345f1952e344c60945e5960e03c457345e181c21a2c1ec8e328b9b1214570455b98c230442ad8c628b4b328c66d84f881430284287457b98de178460b455b878603c46ea452586c60f0c2158f208867149423184b9065617342198eeb0af6169401c802b0b2a110c2f282df0d561b1474a855b168512362b3848c88671314263885f1dc610ca2bdc2ab098a131c280857a8b9b169429280390056005423185950b9a294c1858f190bcb2c9459d8b870bc303c483145cd8a4a169401c802b08c6110c2e68f8f1d2e2c9459d8e030d8517365988b8b1c5a2d1a2d2c525019600ac23184430b4a2e147c78ba88b4b12e4292832b0556116c23184c5099a131c2d28567086612041a18ca28b4b13e419d8eeb135d10ce262843310be161c79845258a4a032c5cd45258a4a00e459f457b867e13e2292c525099a131c4d745739d8a36c2292c0390a9a118c065852507160d4478a8a528ab738b45964525802a118c2638595088614941b18db10d5a32bc52a836314a63c645948b9d01e21b1a29dc015002e0e5c1ad831f05f914962318b828a03159c00d845b098a140419485850a430f4c798415f87aa3cc2065c0cb003613140af83290a560fdc22d854d072236741fcc5630769057e26380cb0b5a057c22d8343067a0c5c29583f91a1212362b188c687f30d0c19e831708c6131c0658a5306820c7c2db854d07fe297407083f9091a2fb47f28bfe891b12345f48fe517f51236246842f17e50fe62a68f55170e2e34246842f18c90e6e4e389c90bf626fa065c0170b86032c1e880fd1c65072e19e830e8197005c26681cb0a42170c0658cc9040e0fe41cd45218b5a116c2a68563075a3cc46ce83a906b5032e2e185ad019613340e585b707360b1c0fe83f9826e381a1cdc5c3099a1314263846302ce16dc015839b07f22dfa288ca4d148617ec52843f9938e268430389be8737261c1fc84e507362ed45998b5d09e706d40d0439b857226820e5c5b70b86072c0fa81ff014e0b1c5618add15760ae44c942ab82ce118c26284cd08860e6c15581ff0a2213cc2db83d109ca3332288c1cb007214442dc85b70c26042c242898715f914460ff8583003617b46668fc509e72b14242c03915622adc7168ad085570e6c18185830aca059c01c815f003600ac00a845b08c61314266854d098e110c7988485055613941e0839107b20d4c2798d4d05663dca279c5b90b6e184c0858c8d130e2de45b8840d8d1638945eb8bc517721b7432c8363081a26da272c85f061d0aae2c185650072005c2798cf91d2617c46f385b90b6e40dc155810b0d16237a242c56514ae259c194439b897241d41cd85830aca057c22d84c50a9a131c2428f308737160c22d84c50a9a12e427285e70bbe41d41cd44e5898a057c22d854d098e139446384f38c1e335c0fb8ccc89cb159400d85210a02295c19444858b0612144838cf90be20aac46344858072006c21984850b7216dc30788c709e60ca41ec810b0d163c5a242c5830736080c0fb848119ae231a219c01506760bf41aa8e2e87373a8400d85650bd6295c74e43918ad2161c47643679cd20ba2164c0971e023d42155c2030bc211fa147c5830a8a183c2e3427d87f6))) (q (ReplayFast.packedGroup 6 0x9c00d82d302de344416443f187e207840e98323004e006c1fe8549137a15e40b743f183c201cc3e987d900e61f54013801b07e21f6c682903e87e301cc20685fb0fbe09dc164c4870fad07860e9819305ae0b441f8819305a20c8c16b8cc107f9074e33d81d300e607843ee81930b960a043cb41e1881a064c1688b890b322e120e9c67b05a210340c981d30b36078413d82c908de040c013801b00420c745c4859917ba304c6d38de9088640c40b742c985921032237c1930532103430282d1171216644b4880683c310340c982d103c21a1414c8b890b32312c227879c83c30b4420681930b36009c00d846f03c23fca237c02700361a147a5846e8d0b103433fc6030f49074e33d81d30cfe064c2e58281081a1e94303879a8cff074c2b3840c83a7074c2a044898912208a14cc2d705a20a622a0c82903261432237ccdf02e10a662a3846e83a719ec0c985cb0a8a17142c482810cfe1a24342879d04fe0a043c9827f0502009c00d85450d1205c412682d10422150434887a30f2a36cc3bd8d171896074c252868309821a5437b8299195e3b3a348c2d117111a2616b895e8d0b15140c985c50b0619ec2e582810f5119fe2a281930b8a172c1408583081a17fc3d4467b80e6064c20687570cf619fc3b1875d0c0a17fc3b287670a8a160c2e2467f80e61d5c33f840c8cf701cc3ab840d0cf61d8c33fc6070eb919ee03987570c32064c20682d705aa158c3ae85ff0ece198e23485b1051d186619184008bc30c8c2a48f048b83103400d8025012202641d884b685470a8c6ac450f813a143a13bc2d705a61782039c07304ee064c0d54277832614343d142718f1e1fbc24b881a83c30b5c1688027003611ac23381e102d101ce206832305a2006c0128137026204e406c85c104e209dc04884010be20c8c3b0875d0eca01cc2fb87668b8318643a880250646036416885c10be317c44b9461980361034012809104e6337c30c45c1804a0c8c06c82d705a2100413387690f2a03142e046518ca2198c40985f51021198e2fd8601106118de04e817a8c6b0b5c16984e91911182e29788310bfe20422f2c2c90acf20b430388108ab720bc2fc882c893318043e942c98c06181440741bd826201720c9c2c9037a126426581930f4913be3f48d110f01064e1648499098e132c2348193064a0b5c013801b063a0b4c27784950ab615942c18d950d4e339c0b885670bc3139c23e4567832a1e222adc469081a156c2fe85fb0866202416b82d30ace120435385cd83f21a422adc2d705a62094688879088670b5c16984330fad13be2638469081a0b5c16988150ace11f424084e70d4e07e4101881d058e17f43ea4499837a0b240c9840d05ae0b4c277855b08fa139c24c85cd092a206c2fa881c8b9b19442064499859206f426487a505a60b5c0c982c9037a13bc2ad847d09ce103424c86370c69156e2ad840c89df06f41648193081a13bc2adc8211046180440444ef85ae0b4c23e82d705a63444273878d0f1e17d43c841bd85921034192832305ae0b44013801b004a0b4c66f84ef08fa34442408ebb09ce33840b781f90406335c67f84d50a9206f428982c71cea099413a80dd013217842ad877d0f0617343a7455b85a60b4424b855b061e1fba2f0c01b004a026416887f50f721d7c2e6c5f100ee2eea2adc4970c6e0b443d987e10eb205141f58c4a8a271f743ef85f70fa506f620685130ab606f43d7455b881a14be30285f91025144e3c785f90f2113be164819309de132c3cf44ef8326103441184ef104a17dc40444ef8326208c164832509de1f5c14d817509a913be206860510110b2620685e503260b5c169881f090208040fc82030af613bc3ec82c70d4e12da0c9c2c90a26156c29782c90a26156c2e68473102e209c3ec822b0bc2103419282d1063a134c414815b0bea3e8c0c9882b040605f47ff45e5864a0c7454f85e48bc313343d145cd8bc2209a2adc57b045a1f62289c2c9081a156c2b18cdf0a3a15ec28985750b9a182c40b84cd0c7320a430ec6051019182e245878a8ab70b24277452f890e209a277c4ef104d144e118857a89df1034303880c887315942c18d708593156c1648439190e341427744398ab61034265861d0ab610e4277c637092110e627784cb0ab6103421c8457903618144034439859215e429784ef0c16055c26581430ab612e4244843908ae1bb431c86370cc61ecc108851289df11cc164860b034a142c27781570286156c3ed87d5091210e433d44ef89de33ec5db467b89720c9418e85790a5e152422b86ed0c7219ec33384ef0a0519ee3d887cd0f9e150c1d987408cc7206c24487ee8c3b121c40386011035182e0ca82c88923124484087e68923122430542c98ab6009c00d861d09960b24245848f092220643f38cdf075a05bc24587f510360c8c168880707fa063c1f28c4a8593009c00d87870912121c3c0878d075a337c0b7877d0f061e3c19182d1003600941d983fd0f0a0b2439d83e500ea304a30ec55b0f3a122c3bd455b899211cc30e846d0ab5196624784910fd91946416882f0bee203a31bc2d105a60c3a31ac7ed0fde17d43f8461d9e96131c264840d0c331e9c3d286010f351406280878e88db0b5c168802700363af42a3846c8c17121c3f645e585a60b5c23e82d116062c2423a881e8bc3) (q (ReplayFast.packedGroup 6 0xa9c19180250d061a540bd8749025e04d43ba80d90ec6424c67a87c882f7037441782d302f6027404f87750d1a20020bdc1790fb61ef409b817b0ec5037620685d101ba19420e2c3250646081c1508eec81bb103406e88290bee203206ec0dd038a0ecc1d6874b0752204466f87fb10061efc205809f00ea085431d86ea838b05dc06e82270fdd03760bb840d0bee201c2be840d0bee1574039853901ba0ecc1d687470752337c3f987ff038a1eda06ec40d0bee03740f0817f0fe5078620685f700e60b643f241c5869e071422a84471de2150a06ec5d101ba10320bcc40d056e05e42e880dc82f308a40f0817902ee20a20bcc40d0c72078441882771046157c66f87bf038a084411387ef075a1fec11e857907520ecc28b88030e96240c04f87af0da60a440bc8c9c847b206c245878e844f206c039830305b21fec2a4857904e1078620686050452089c305863920d2145c2bc81e0844f08a411e822684f71fc440e82d90ff908f6206860500e60b5c169860b0f5a1a3414887ff0ac208f47a58cdf0af2344440387b70a9220240e282110fe605e416c87e507661d1c04f8f1e847b103431c81e10c15089e114840d0c0a182c31c87ad0ee6089c0f0c23d100e05de0bb81e0847b1e1413b848b1011089e148840d0c0a01cc16b82d31e96337c2bc8d11100e1edc2a48809038a08443f9855f02f20b643f283b30e8e3aac04e8c9e83c33d2c23641778992089a0a2c2d105a6294a08cc2d705a613ba062c1770f6a01c43a240778fee01dc3dd4073881a01cc08c80c501bb182c28940c584fe07842b1814501c20c8c16b82d105aa00942a280c508d235c42d8858901ba064e0c980e317a603945e341939816300c0748bba818b0b440a280e103c2151413f807304f60b541c580c5025a064c11e87cf106a0f9c609419385a21d1c3db80711675031616882d503c2151413f838b032617142c48325028a038418e85cb1afa09ec14787c70f6e1fcc3b98077018a300a147c2d105aa07842a2827f0716064c2e28589064a0514070831d0b9635f413d8073047a1f0c3d887cf19e61db211ec27f081a17fc11e427f84f607840a280e1003600940e9411983c2337c0f0814501c2006c012811903a73dc404c411980e609fc08c87b10fba07840a280e10326103416b82d105aa18642cd828719a615243e783eb03a509fe0f085450a3a10e208cc1e1028a03840c9832305a2006c012827b02320ec4201809904fe0514070801b04f600940f0811907620264191840305a21efc3fd807718260f9c408411982320514070827b00360094048861903260b4413fcb89028a097c16882c918a504660a280e104f6006c012809100e60b443a587bf00e2096c605828719b204645f5829884f7337c0f0c40d051e1794147814504f60784206427b851e0fc413d827e87e308a4147c073081a1f6c1fe80730fb60a3c23484390a9a1f5424a8487086509ee0a280e10036009413d83f0851f1034039828f1ac90ff624c87dc84f701cc20681c90aa210e41fe827a88af129474543fd8392154421c828e87e302641bd814501c2006c01280990a9e01cc0c9840d0b8a160c147827b84f61f4a13fc40d05ae0b4416a85fd047a153c1c5828f0aca160c2348d08847b09fc11e42c9828a0384191802505320374136c11919b108f60a282d10be2064c2e5814501c20c8c01280dd047a09b408c8ea10f510a6616885f084ff05140708a6683c3038419182d100360094147880f0aca160c2348d710a9e15441ff80990ff21ef41f381d380ee304a0a2c19305a210340e9814505ae119c2a682c8828b07840a28027003605c433d819304fe0a040d5427f83a60fc2114c5e5081907860e981e10cf601cc0c9840d04fe131411485010532180c2ad827709ca0ff4245881887fb0b5c1688554853310340e981930cf6115c0f04229832610340e9867b03c209fc0a281570cfe1e9a0e9c1450326009c00d81d3207e089e16b82d1044d074e20681d303c206341fe861d0a81074e0e983231b6611ba0a2c1d30cf6051414c8f51021208a214cc14503c219ec0c9840d0532180c22bc56704ff103413f855119da0a3a14cc19303521e920a2c14505320fc620682c98bca078214cc40d03c205140e9828f0aca0a640c982d705aa11a42d882c90c0e06b43d242c9901e0b2424a878485930b5c1698d11090e2022147c28f102617f4407428f8c0e17fc417414583c2064c20682c90a8a05141f8828f0af21e142ff879087fb34143c543f18ac6074c16b82d50a3a16c20a2c2c90a8a19ec0e98299088607840c9840d05a205142938afb0b8e0a0468b41458a8a158c16b82d105aa16c46b8828f0b1212140a28c49049e1f1c2ff87ca85930a6422182c907e209c41f887ef05ae0b4c688848887e3074c19183ad07f90b2614c81e103a6103419182c90c3a14bc1fe848b092e09dc1d687e885930784206860503a61e14191846e853307840e98193081a0b241f8829908ad0fc6168846b1036180c40c42c985ae0b441649029100e181c40c42c985ae0b542b18299100e17fc331881c84f717ec3ef41e180e61e5c0f081930351078633d802703c2006c1f88ff300e6074c191827b02e20a0416487db08df15e42a483fc84f709ec3cb43f180e607843ea879707e21f6c1648157092a1dfa164c7d505ae) (ReplayFast.packedGroup 6 0x39ca16cc291165d0b5e2578df685ab0e841db42d387960d0413a42d18b7a402a164c33f04ee0aee19f8a9f195209d215bc30b1be9054676880548037006c0a8416180360582152c01b1c1d0a7600d83748307006c0c140ad803602b203ec01b00f90a6600d8cac852b006c653429180363f12147c01b1c8909fe00d8e1a84f7006c27842778036161213ac01b065109c600d8c808053006c014416d803613542c2816c81ef19d46938cd115fe37140cf8ec107c606cc07b426f8c7e19d4501426d88e6122c6f084fc84d318fc134426b8572267a134c6c30e19086e227818f0435097e2c8824884b7113c650400f801e0c6a123c30909bd08ee37e8fd6845310ac4fd42278bbe169210fc5050711087615c81c282e703d40b9421b8986052412e81c28423146c1ee420fa1220ae46af41ef877e05141de416d82da05ac0a085570a59075600d8065007600a20e9c4a9036a40346d2418b8aae33aa0c2c3db0c9505e61aa83571c5e25720a2c5531b2104d600d8185031600a2097c01b1a9a41cc2f64087865a021c38641199dbe336c46340cf805a038c02b40ab87c23b6a052c18f16d9023604c83af0121022e2b483f8810f39ec17b40739ca21b0200dc2d105a60c3c00d402782fa13f2012c1d51ede08ea00dc14500350086161862c80371fac23480730036008430a822902f1008603987eb00361f343f287ed0c0e087420686110fde008401281e70e323394013876f14de093412e8e4f0f65009e03987eb003604b401040258fda1fbc3e6821d0fca181c3f083e50a6a1c5c37487e505aa0b4c21a84071b3500861df87cd0fca1fb4303840d0c221fbc16b82d50042097412987b30f8a155c66940218fca1fb43e68607081a18443f78ea519e209b200dc4690f9a1f9416b82d10fe217fc14a840d01161fb4313821d003600843a183bf0a9e0aec3508af50e26348c0f0853308ce1f9a010c7e50fe200843f083a70fc6083c096876e804308742ff85350e323394753401b8fca1fc404587ed043a17fc234832305aa0c74169808d010e1f8429a870f199e006c53487b3049e1f1406784250ede02944c187e28037093419180270036008401288dd07fe096c12887b30f321f142a884cb048d021e12680270036008401280871c9e237412d87b2811b0b5c013801b05aa008401283bf0a9e2bd429685890f8a093c12887b3044e2372045c5ff081a009c00d8021004a186c3f7808b049a097c12e82530f3223743d987c51dee02343f08c4504d61dba045c5ff081a186c3f7808b0e5e339439586e30afa324c3f08ea904360ec43a1408b9d5e04d4203840b0ede02ac3f1407380e6022c09c84690872153c2a283be811701cc3f287f10fd6187c20685fb02521fb2039c7ef00e6022c30b87ed0a6217cc08c81390e86078438786950646009c00d8021004a04c409b876f11ba03640978c8d0f8904663f782c300e5022e3f7807301161e040e981190fd1074e0e987ef00e607bc3f887e50fc6102c3f7857d00e617cc3f68623043e18d40f387ab0e1e0a7482041d38fde1fc42be80730be61f940e987e903de1fb4311821f0c6a079c3d5870f053a1c9c2ec8135080e02ac3b741ef8c4208420e9c7ef00e6046632c86210fd5022e3f787f10afa01cc2f987e5031a08ac3f584690c4204643f68531011607bc387872703a604d43d589c50edd07be0f081390e85022e3f6853100e617cc3f182690e5a1c4c36b81e71c6e07840f784910f661d0c7778f5701161f82134c57d00e617cc0e9826904db1eac02d876e84d30a7c2088f6284cb154429642618ac6407211ec5830a8a378a113c08d044d08a62a28438810f021c2a7822785a20b541fd838a84230b5c169847d064a006c010831d004a0b4c6518b4d09f108262b185650c49081e0fd820881570b5416980ab07410786110857083a7136c75b417982f201cc3ee41c5856241fa0bdc2a71ea505de01882de826b17dc600412f84b2424a094c5450251013e19d804e80e716540394117a0723d0206ec04b1e59031e016871c808f012402340c5865a0c12006c0e90019029e053811680ef0cdc1e34073818e337c0bc80c700ee1f6406281770faa01cc1d887cf05b20ecc3e640c58f621f640bb87d500e61d0406287cf05b21f341d487d108aa09ba062c1770faa15241d685790f9a125c3bf4077818e037419182d5063a0b4c03b820503fe0a9c15282a1038a0af440987cb0ef210942a583a10f82201412b900280ef031c11682c70036009403b812f04ea34940e98275018e1784012826502ee04d412680dd00e6009c00d802102f612e40d281e1018a1d4c5df87550eb614f42bf83e505b2169c46e872307661a1c1348736818b0fa4062817504f5031616983b3018a306c7328c0883c303740ba881282f705dc11682d7004e006c16981a902de3444283819702fa05d45db413586463462097c13701ba031c0978cdf051504be01287a904da04d203bc7a3018e08b4163832304ea349420085c10bc208b4039908b0af6151c3b08077102e21c42268c28818f1034063860102f21f4c20680c70c02194425b81750f35031e06e81790fb620bc15380c71a4a1e92063c7bd02f21f6c063826103c1031e0bc87db0f7a04bc0bd8749018e01c40f0c1370ec505ee0bc81390fb504d61538cf4825f05e43ed80dd105e))))) (q (q (q (ReplayFast.packedGroup 6 0xa744c44087895e069453a40018612000203bc0c101c9002670580cd1c7a0d4c6da8dde800309a40004005834603ac5514001800200240e18e710009004e07581a2800b002419682cd000a3b92000c0bb0012000402a801316f603d407780e9174e2d1466181a28027004c00480bb000201547388e911bda2ce407a83771681000619580bb0012004c0e1800115b239c45a281df12fa2e9c07581a3022611746ef4001865602ec004801308c606940298e710002377c05d80131bda118c004832d15722b5c5a384af053213542c38dd9010e11cc03b40bf868641ac14c40bb81ce02fc5c480090176004c19683090e1a3f04361802d0c7e2bfc59d80c5169e0dec7dc8b70818b39c462b8b3b0b9e2d3a05fc0e701760024009832d05de02fc0738fe3171502fe5638ac5095e0a6452983cf079a0f447988b4f008a2dc407482168177039c5c280e7001202ec0ce80f516e102ee0048013017e2e1406280f101c203ac59d803915be02ea062c009065a0bbc5298216817f06c406280e703962e141958009002603ac05dc039158e2d3c08a8e0b00ca3f6418f8f83017602fc0c180da818b03140f28b850026077c19682ef0182040c7ec809506ba2e245a784bb078a2e342188a530689079606281cb970a002459d82691b710316062800881ef077c0818a2a800b1b0c31f8053000a19d46938cd11d82096407b41c380aa00220d8c68f001106766948008822708fc0618fb88213235445c40e7a042002205cc5c3021206940ef828b051a0a841254045834a410a021c59f089612f2019c45106c20b6a004c0090972044c05c400b8a0a0b5a004c2ef0016004c021811301ce12bc195832d059a011455a8b2506860a641e083cf079a0f447988b1f1e161b0c360865b0d6e1acc25584ad00663ff4239808700120bca019cab51b2a34246b38e751fa62c7459180e1183d00265578ab307be00040048f951d7e11441ae86b912b62c8c11c803283370e0c01e82ed1ffa0dc2089c1130016004c01e83770de60bb2089c00b002636a459740e7894e2f82072c37f1df5002e0058b2a8173129c592400b8016010c19682cd06121c343618d27094a3bf405c8dc707821c24599400b965e0cac00540cd87b6382a005c00b00860bbc009832d008a2cac592830f0e1a1b0c36486c10cb61aa437086b31be62c7406080cd010e0bd4239838d01ca06bc38686c30d5237cc58e80c10d921a040df848b03ca0b6a072c0c1068612bc28184fd0ba2141459984310c1a2c8c59a81ca819b00e400080091f2a3afc221835d0e662c7c0898b230083040c339400b8086004c04d84631bda0c0c1ae836d06fe0df45958ab5163a1c3414c86c30d921b6c32d86750d02002c043847300ee14b40b083db165a2c7c07383ee80170a641e083431bda0dfc58e8ab506ba118c257800b008203240d780cd09a21354274827700ee3762066c1a503820674591825104a60fca064c34306ea322a021c043166102e65958ecd1659010e0218247165d02c600b8f0e80f312cc182407789623ff2030c4a91fb50116181809b1995010e03080430612004c1968b311b522cb423a8b251b463e341c69082808701841ef830900260b341778ab3155e2cc46d48475164a0c3c7c68d750d861b2436080010012011402186490cb61aa431886b300ee3e3c16e8e2b0a7e111c1ae834f071a145435c83b7076a256c74380b10ad62c8c58f849d0792039406480cd017201e2030c06106120cb45988b2d08ea3a5c6ba86c900821c0c80c81af1cc1018618483b11661004e1c38013164100ce07280cc80270e1c0098b2d064634bc5928ab505b212e4195832d059a063c38686c30d92196c34083c7052a39a458f8ddf1ce62c740cd8d7a80270e1c1f48343064612bc0c7819506120b6474a86c10d6610ac203832d07e22ccc0d882f708e6004c0198d03025e13e2019c18f0d9218c41848443093e0c8c34082d90992131c0e181bf041e33c449c401386120b6474a86c10d660cb41c38d2f164a0fa4191842b032a063c1f88b3303620bdc1668ddf163a004c00a82e905da0eb44b5848712e1004e01983430d921a04365813d002606fc03081af1c222c7a0d8c18f06120b6474a86c10d761b24340842b065a01040d882f1082a04346f08c8a83630b64184831b0086063c74a86c10d661b243188681070e2abc559832d05e6127424d838f0ada15bc22484ad036206fa1f8c50512dd0fa61c3830905b23a5436183c31c2a2cc21f3ce5d05c90b661c38b2b06460f1c14c83d1163e12e416c8b2d079a0f3c55a832b032a34bc0c78b2506ee39746ef8b1d12b62c8c072821f166610bc15c8881026e255a1e3c387166211d41968cb686470e1c1918b2e870f0e1c1f383c706120cb47e08217005600b407080eb166e35440d14387878e0f9c184832d157e2b045b3870d06ee3f0410b86c30d820004015802d01c2349c35982ed166e0bd4221838d07d22dac22f8459070d0fa626185951acd0f9e1e3902116c10f860178fc0878f0c24017901e876739746ef43b196563a541e1902486d7041c1b5405181c601421c5c5a120b2353a1c4c10d022a32445aa43759c2204346e64329895e35da192c3c3085635e479543238e1a113c82d419b833606fa18ed0131cd9089e19f822686373e6474a430587aa09d216fcb1f0952) (q (ReplayFast.packedGroup 6 0x12c7084145910e06bc6f4405380960cec8328e1080a3002c594800b03620b62005c041028a2d8c0a28b2100a60aac0a2821f1e1a2d8410f8ac109720cac14c8291079e0f345b48e5d0016354c5b78b37085e00b4028421f865e0a445b4414580820514593802f1596014c25c832b1d32190431f86ab0d860a4415b8fc317020d2c10f8fd0828b051455a833b00a612e419582ef028a014c0ca824705e23e6c5968cab164a0aac58f8ab509720cac257804b05320f3c1e68e5d00162ccc21783c9065e149436486c10d0218c435d82ba85e30514029824719562c945918291165a2ad425c832b05320f3c1e68e5d00162ccc15c842f1ac10bbe181830b05e22c920a2c33b05e60c0c17d805309720cac2578f271b2a0a641e78ae9060e051417784ce828b0c0c78a82fb09720cac0a28e74860f0cec179830305f6014c25c832b095e3c9c6ca8ae9034e0bbc26942f380a60aac148829907820f3c1e683091f9e12e41958b57197238a40d78b870e6a39740868d530e362d0a178c3391cb60ddc22f84590a7609fa177cfcf09d21cd40958fd28193397419c40538082014c5b38b6316420bc45b080c916d20cbc2158f2f05dd0bc60298b2100822d8c5b38fd516d20c2c215832f1a590bbe72c8b3681932b04179405389720cac17780c900a62b4c183830b170a0bc472c8ba5168232e40d783890e690c1e17780c900a60c1c5d28309865e0f82183ce63170a12e41958ad305e10b761978f8b068d014e06482dd00a50c1620e830080a70324177819520ca014c39a9067025604546c98b57031e1414075888680a70c1483381af005e014c322863f0cee1b0c6e4831306950c160c78cb9035e1cd40958115110203ac5ab40c981922caa17bc20f07b637aa17ac38d08250326177804b01922cb483381af031e06fc33e866b16961bbc59240c985de012c1978195031e3fec7958b250d86196c7fc830d1cb23c9c5748b1d1d760322179c4b906560bc6377830d002a0d9a177c2ef00822e42177c2f100823a6431f86c30c821aac565802f09720cac65c82b7035e3cac5c082ef17262e647349091060637c480c42f180822c9a15dcde1080e0d0c645810d023a04c420b812f12ae140c2fe82ba85df3a6431f86c31e562e4c832832885c70cbc78642dd9f563a6216dc3a718410b660188e990c8a19bc33442d786c615ca15dc47309390a8621583c31b0a3caa14ecb831736380459f428b8b863b0a0d0c03103410a060d28fa484db09dc673426989ae3a2473e423987a20a62073c0ed1795010602080e680af0a641e7800b0a0a116c2308abc808308e41838239005e050c020800105de2e0c5668acf043e0ddc74d8ba312b606c40bb8fcb16ea015c65a821c847300040208b651b520bbc1878263167e2d945668acf095e0a641e083cd07a20f3c7988b53008a266c11c8b7484c7359c4be80c106f616dc58c426195da2bac296417786f6359c4be80c11a0e09842d685b703920f3466f83bf07660c3a061c0c31b6d03de0d280f70046346a0a5c115027504860908706818709dc061411382c20aea043c42d17e9010604383030226026c02041139bf6021e0438113008301040738001173612bc0008b651d3219143378b65005e06c40ca814b0886377c26884cf167e069c14080f1110d044e08980878082039c257800102ee118c04384cf0b2a2e6c0008b751bda0d7407a80550c860a646578e1e82ef00045cd80e7008212bc00082ef0686098c1878b831c0234847838b3f06ba191431e8641018200e425d87330d0219dc64c86b30d560edc5ba8b53000a05dc1c6823904da412c179426381ce010400082ef061e2e0c5d18e011a423c1c59f835d0c8a26bc06080390e661a640d28b5316ea001413140418082039c13483030a0a12bc00083431bf6385c71d83c1032a06c45cd8001167e36e43228643195e19bc0788b65005e052c22182e51ad20a2a134c04106060bbc03ac09b14a50106073804104d2000414c83c1068606c40ca850500ea13242658ddf17360a2e0008ba316ca2cfc0178e99197203c46208643035e32bc145835d1da618141f9428b85da00546f4887e80eb000414c83c103620654257892d000206c40ca828b09aa16546ef8001173600045b28b3f005e3a64078813d0c8a190c43b866f195e04cc0a383f300ea20e2145c001098e0b8c49c892f17360f94498426981ce37b41ae850508d2000414c83c1159e03340d28b9b00022dd407a80551746190c2ce903c80830104089c0010225010628280e7000209a40208b7517362e0c5d18e0101ea3c1c36f859d05722cfc3228b9d0d323a0c63c404180022e6c5c18e011a422cfc1ae804084d30bbc18780010886132460789b317362e0c71283eb1a41098e11c826284a3021c6e88dec848f063c590423f80ce01941ee421184ee08442e4420f9cbe09d20f2c35306aa0ed20e5c1410072011c37a816f00fa01fc041831c83870d0c13b8ce71ba2172428c85450386340468884fd09f206dc8288cbf0771070e0b7843f10e506c60c78b64833b00a40c1c35900d905b64d884871359044e5c18cab16c9033625783431c2e37b41a9803d08c613540b68277040e34040668dd881cf000459440e58532058429040cd8282110423c89bb02e103161018cdb1a0502ee08280c1007a0e1453982611b56) (ReplayFast.packedGroup 6 0x3f3406b83d90b0e073c13280b081a3034442f4387815200a21c0c3890a05087610e8a1713d2096450243759402246c4608a610c6e218214bca7d141224842878864828b1ca47b08cc680370dbc282846900163f3c0258019194a0cec0a2811b0036042c6f484e906020e7472681dd1c1a0a6208dc2230262402439a401b80323bdc005804b097204ec08a811b0d16090c0c2801b0307060c14c41859132223c44b85a3112105161b7846900163f3c0258019194a0cec14b810b1bd213a45748301028a0ea41cb8559030a14b214bc36f0a0a11a40058fcf0032329419d8093026232f439a84e92012051411682990ab2383414b40938276047c08e81150d16090c0498b7f153204bc66a436f895e133a1b3ca99151d0c8e42e89170a1e28da178c2f114090bbe1778ba285e3281c4858a01188a27fa12bca9911a5087646488ab04ae22820fac5771a79024e1f6889d114e094c44f401981820062042c12d1fbd0066042801901260cec282826c8127006400581db012601fc07341e393862704301899e81cf04ac234833b00963f3c0fa40af944e243c2088a1e81273f3c025800b0032076c23480390126020c27b8d43015d024e0428019043a3ebc70584af00163f3c2828cdf03b6078c2348039194a024c1dc8e0900c6019c1c68d01197a26ec726852d198e04ec02790670b26043418185d105e22a646c980e7112e0c8c303860111790c8e6c5888e85e3224c1a28a9d069a0cbc20c421d9f9e012c2828cdf0016076c0f18469194a0cec257801b0532018c03380831c9a14b41dc90670b1a3b7428141cd84020732032c8d7119e23bc4754019843a002c6808e39010a00e4032816f05e20062157c3d51fed0876191806501f2002c6638085067604cc0258de909d20abc19d804b1bd240c427684e9035e141465e818d01f2038400584cb05e237b442583670402364c5ba80871e9a08721b3cb7f0342364c0e4432380ca002c01c8fcf010a11a40b78e39027e32141788f10860b0cec273905106010bc619d8de909d2051216cc33b09ce0c12157c145116d0196005803900ca34041b3406580ca002c01c8fcf010a1414234836302de32f4051c4690e6a06dc642813a80cb047400580a300723f3c042850508d20194663825d02e205bc2658cbd021215e4060838101290426005846901460194282833b09720bc408f812f040204241a2842f15390426191810884bb008c79440658072019427b8d808247048c7b9420194923ef454985f91489073616c8b7e821304245ba41c98392282c51241c98392097412b8a12839327bc12989fc81872dd45bc832f0542085c5eb4085867612bc157800b039a072419d84af153e0e3c06181db00fe0214026833b095e2a7c0fac2011bd1030e00581cd067612bc01c80c106ea030c699836f1e21030e0058039039a072407c8cc701820e3c061808103e90dd60fc813f004e05ba0fac00b067612bc54f8137009637a4014814509ea0dd40a781f486eb012c11a82019ba639320fac62b03ea263c4cc824f134107d61cd8b7e828b012c0a28ae88187002c01c81c901f2073406180c1012e3c4400e806300ce12bc19d80270456002c6528de9077207d427c8edd19063dea0fac1af198e0cec2578a9f001632940fa84f510963a841008b7506ea06866218c6703422fd2100c347070e28320e6c20103990ec61a38b74871f04ac0e443899dba0ee21baca0d05720dd21c3c37513ea28441278a3286eb29342438a4a868f0d1c5bc41f58c5a176c6fc41cd83ea065c0e6436f9a6638e458d41c9839212bc1b0c33b055f0abc7ef434581ce2dd2061c33b095e2a7c65280c28393002c1a281db0392083619d84af153e002c0578063041a393423d84fc815f00e427b8d3d015d009e1038027032d0d16005836f00160cec2578a9f06ea081c1b08b750072329425c8adf01824114515809501ce00740338b1b198e0d14191854f04ee14b21bac00b00720d9a1b0c00b06de0d821b8caa905e32dfc178832286df07dc1018039032e0d9e6f7816e855f0acc15784fe86c7008c09f8f8486c3002c25c832b067612bc01c80c1208a28ac04a8cc7003a008c031806702de0d14196c32d02750d3e1788b7e865b0cec58d832c868b2a7c6b682c5057e009e6478026865b12e4195833b095e2a7c0058ca50262016c08f8e6f065a18b41948a9d068e0d14178c34f05e22fe21a7c0f501d2311a1a3c62d16fe0d162178ec8865b153c32a43298c5a239c5bf832387da229444f88a70b46227218fcbf518fe30947168c6681cf30fc0738bee810f2fbc0438bf086370dbc798430986162dc2183c899139a223a179ca91151a17f452142f181da2f42084cb7916fe10bc08440af807213dc106804d073a321405740f39b7e2f0c0798bf884532ccc7128c6f18da305c197822885df0c2c5c642bb857610bc2158c6d1c4a2fe215dc2bb17ee389463442d9931a270c12e899e857710c46178bfd1c5a31ba15bcfa1009a30820a2c3a3060103262df84d480a31ca47b082448017002c5b2800b008201445c740539c1a38ba028c05300a20a641e683cf1f9e11a40644051801601445c140538016014c59440c38186133a029c195001606c45cd805316a603ac025833b028a141465c8ba3035e1cd4833812b056e2e720a2c14519710ade2168880843f))) (q (ReplayFast.packedGroup 6 0x41740a180e1017a016c04082bb120200e2014c00b003206947658ea31c5e118401489a5011b337c67f828503ee16441254083801600640d28ecb06760c0c17d808d0b5e032c82e8f311c5e0d541a9830301063cec1db408d801600640d2808d0123077c081828c811b002c00c81a51d46002c0d283030676012c5748f1509d202a46f4828f05190216177806a81070c0c1da4081950621944908a09014229f203fccdf0af205aa03ec13301cd01ee6808207032e323c0be850280d701fc2f88c2d021e2f447168c0680c72a4454785f91485014e4c88b7f1532078a01ccc2318fa0b5c631402989da3c8c6a6401b933a262c12789948033002c00c8461194a006c23480291f9e014c085868b007233ac282829b00163294230846900a6131c264813100960a640728f73060a331c1838b7f1532235a01cc0290032002c230803903d205540b381fb0096067414c40398052006400d84c70a0a0cec03580928053006c2828029003213240058137197a04e408d807b145500a600c801b0052131c264850508d2002c19d80f900963f3c6f4829901ca097c27484ed15d20c041d4839d1c9a076c4c88a990399007e01c8099011a28ac0278cbf02d2007c16d40298032006c282846900160cec257804b1f9e0a6407280290046019c031823f0b1a02040ed8cdf00fa020c72683808103002c00c801b08d20a640148ca508c23f3c029825f098e1324282807b1a023d2c08480a280533f3c0258039051e33f4515808506c5006e00d8137005101fe114831e8053006419d800b194a12bc54f80290a56118400d8053021500a6025801b0032002c014807f051d00a6257833b0016006c07c8145005200e482e8133003202244c880808113002c01c833b095e2a7c2308ca5054a0b2413b823f0636025a040cb75095e0cec005801b01f20514014803920ba0d840998a9f00320204695809702d2019c01382311e620abc1a34081801600642318309095e0cec00d80f9028a00a401c905d01c22a7c1ae831b055e030a014c01b026e006c0058ca50032118419d84af153e12e4231907500a6051408584cd02ca058c0a98143025604cc0258de90532039401481af047e02042c686290112072404882b91482294448c8c45149d02466c981a081132a6414b407b802e3f82034cd010456009a00dc07b00160064230833b095e12e402580910a5601a40a2868b00363bdc0f48ceb051e07ec0368359054a061200dc0910016006403d852b00d21a2c257833b028a2a7c2308ca5003604e404482a5059204a413b838f0421022619d84af153e002c2308327060e02245bf908b11cd02260988735036e012c19d8709057e2de41ce830109ea022200dc0910016006403d852b00d21a2c257833b028a0d8454f8463194a12e44c38309118a3f5400d82a504ee0844798839714da02f41c781f50275006e7ea825700360ca409d8577075229b469e4069867612bc54f8461194a383408a8fcd054a01a406c872901a2005c01180af1dee33ac554862501a62252057c169046208ac554862501a60e445bf4091895e0d84005804b00f60cec54f803915be083406081fb03b64114048809504ba051403381690456261c1968b7480f712bc19d800b194a00642308a9f097241d40298145099a05940b1815300960d8414c80e500520d641ee858d09fe016c05780a900da30840fd830300f633fc163837080f71a2c23184430c5202244668b871c4a2f3c5fb807b178102be257833b00320a64005815302ca012c0148359194a118454f84b908c641d402980e507ba163427f805b09f2328c1b08145099a058c0ad820d01820c741ae8b1b046a0b1406f80f3043a0be40c188e7068a2a746c980af04b22a3a0c1c34f0112363c68e8bfc81e70bbc47383450616001459240df96fe2a641b38f3f1519034e0798b7e81a301442c782411946147a043c04f056d006600c806b88d202140968fcf0e6a06dc05e401b867604b402587350c5218b427a83ab0601006600c833b001612bc00d8183021604dc03580d109960a5442f827701a6421c13e816b1bda063419d821f035e13a4574830301be073c6c9829d010d073e4cb898d049e267a06fca990699034619d84af153e01ac00c81830256042c00d800b043e012c1b081b70d36037c10389bb01a209a400b8ff481a312bc068827081bf0cec136800b0a560cec2578a9f194a02c481b80df052a146c2a7854520d60ee41ce8edc80d700640c1801b0b6616a409b8505207204ac085800b194a12bc1b090350a5601aa0c1c01b04ca060c282833b197a0a6409d811f022a08420c1c01b04ca073c68280190676002c25784b91a02081c65e804b0d360e6c345818320ea009c112898716fe22ec47285fd1faa3a84474439b997a052a1a6cd5d06990c261848b74839f006c2d485b3067612bc54f82650032002c65284b91a02081c025869b039e1a2c0c18a751d1241d4384852d004e0894115898716ea0c2406182310735060e0c18270839f0ecc08a81cf01ad099600d833b0016099428283c7899609b40b543b3895e2a7c2d985a91c1a01446c1434d869a2dd21cdc39706ba0ee2132c01b067612bc132823d025213fc02d813a84cb0cec13b84af10be002c6528a9f06c21a6c132838f1faa08421c7c4b90b6641d4296838986aa0d4c1dc4265822a) (q (ReplayFast.packedGroup 6 0x7c08f808300b2021414c83d3052a002c0d28161049212bc148801900ea010471c9019090640445b98ffd043a14b4099810b1e2215242494085801600640b58d8919be024c80c408386de0166005801f0032015e0208acb01c901265ea8c55189e3804606401f8106007c28284af0092365c2674049803e141425784cf0092002c00c8083003e1414257845b08c611840b2830f0686015c14c8a9f0b4a163470683dd06b2185c46381350231012600f80490a0a0dba024c3430532002c00f85050412006425785a50bb63cc4041816502a60d6467e804919b6016427e40838032007c28284af001629d403a830f135d019e0338e1c80ff2f6407a8c5a80d7123c544405b8aca1634296835506a60eea029cbe907de2f9a022c35700d9007e00c800b003e36a418784af00a6133c022834305321594273812f079a3ff41018d0105663dcc13f88c30a9638e2022c4af0016007c00c80751b520c3c029804504720a6412f804100b604dc202835d012e08740bb818a80b7002c00f801900ea36a418780530082017402d803880bb31cc5f68c5f05c631ea02dc4af0016011400c80751b5208e414c825f079a0d0c0208cdf011238e402e8de900b62e6202ec40506ba026202dc563099e01146d4830f00ea120c5b98ffd039209fc05b85f70bfe28f2029c00b0032007c020846108b60a645658d9c803f0064029800b061e37b400f84af09aa133c1b6837d1d22016c14c805d0aca139c2c68ffd0a5901760058041003201d40d2808500ba062c65e8137026201fc058806501ae1a2a02ec075034a0214041820080a7014c005805b003e04c403582a700ba06940e38d6d1dbd017615385650686135c276805d01b608ac6c4406b80a6002c00f813902620d0c02d801900d6069465e85cd09263b7c461843f090614a41de805d002a01b2035c0530016007c098805b09ae01ac65e816b1b12088c7b982c680d704c41a1800b003212bc035807b1b12024c64540538016016c00f808d00a602840ab849309ce3b7a050c00b0686028471c8d01025d028600581a519b20d0c00c8075014213b409782b300b9028650a83b080a7023466c85650016007c1a1805b0032135c27384ed0142014c2498d01044a036c346812d1669028683081d9051204ac6f488d901b502665c08d21164d025e5ea8d21189d024e2418492811b002c02d801900ea01040468039010902465ba8bd516f20b8c627408d801612bc00f81a509a9016e00c800b00b60c3c03ec3ad1bd9016e66f800b003201d4020805b211604dc09881390a920dd445f8c7118ea10bc63b405b8016007c66f805b0532353468081b905660bfa02dc00b095e007c1a1801900ea010403e81a500b602166398c7717da31ec5bf80f5065e085a02dc4af0016007c1a1808900fa337c0d2801900fe0a6403a804100b6146c28b8549016e02141ee4089846201ea042c115028602c406b813305e22dcc0e485ff0645016e00584af003e0d0c66f801906de0a642bc8e3900b63ff483b84831c21016e67f823303f215e400584af003e0d0c03e8cdf034a006403f82990ac601d402084811c1a140c02d813b01c2042c788835d01860724041cd93171d01fe0d282990b2203541228d011c723dca03eccdf00fe05ac2ba807a80eb0c0c03a4039811e02047de8a3a803f01f426480410032002c2318b990072294c1878299003e42240408e19136502065318a610bea297a00fc019001601f414c80410886118c529801f09922e6401c830f134a16340f28f30803f2b8c5818b0d1622007c58a407d803201362578343018a04bc2d2403980fa132400584612116158c00c846314a6116c221804105323834046825f009a00e203ec01919c212bc05f406d815a0e82026ccdf2116264201ccb7517aa31545bc8c4f003f00c47ba40198032002c01c81f703fe08141558fcf194a007c28d85bd1ace3f4c036807c807311a400c803900160aac2578fcf194a0cec00f85bd06f2133c6b38fd3010201346f4807d09d202a40eb40818aea07742ac401f80163f3c00f40399f9e006425c90750016118400fcca51b3a0a6200cc01f001600640d28ca5095e00e426a84690b7e16bc0408fcf0a5902061e9885e8073007c2958083010a3f3c0058081024200e2042c00b067612bc54f80e48107002c0fe80e481030f4c0af406b84560a0201cc33b009a0e6421082d9083d00d601a80311639007e00f800b00320694765833b095e14ac01c84d50b5e09cc635802902d500e600580190a56007c0d28ecb194a0cec2578461211600e42d780cb098e31ac54f82a3194613e4296817905320d4c05e83b88073002c00c852b003e06947518fcf06760af416081310e6a13a4726839d03ad00a6115807a803f02040058019034a3b2c19d84af0072002c00c81a51d960204014844308c638bc03585af07ba0d6404281df0206007a035c00b0032069404080291d96118c1778443012201aa040c00b0032069465284af1c5e3f3c1ec83db0a56383479880c88053002c00c81a51d960cec25780290073134426a85bf0b5e01fc71783dd06aa29b41c48cbf1b120c04274812d0e6900a60058019034a3b2c19d84af0886118c04180290b2a16bc06584c720ba2a7c7988e2f06b20d541a983c109ee012c1b0828f1f3e092c27f8283007232140444039834a) (ReplayFast.packedGroup 6 0x3694180831905e901b60da89de80d312a40da826f1529019e032842f0baa2a42032c057001610bc1978b8b166200c4826405d93ce40044ed405780162e82029c1b5008f12a40238f4680a339544e4404d80e63caa024c1d106b619b40a440478e0a1382022ca9112421044541404185e6144430385ff155500d601a8ebe807317bc2f481f70a2e33fa014c07d0135009e1ca83411a81007e00b8044803b088c0bd401b842a07c200cc04701ea015a005c4b90082006401c800b095e007c01485050036184c00e803d08c60d0c27c8e91087e01a47f6401d803200a425c80410072007c00d8613095e14141a185a50252017200dc01d095e002c01485050972010400c8039003e16a42db8075010234040268343004e08bc00d8ded1c2e0d746ec862b0bbe41dc08a80530275006e00e84b90082006401c80290a0a007c0268feb00320c3c00e84af1a0212e40208039005214141a18027045e089400f85b9001601242d48051009a01d42d985b7003605640a78299061e1a94688852920ee01b41879045204d013668082070c1e08c46998c8f02fa13ea00ec041003212e401c801f005216e4257800b0a0a01242d4834300a22a7c02685b700ea01946f68e1706ba37643158ffd0bbe13d483b8e11022a007406b805381c22e3c0298fc3042d019600c80290a0a0124026806480af03b45e4404d8972010400c8039003e00a43078563095e002c28280490b7216dc2ca807506861c2c65184f90d3610fc2408b7303963bdc058816f007a0a64187804d0426042c34588ab1142093c45a404da0ee045406b80e1009a2f9462c8c711c023062026cb91064a31745f48e011839012625780190052141411384b9008200e400f84cd0016118c2dc804902ba1c2c34d8075061e006a024c4af003200a4282800b0972010401c801f0196133423185a90b720c3c1a180570c1e1692014c0490972010400c8039003e002c0148ded06860a6413b83f704a2132c231803d1d2233dc0b58171045602041038d011c8500a625c8041003200e400f80490252002c01485c30522013403384cb00ea0c3c65e89b113561254496405d861e0172033c4b90082006401c801f0052170c02481290b9a0c3c65e811880af123408c88c71e6207e409f8067026900a600584b90082006401c801f0052015c0248343025212bc03a830f00ba132c03d829902c202041038d0101060f4c03f4029803212e40208039003e01340058049068604a4257830f00ba0a64844802900f7132c0b58273078d01760348ede80af12bc22d8461098e044a024c0490972010400c8039003e002c02b816105220944265800b0972010400c80391596033202bc0490522015a02cc5190a46172202bc049067e015c25c8041003200e400f800b095e01d4187805900ba132c03c827507a601ec1038d01010201fc041c4cb0a3234440b689aa810307f4105819680ff14b47fe8479090626ec75a901880f70c3c2498d890906406202ec00b0972010400c8039003e015c0248059067e12bc54f8edf0d4a081c68081811a2226ec28c85230b9206947448eb5203213d46ee405999ae34142a2828102c21722024c00b009236a400580491bda12e402080190072007c02c81a51ba2161c14c4059809201641a1800b0972010400c8039003e12bc68080cd1d4207f403d40498972010400c8039003e01646828057001601fc02e80810996341403a830f1a023a840244081895e134400584b90082006401c801f0b86024413580810aca13ac2738ffd1b2901fe25c8041003200e400f805900ae002c257807f034a132c0ac81c3053101fe25c8041003200e400f8059001601746828075061e34044d8899d1d4217f44da405980ae12e402080190072007c00584af00b2132c0b5807f162610fc04185ad0b86354c0cd81fd0c99020e00584b90082006401c801f00b2132c03f809b1bda015c0b58343053209dc1a9908707ba0ebc0a540818572268c2fd89a680ff002c02b84b90082006401c801f00b2132c0b58cdf00ba01d418789a91362181c4ce405980b212e402080190072007c0058ded06860a6413b83f704a1016602b801900b201961878ede80b3015c25c8041003200e400f800b19ae15140fd828104660d0c14c8277061e17241e683f705a9015e25c8041003200e400f800b095e116c23084c70226015a00dc01b01210126047804905e5015e00c84b9008200e400f804d898e0132024c5ff147100e61958b0a803f0064257801f067e00e428285df0b4a3b9c384404797aa30cc0758c548073002c00c8039003e0cfc02084af052a05841488057099e13540d28cbd0092047c8088047061e37b401e8e911bb2062c0a0816e808f069465e8075013604dc09c8175077e0d7404b8047069e21f2023c065010201fc690804680af006402b800a809317348458667045a1464804905e8073007c01c85051e6d011e5f2843117cd00e600f8019001612bc1488039061e37b42318e91052a13541d781a502161bc201cc083008e340400f80390532047c19f856509da106c4e580da8073010400c800b00ea007c2578047067e022401c8b98808f007c0418059010a0a5400581a502c2092414c809b0522006403a8041023e023466f809320323bcc04c8047009102662f382b48093042c024868b1156232412988b4811b)))) (q (q (ReplayFast.packedGroup 6 0x372a040c5b7008101fe01e89891b6a0e8c174407d8d921c0c06e407b8072139c2bb8f5a80e312cc6ed83e680d70cf40258735037a04b412189871dee06440f64017867a012c708811501f63fc465d81890552035c00b830d05d101a60008b9680cb18fc57f81a300a9018e5a290971759016e17d845f1c46083a02bcd4f0632016a020c385205900e6286800b0a1500ce217834a80433d7c322401985fa11c41c3400f850e0a240d281ea801300242538b89001e129c019800900322e3400080211701006600484a7164a00cc02b8009094e003c020832f035600643d0803907be064c071837b018226e442383650da2195c0594057808200cc1e880fd1f9a04540d5872900ae0062010c04b1e06008419e8b1a8073015444a863d025624142048d1e8067002401c8b8900722e9c0208063007210ac197800106163c2c03486c30d5237cc0198b4501822194059864f0cae333c38c81e1151a0eb41d48a7d15060d7c04f839280c700e45cf405380022e0201cc4a7001e0104004805300722f72029c041001e00240238b84801f00242538b828013014c007800900bb00045ca405380a6396c1bb8339061a00f4574843b1b42394c1df81330809014e02e8053003101760048041065e014c1a586c10d761b2438186810d8619d4186806315d211cc7eb805c80c7003c5d3405d9e2a0e3412683c3003e105420981af053e070410c8a6f0d3a1c9c2eb85811c25014e004800f008210ac5d34047865e10ac1e18f2b000f413436180071b8900a60158e5a801f003c5998009001e00045cc8029001e0024020832f16de3a6457b86451b2634dc7f383388053003c5998009001e01040008b99007a0cbc72d8d9317560d2c79786c3169218fc03b8f4916fd007e78a90150e6900660d589be801f00240208029001e0654000801906ee3c0c0d68d7f126d0066000832f00320c0c1a486c30c7e007c74c8b62803f06545f382471ff10066023803b01820dfc1db8733003e0064028c1031bfd00a60208009001e0c340ca80291d360ddc6d683391e0606b449b824715d23f2c6d08d55112900a61868029007603041bf83bf05d63684574402980a606540148a47126e06b4161805080a70654123896f08562caa028c02915a201445b390991751014681c805c80530cbc2158f2f15ee2cda007c00f005101160168b3c805300f40228e9b05ce00a4181805115b602ea028c32f00020d24361863f164e3f2c02a401980022e440008f2b00321b0c192863f0b4201545ea404780022e44000832f08562c9c7978b3c808b00045c88039865e10ac1e18f2b10163e02007c30d007a0ba46cc8465001d00260048b9e801f3f3c7a1803880132ca40238009008a010456680bb001d01160148ba2801f2cfc5ba80ef0356225407e805316a500260238009001e2dd45948b9b01ea01543218caf0c8a34dc1868044801f2e8c594800f1735008e19b907d0475003e03b8b3f01e236e464b8077167e0c341618f1500a23342004c041008e008c5cd8acd159e2dd400180630012003c5a9406396ea2e6c2d08b2901ea2cfc0168f4e804701dc5948b8f1736008c59f405d80ba045a022c0f50089017678a8f27072e16aa023c1b1032a011a02dc0f5196205ca010c5bb0041015e482840f139100e619e804b1e2a2ba458d83a7087600e40f74023804639c2029c3c91b1a266a011cfef0c79007e011801e808301042538b86808301045d64047835224da022d00f0716110c5874041965a010401e8b9d00a601141868f43135e06ac03b8f15072e3f3c5d880470586045c79385aa80a7000418182e717622e4c5d28f15094a353c5bc807705862d0c01680f11a8e01466d38595088618b41d28426808f2ebc5a1802d206501065ce819500820114186804b067a2ba45968bb115aa2da42278cb9213225dc0d78baf087606f47298116808b00045c94041831e2da201cc2770c46162c02d8274805316ec7614025804a011c2f9800b008200e42ea802919f236a40ca81b1130900a600585f300c6011c01485e90b1a35aa020c00b004a00e42ea833700c610b42f9800b00a217cc005805d034a014a01cc02500ad00a62f98aad0c0a1804528806515550096005842f00c617542e985f3007233e402380250be600a40228a8d0082116465e8a85092a25ba022c5f300522a3402085cd197a11fc035896e804b17cc014824d151a010413c827304ce04c409c88d31412288c490886500e2085429b8024805300a468280a512dd00e62178047001617cc5478063007217d42e88131151a01140bf908b0752117c172406582fe422c22f8fbe80c717cc03240398be600e4031407386623c32034c30b14b9019e19e804b0baa0cbc21786c100e6138c35d81af08e61cd476b830080cb2a448008cf9007300e47644047808e2e740238b2d008e002c5d783311fd22b5a023c04700fe019403385d50be6002c080805c808f019403385d50be6002c023805d96ea0ae40da805d1ece01f2023c0690596019c03283370baa17cc00581b500f6011c02883c9034a30c2029c053189901a6033806917b501fe034806700ca2fbc5ed83c3059601ea03eca510b9a06d480289e680f70cdc0e9406980d20192036c26f0df9019e03285f3001610bc0338f6700d901ce19e804b085e0cdc2ea86c90d82138c38186bb08e6) (q (ReplayFast.packedGroup 6 0x44003801d00022b1c00784b9164a00145c3832f003e10bc5c6800900420c0c7e08217005a2be459d8b61014e061c0508b7080432e1c025833b158a2b1c78a8ae9072e0e742748e110e6a2d3c086811d025a021c6488577205e2cea00fc01d000200145c3832f164a003c0038ac7209a2bdc1a5802d16c21b0c59d80a700c9004600e8001007d001e000801d170a003c0028b87008e2c92002c001003a00d47ea8b8a8003003c25c80110002001c00f800500063f0c0108b9100522d8c0178036805305845658ac906e6011401b40218022000400f80051f86003c5658ac90626001c0108431023e05845cc87091d020f4c73b807f16c500860088001003e00147e18313009a01540108645002a00f433b9019208e2d8a002c005003e0cbc1898011001e00a473b8f3516d100a67a28005800a007c19783130022003c7bf8ba51a9e2de473b8b69007a01dc6a28021803e0c4c188801102a2003a00fc0110002003c00f802117220ddc0148e9b16a200ac7e88f0316e603a462b82170c8a0c0c69b86810cde0b9c10d8b6280570ddc7ce80591c8e2cf42ca8c391e9d00a60088001003e00845c8837715962b24007904d15ee0d2c0158b630d860bb41c1863f1a4e110c22e8d9d00aa130c0708f908043003c0088001003e00842158b9300b201543228d37000e10c45cc8acb1592047c0b087091d020f4c03f825b16c5008600f800f0022000457b8f2f00ae2d8c59e807716e5007e003800f09720c3419d801f1cb60ddc19c82e7002a066423b8da11ca6022c1df401f803e0016003833b061a0bec0278011001e12e40258f7f1e2a2ba47938d93073a0e5c2f9800908d213a427382bf1c221cd469e857700f6189c00285950042015200fc00f00220d2c361863f0cea001c0328343043e06bc4994007803e001c0088001001e12e40208031008601640148b9280b303840268daf1721013607580f10146068a021c0110002003c10b814d0606110c0218b9308563c945c84043801e004425180550c8a34dc33b863d042e0c0c0009057172241ec0554031808200c4008404180022e5c003800f09723dfc5d78029885e005a003c007003f0cc41978fc71efe2eba003c0110002003c826834b000e00b436186c906320f0431f8d270d021c0c25f84c100aa16541f180e10082007c0d786f900522e42020cb4701122ea2014c33d20ce00a410f83c9034500a65d280411685007e00781bf0916405a003c00f0022001c1a540118022000459340178a120022008c01116560234007844f031e00a433840119efe005c26c8b2d065e2abc559800f08563cac36186c90d82349c34086bb1942004424b8303003d00460078f2b0d8619d469383c308560cbc2528ca119a23bf46e38043088a165c00882cf033e1c040d781b30e561cd47568092802f2cb400784b90a12005c598403786ee0d041e58e470df2385c2ca80e109423522019c3d31b9d005e00b80088037005480c40178662019c019400f801e0174000800b001e2e5c00e8b811f8e2c9c00d801716c5006e0078b2700162a045cb401781360c0c56b400f80963f3c195801d001e2e245978017007a00c45d9801b006e396c5d34037975a0cbc00e8b8906563cac03186c30c7e01547a48dc101c22dec5ac81df02460d8c0ea401b803a0cac0078f7f1711005e195800f165e012c19e8b6b005e3a64322866f035204f40ca8ee9197232546208937028e06bc22980390e6a37a42f9812d10ee006c41c400f809a003c0058036801f0134041804d0016012c19e8fcf00b23dfc1868e5915d23c541cb8071002e385c83b83dd1d7211fc28b82770b2237a40de81f9001d0166005804d067a3f3c0d38f7f061a39645748f15072e01c470b83c100d2087c17b811500b606bc78e805909aa0d741d38595027603840358b2b05422cb2035c055062a190c81e8a4680d32ba40d381950d16042c83b88771d7201ac5af4059810a3a2430f8058809b002c00e803f964a2e2c018c06d006100de01e830d1e2a0e5c72c804b067a02441744031866200c456b40358662012c7d6807d0691007e0df81af003d006601f8018803b129c005801d00d2000400e8b271d0a0292018c30312562ba200ec00b006a2cc400e809f05c62eba00ec30b001600d45d48b31006200747c48bae803b00dc01a800b17522cc47008b470206047c7418b5b01d63474060839906ba02543788423003a025a01bc30b001600d45988ba916fa3d2431f86c30c8632bc07a84b906563a54700862f1a422ebc5a3844307ea0d74833811f0732030404c8bb4806b0c2c74b804d01523e6c0398b2d0662019c5998f031eb204041ae83cf006a00dc05c8b2081530c2c039804d013e2cb45918e970d86019c33a8b330b6e3e4c80d8b1e809b01cc59580a9009a2cb2054c30b00e60b2c5958e970d860cc43548df3163a3a0c16f40a5806240ca051ce831679028607481a2813f41541a0800b20ce0ac40dd81891095025e1a0800b0732419c42584230312071404b40999a1634d421183b907aa240c08f90110682012c1cc906708460c042f18189099e02f411e83b8812f379421e84ce8127043416e409180b60062047c1071ac5023679a8b20811704cc12a4089870a354c35a8402810b0c3417284d506420bec6ed408386ee396c18683390a76116422f83770116) (ReplayFast.packedGroup 5 0xc234811f2022009c1e5871f001e09ec00d400f86820f2c1bb84b5187615341764009805a13ca001c0090006003625380288013003c0018029008611a4005801f001200ac1a080270026008474180c1003a00dc075800d1936010403280048027002401580030052003c009803714a63802009cf1b0606380401b40098006003c01b83c30016007c19b8029059612a435f86791ca218f45014003800600c4009800f0042002c00f803701e20024186809b00b5002600580468007003c25c80130042000c01583c3094a005c00e8023002200dc6dc871b018e19140868009061a1c0c39a8ae9035e11cc2748e57003d008e2528cb30c7a36e401b4017806e129400780130042000c01583c31b72016431e85f31efa0044025833d061a2ba423984b900563844004802309d2007a009c003001e00dc00b800b00620dfc01d802b0786004c01982eb061a0044166833300a900ce0098017001600c422184a5001634e40184013a0da004a00bce590056007c19b83c300220b3401980310946013400b842d0baa1664033404d866e370a019c011003e0dfc7488db7032a000418b847512fe132449a4003808611a400783410006007c019837f1c6a013401886d51b6d01367bf8011066a0b34251804f003a39cc37e804c809f04941eb80ff006e353c020403380063dfc008801f001e008401b804f006600c2027c02100063dfc01b800f008f007c0788011193636e400280751c9500ce19a8db90c8a18f43818ed9078237742e880608007003c00580311efe0044166803700ae007400983c5094a00cc0038599018e352422b8021005e000c03b8004806700cc0058031094a00741e2803708d2011c010871b021a16d474083d5009e39dc0024047806e004c00e8f7f00220b34005803100a2011c020811f01823b52028c4a5078a002c33086bf000601ac6eb805f00a101ae32f865d0cee190c5528ec080af00dc0058031001e0f5c83780071c16015c010406986d614a428c845b073d019e31986b70e621bf426e84870c11019607b80791e61018e1688e2280931154024405d820a0d0408f83cb20aa2fac2148e7f199a07fc1a083cb1ae5003601b800d0039016e64d800480b3003c01580211f52001a02bc4a5018d015668f8dbc80a700c484c8004809f15a403f4025880e0092026c33503e5009e1e98026800300040d8404780023632022c00104c1010e0008ace808300045ba403f80022b9201bc001165100d60008436806300045cf402b80022e72014c001170500860008b3e803f00045d0401d80022d4a008c001171d003e0008b9a800f00045d1400596ca000600e800100a6))) (q (ReplayFast.packedGroup 4 0x3401585d5066e0004020800300c21bf433a901b1d663e5c00e40018006010c234800100d20012000c0010006010414580010082000c0148455187a00dc00185c3020e00bc0108ec705c21abc35886770c8e033c005801f000608dc7ee4001828600dc001800f0052004c2e7800100920082009c00f0052002c001803702860284811830314a6098c19e804b0031003e005801f000600dc00785b701023e4c01080090039003e01c800d0056003c0128006801f0034015800b003e000c2db80811f26008438a801c801b004c2b2800d001e0d0400b80030796385c2c585eb024e00541e583411c2e11a4006802706ee391c03182ed011e367a00bc037001a003c00982ad003e000c0148fdd094e00747cd805d008200240104013a0aa000a006c01700260e64203811f0be60e9c1d183a5001a00040ca801b0046294a00dc96111ea20fc4ac8221013a00d437386e50e26194c3328e3703ce02d4088894512c601bc1498cf712a9005e006800f002e007c0298036801b003400d801306a2000c08f901105a611a4031400d801a006c011c3770005006e001801b023e009c01e8ded20220d041e58e8f1ab60e0c1768f9d1c2e01042ee844308ba36d402284a1007e34ec58b401b8052129c00bc3690005004e08f8e790005003e00584a70052) (q (ReplayFast.packedGroup 2 0xc4006802b000a0044166833319663a3431e8105019e0082002c0070006000425380291d0e00dc00286fb0c8e033c72c8020800b00042538029006211a40218003000e12fc37f844f0009001e0008003094e0ddc01440018002000c01b800b003e010400385b71f2600740048d670041001e003800b003e) (ReplayFast.packedGroup 0 0x200c4252800700060004743801d006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22080 : (runProg 6 (evenMask 217) (s22080,get4 s22080 0) p22080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h22 h24 h38 h52 h56 h68 h71 h72 h80 h85 h102 h108 h112
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u70 := (R u80 (R u72 (R u71 Z381 71) 72) 80)
  have u88 := (R u80 (R u72 (R u71 Z387 71) 72) 80)
  have u104 := (R u80 (R u72 (R u71 Z388 71) 72) 80)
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
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s22080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4640,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1384 91),(R Z5610 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2379 u102 102) u112 112),Z7177,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3276⟩,⟨⟨Z492,(R Z5081 u112 112),Z492,Z492⟩,⟨Z1546,(R Z5813 u56 56),Z1546,Z1546⟩,(R Z2644 u116 116),Z3550⟩,⟨⟨Z707,(R Z5214 u22 22),Z707,Z707⟩,⟨Z1817,Z6512,Z1817,Z1817⟩,Z2857,Z3823⟩,⟨⟨(R u91 Z971 91),Z5409,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z2159 108),(R (R Z6839 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3118 57),Z4276⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4700,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1404 27),(R Z5688 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2430 u112 112),(R Z7266 u104 104),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3308⟩,⟨⟨(R u27 Z531 27),Z5117,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1580 91),Z5860,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2700,Z3616⟩,⟨⟨(R u80 Z760 80),(R (R Z5294 u56 56) u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1896 101),(R (R (R Z6717 u4 4) u68 68) u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2938 121),Z3875⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z5460 u22 22) u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2222,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2222,Z2222⟩,Z3178,(R (R Z4355 u22 22) u56 56)⟩⟩,⟨⟨⟨Z88,(R Z4945 u112 112),Z88,Z88⟩,⟨Z1489,(R Z5721 u56 56),Z1489,Z1489⟩,⟨Z2537,(R Z7372 u104 104),Z2537,Z2537⟩,Z3375⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z5150 u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u80 Z1644 80),(R (R Z5976 u4 4) u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3689⟩,⟨⟨(R u65 Z866 65),Z5337,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R (R Z6758 u4 4) u68 68),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u57 Z2955 57),Z4080⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R Z5491 u22 22) u112 112),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2276,(R Z6912 u70 70),Z2276,Z2276⟩,Z3203,Z4468⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z5014 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1519,(R Z5772 u112 112),Z1519,Z1519⟩,⟨Z2585,(R Z7742 u104 104),Z2585,Z2585⟩,Z3449⟩,⟨⟨Z671,Z5184,Z671,Z671⟩,⟨(R Z1737 u38 38),(R Z6062 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2830 u56 56),Z3750⟩,⟨⟨Z926,Z5379,Z926,Z926⟩,⟨Z2134,(R (R Z6796 u4 4) u68 68),Z2134,Z2134⟩,(R u57 (R u27 Z3015 27) 57),(R Z4176 u56 56)⟩,⟨⟨Z1351,Z5572,Z1351,Z1351⟩,⟨Z2332,(R Z6998 u70 70),Z2332,Z2332⟩,Z3246,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4656 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1390 91),(R (R Z5634 u56 56) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2386,Z7209,Z2386,Z2386⟩,(R Z3285 u56 56)⟩,⟨⟨Z499,Z5085,Z499,Z499⟩,⟨Z1550,(R (R Z5843 u56 56) u112 112),Z1550,Z1550⟩,(R u52 Z2650 52),Z3569⟩,⟨⟨Z716,Z5235,Z716,Z716⟩,⟨(R u52 Z1824 52),Z6564,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3840⟩,⟨⟨(R u91 Z980 91),(R Z5432 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2163,(R (R Z6845 u4 4) u68 68),Z2163,Z2163⟩,(R u121 Z3138 121),Z4296⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4716 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1424 91),Z5693,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2434,Z7280,Z2434,Z2434⟩,(R Z3314 u112 112)⟩,⟨⟨(R u91 Z554 91),Z5127,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1590 91),(R Z5869 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3633⟩,⟨⟨(R u80 Z804 80),Z5305,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R (R (R Z6723 u4 4) u68 68) u70 70) u104 104),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u121 Z2942 121),Z3881⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R Z5466 u22 22) u112 112),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u108 Z2257 108),(R (R Z6872 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3186,(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4979,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1498 u85 85),(R Z5737 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u52 Z2545 52),Z7512,(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3413⟩,⟨⟨(R Z640 u5 5),Z5155,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1659,(R (R Z5994 u4 4) u68 68),Z1659,Z1659⟩,Z2792,Z3694⟩,⟨⟨(R Z905 u22 22),Z5349,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6763 u4 4) u68 68),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2975 121),Z4112⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5505 u22 22) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6923 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3207,Z4504⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5048,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1531,Z5776,Z1531,Z1531⟩,⟨(R Z2589 u116 116),Z7754,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3465⟩,⟨⟨Z679,(R Z5189 u56 56),Z679,Z679⟩,⟨(R Z1761 u102 102),Z6198,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2839,Z3762⟩,⟨⟨Z930,Z5388,Z930,Z930⟩,⟨(R Z2143 u44 44),(R (R Z6801 u4 4) u68 68),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4196 u22 22)⟩,⟨⟨Z1356,Z5588,Z1356,Z1356⟩,⟨Z2345,(R Z7004 u70 70),Z2345,Z2345⟩,Z3258,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4668 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z1395 27),(R Z5648 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R Z7249 u104 104),Z2401,Z2401⟩,Z3292⟩,⟨⟨Z506,(R Z5091 u22 22),Z506,Z506⟩,⟨(R u27 Z1558 27),(R (R Z5849 u56 56) u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2657 52),Z3575⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z5253,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u37 Z1879 37),Z6580,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2917 57),Z3859⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z5441 u22 22),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z2193 u44 44),(R (R Z6850 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3150 121),Z4312⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4732,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1429 91),Z5700,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,(R Z7312 u104 104),Z2449,Z2449⟩,Z3326⟩,⟨⟨Z565,Z5135,Z565,Z565⟩,⟨(R u91 Z1597 91),(R (R (R Z5954 u4 4) u68 68) u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2732 101),Z3641⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5320 u22 22) u112 112),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 Z1961 37),(R (R (R Z6729 u4 4) u68 68) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2947 57),Z3887⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),(R Z5470 u22 22),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u108 Z2265 108),(R (R Z6877 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3194,Z4428⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4993,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1503,(R Z5749 u56 56),Z1503,Z1503⟩,⟨(R u52 Z2555 52),Z7691,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3433⟩,⟨⟨Z651,(R Z5173 u112 112),Z651,Z651⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6006 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2802 u102 102),Z3715⟩,⟨⟨Z914,Z5360,Z914,Z914⟩,⟨(R u121 Z2093 121),(R (R Z6770 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121),(R Z4132 u22 22)⟩,⟨⟨Z1324,Z5516,Z1324,Z1324⟩,⟨(R u101 Z2311 101),(R Z6931 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3211,Z4524⟩⟩,⟨⟨⟨Z471,Z5065,Z471,Z471⟩,⟨Z1537,Z5782,Z1537,Z1537⟩,⟨(R Z2593 u116 116),(R Z7770 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3496⟩,⟨⟨Z689,Z5195,Z689,Z689⟩,⟨Z1785,Z6212,Z1785,Z1785⟩,Z2847,Z3810⟩,⟨⟨Z934,(R Z5400 u112 112),Z934,Z934⟩,⟨Z2148,(R (R Z6829 u4 4) u68 68),Z2148,Z2148⟩,(R Z3075 u44 44),Z4220⟩,⟨⟨(R u27 Z1372 27),Z5592,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2353 u38 38),(R (R Z7011 u70 70) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3263,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1399 27),Z5671,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2407,(R Z7257 u104 104),Z2407,Z2407⟩,Z3299⟩,⟨⟨Z510,(R Z5100 u22 22),Z510,Z510⟩,⟨(R u27 Z1566 27),(R Z5853 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2667 52),Z3603⟩,⟨⟨(R u80 Z754 80),(R Z5264 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 Z1885 37),Z6682,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2932 121),Z3864⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R Z5450 u22 22) u56 56),(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2201 108),(R (R Z6855 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3172,(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4937 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1455 21),(R Z5713 u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u57 Z2490 57),(R Z7362 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3339⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),(R Z5141 u112 112),(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨(R u24 Z1621 24),(R (R Z5964 u4 4) u68 68),(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2753,Z3663⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5325 u22 22),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1995 101),(R (R Z6753 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2951 57),Z4056⟩,⟨⟨(R u71 Z1194 71),(R (R Z5477 u22 22) u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6906 u70 70),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3199,Z4448⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z4999,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨Z1510,Z5760,Z1510,Z1510⟩,⟨Z2573,(R Z7733 u104 104),Z2573,Z2573⟩,Z3441⟩,⟨⟨(R Z666 u69 69),(R Z5177 u112 112),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1726,(R (R Z6020 u4 4) u68 68),Z1726,Z1726⟩,Z2806,Z3724⟩,⟨⟨Z921,(R Z5375 u112 112),Z921,Z921⟩,⟨(R u121 Z2109 121),(R (R Z6776 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2998,Z4152⟩,⟨⟨Z1344,Z5529,Z1344,Z1344⟩,⟨(R u101 Z2320 101),(R Z6992 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3234,(R Z4540 u56 56)⟩⟩,⟨⟨⟨Z480,Z5075,Z480,Z480⟩,⟨Z1542,Z5787,Z1542,Z1542⟩,⟨Z2633,Z7788,Z2633,Z2633⟩,Z3525⟩,⟨⟨(R u80 Z698 80),Z5202,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1799,Z6258,Z1799,Z1799⟩,Z2853,Z3816⟩,⟨⟨(R u27 Z954 27),Z5405,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z2155 108),(R (R Z6834 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3100 u116 116),Z4252⟩,⟨⟨(R u91 Z1380 91),Z5596,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2365,(R Z7026 u70 70),Z2365,Z2365⟩,Z3268,Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1387 91),(R Z5613 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2380 u102 102),Z7178,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3277⟩,⟨⟨Z495,Z5082,Z495,Z495⟩,⟨Z1547,(R (R Z5819 u56 56) u112 112),Z1547,Z1547⟩,(R Z2645 u116 116),Z3563⟩,⟨⟨(R u80 Z709 80),(R (R Z5215 u22 22) u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1818,Z6536,Z1818,Z1818⟩,Z2858,Z3824⟩,⟨⟨(R u91 Z973 91),(R Z5412 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2160,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2160,Z2160⟩,(R u121 Z3132 121),Z4280⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1421 91),(R (R Z5689 u56 56) u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2431 u112 112),(R Z7267 u104 104),(R Z2431 u112 112),(R Z2431 u112 112)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u91 Z544 91),Z5122,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1584 91),(R Z5863 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2703 37),Z3619⟩,⟨⟨(R u71 Z764 71),Z5298,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u101 Z1898 101),(R (R (R Z6720 u4 4) u68 68) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2939 121),Z3876⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5461 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u108 Z2251 108),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3180,(R (R Z4356 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4947,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1494 u85 85),(R (R Z5734 u56 56) u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2541,(R Z7376 u104 104),Z2541,Z2541⟩,Z3376⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5151,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u80 Z1648 80),(R (R Z5986 u4 4) u68 68),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3690⟩,⟨⟨Z883,Z5340,Z883,Z883⟩,⟨(R u101 (R u71 Z2000 71) 101),(R (R Z6759 u4 4) u68 68),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u57 Z2956 57),Z4084⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R Z5492 u22 22) u112 112),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u37 Z2278 37),(R Z6916 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3204,Z4472⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5020,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1524 u22 22),(R Z5773 u112 112),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2586,(R Z7743 u104 104),Z2586,Z2586⟩,Z3456⟩,⟨⟨Z676,Z5185,Z676,Z676⟩,⟨Z1752,(R Z6068 u70 70),Z1752,Z1752⟩,(R Z2831 u56 56),Z3756⟩,⟨⟨Z927,Z5380,Z927,Z927⟩,⟨Z2135,(R (R Z6797 u4 4) u68 68),Z2135,Z2135⟩,(R u121 (R u91 Z3029 91) 121),Z4180⟩,⟨⟨Z1353,Z5578,Z1353,Z1353⟩,⟨Z2339,(R Z7000 u70 70),Z2339,Z2339⟩,Z3247,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4659 u56 56) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1391 91),(R Z5636 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,Z7238,Z2388,Z2388⟩,(R Z3286 u56 56)⟩,⟨⟨Z501,Z5086,Z501,Z501⟩,⟨Z1551,(R Z5844 u112 112),Z1551,Z1551⟩,(R u52 Z2651 52),Z3570⟩,⟨⟨(R Z722 u70 70),Z5237,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u52 Z1830 52),(R Z6570 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3841⟩,⟨⟨(R u91 Z982 91),(R Z5433 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2168,(R (R Z6846 u4 4) u68 68),Z2168,Z2168⟩,(R u121 Z3142 121),(R Z4300 u56 56)⟩⟩,⟨⟨⟨Z35,(R Z4720 u56 56),Z35,Z35⟩,⟨(R u91 Z1425 91),(R Z5694 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2437,Z7281,Z2437,Z2437⟩,(R Z3315 u112 112)⟩,⟨⟨(R u91 Z557 91),Z5128,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1591 91),(R Z5870 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3635⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5314 u22 22),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1958,(R (R (R Z6725 u4 4) u68 68) u70 70),Z1958,Z1958⟩,(R u121 Z2943 121),Z3882⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z5467 u22 22),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u108 Z2259 108),(R (R Z6873 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3188,Z4384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1499 u85 85),(R Z5743 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2552 52),Z7525,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3415⟩,⟨⟨(R Z642 u5 5),Z5156,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5996 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2794,Z3696⟩,⟨⟨(R Z906 u22 22),(R Z5356 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6765 u4 4) u68 68),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2976 121),Z4116⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z5506 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z6924 u70 70) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3208,Z4512⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5049,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1534,Z5778,Z1534,Z1534⟩,⟨(R Z2590 u116 116),Z7756,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3489⟩,⟨⟨Z680,Z5190,Z680,Z680⟩,⟨Z1762,(R Z6202 u104 104),Z1762,Z1762⟩,Z2840,Z3763⟩,⟨⟨Z931,(R Z5397 u112 112),Z931,Z931⟩,⟨(R u108 Z2144 108),(R (R Z6803 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3052,Z4204⟩,⟨⟨Z1357,Z5589,Z1357,Z1357⟩,⟨Z2348,(R Z7006 u70 70),Z2348,Z2348⟩,Z3259,(R Z4576 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4672 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z1396 27),(R Z5656 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2403,Z7251,Z2403,Z2403⟩,Z3294⟩,⟨⟨Z507,(R (R Z5095 u22 22) u112 112),Z507,Z507⟩,⟨(R u27 Z1559 27),(R Z5850 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2661 52),Z3579⟩,⟨⟨(R u80 Z751 80),Z5255,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u37 Z1880 37),Z6582,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2924 57),Z3860⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z5443 u22 22),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z2194 u44 44),(R (R Z6851 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3155,(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4909,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1430 91),(R Z5703 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7344,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3327⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z5136,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1598 91),(R (R (R Z5955 u4 4) u68 68) u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2734 101),Z3642⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z5321 u22 22),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u37 Z1969 37),(R (R (R Z6730 u4 4) u68 68) u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2948 57),Z3890⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),(R Z5471 u22 22),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u108 Z2269 108),(R (R Z6881 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3195,Z4432⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4994,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1504,(R Z5754 u112 112),Z1504,Z1504⟩,⟨(R u52 Z2556 52),Z7696,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3434⟩,⟨⟨Z654,(R (R Z5174 u56 56) u112 112),Z654,Z654⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6008 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2803 u102 102),Z3716⟩,⟨⟨Z916,Z5361,Z916,Z916⟩,⟨(R u121 Z2096 121),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2980 121),Z4140⟩,⟨⟨Z1329,(R Z5525 u112 112),Z1329,Z1329⟩,⟨(R u101 Z2313 101),(R Z6982 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3214,(R Z4528 u112 112)⟩⟩,⟨⟨⟨Z472,(R Z5066 u112 112),Z472,Z472⟩,⟨Z1539,(R Z5783 u56 56),Z1539,Z1539⟩,⟨Z2594,(R Z7775 u104 104),Z2594,Z2594⟩,Z3517⟩,⟨⟨Z690,Z5196,Z690,Z690⟩,⟨Z1786,Z6251,Z1786,Z1786⟩,Z2849,Z3811⟩,⟨⟨Z935,(R Z5401 u112 112),Z935,Z935⟩,⟨Z2150,(R (R Z6830 u4 4) u68 68),Z2150,Z2150⟩,(R u108 Z3090 108),(R Z4228 u112 112)⟩,⟨⟨(R u27 Z1377 27),Z5593,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2354 u38 38),(R (R Z7014 u70 70) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3264,(R Z4596 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1400 27),Z5674,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2420,Z7259,Z2420,Z2420⟩,Z3301⟩,⟨⟨Z511,Z5103,Z511,Z511⟩,⟨(R u27 Z1570 27),Z5854,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R u52 Z2670 52) u56 56),Z3613⟩,⟨⟨(R u80 (R u71 Z755 71) 80),(R Z5270 u112 112),(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6686,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2933 121),Z3866⟩,⟨⟨(R u21 Z1057 21),(R Z5452 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u108 Z2203 108),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3173,(R (R Z4344 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4939,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1470,Z5714,Z1470,Z1470⟩,⟨(R u121 Z2516 121),Z7365,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3341⟩,⟨⟨(R u80 Z592 80),(R Z5144 u56 56),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1629 u16 16),(R (R Z5966 u4 4) u68 68),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2758,Z3666⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z5327,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u101 Z1996 101),(R (R Z6754 u4 4) u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2952 57),Z4060⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R (R Z5481 u22 22) u112 112),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2273 108),(R Z6907 u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3200,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z5000,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨Z1512,Z5767,Z1512,Z1512⟩,⟨Z2574,Z7735,Z2574,Z2574⟩,Z3443⟩,⟨⟨(R Z668 u69 69),Z5178,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1733 u38 38),(R (R Z6022 u4 4) u68 68),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2824,Z3743⟩,⟨⟨Z922,Z5376,Z922,Z922⟩,⟨Z2112,(R (R Z6777 u4 4) u68 68),Z2112,Z2112⟩,(R u57 (R u27 Z3003 27) 57),Z4156⟩,⟨⟨Z1347,(R Z5538 u56 56),Z1347,Z1347⟩,⟨(R u101 Z2322 101),(R (R Z6993 u70 70) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3239,Z4544⟩⟩,⟨⟨⟨Z484,Z5076,Z484,Z484⟩,⟨Z1543,Z5788,Z1543,Z1543⟩,⟨Z2639,Z7790,Z2639,Z2639⟩,Z3545⟩,⟨⟨(R u80 Z700 80),Z5203,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1812,Z6362,Z1812,Z1812⟩,Z2854,Z3817⟩,⟨⟨(R u91 Z964 91),Z5406,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z2156 108),(R (R Z6836 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3105,(R Z4256 u22 22)⟩,⟨⟨(R u91 Z1381 91),Z5599,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,(R Z7029 u70 70),Z2374,Z2374⟩,Z3270,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4648,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1388 91),Z5615,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2381 u102 102) u112 112),Z7182,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3280⟩,⟨⟨Z497,Z5083,Z497,Z497⟩,⟨Z1548,(R (R Z5839 u56 56) u112 112),Z1548,Z1548⟩,Z2646,Z3564⟩,⟨⟨(R u80 Z710 80),(R (R Z5218 u22 22) u56 56),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1819,Z6546,Z1819,Z1819⟩,Z2887,Z3825⟩,⟨⟨(R u91 Z977 91),(R Z5414 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2161,(R (R Z6842 u4 4) u68 68),Z2161,Z2161⟩,(R u121 Z3136 121),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1422 91),(R Z5691 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2432 u112 112),(R Z7271 u104 104),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3312⟩,⟨⟨(R u91 Z548 91),Z5124,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1585 91),(R Z5865 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3620⟩,⟨⟨(R u71 Z765 71),Z5300,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u101 Z1899 101),(R (R (R Z6721 u4 4) u68 68) u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2940 121),Z3879⟩,⟨⟨Z1139,(R Z5462 u22 22),Z1139,Z1139⟩,⟨(R u108 Z2252 108),(R (R Z6869 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3181,(R Z4360 u22 22)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4949,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1495 u85 85),(R Z5735 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2542 52),Z7383,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3378⟩,⟨⟨Z621,(R Z5153 u56 56),Z621,Z621⟩,⟨(R u80 Z1651 80),(R (R Z5990 u4 4) u68 68),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2784,Z3691⟩,⟨⟨Z898,Z5342,Z898,Z898⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6761 u4 4) u68 68),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2973 121),Z4088⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5493 u22 22) u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),(R Z6921 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3205,Z4476⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z5038 u56 56) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1528,Z5774,Z1528,Z1528⟩,⟨Z2587,(R Z7746 u104 104),Z2587,Z2587⟩,Z3460⟩,⟨⟨Z677,(R Z5187 u56 56),Z677,Z677⟩,⟨(R Z1759 u102 102),(R (R Z6070 u70 70) u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2834,Z3758⟩,⟨⟨Z928,Z5381,Z928,Z928⟩,⟨(R Z2139 u44 44),(R (R (R Z6798 u4 4) u68 68) u104 104),(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4184⟩,⟨⟨Z1354,Z5579,Z1354,Z1354⟩,⟨Z2341,(R (R Z7001 u70 70) u104 104),Z2341,Z2341⟩,Z3251,(R Z4564 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4660 u56 56) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1393 91),(R Z5639 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,Z7239,Z2389,Z2389⟩,(R Z3288 u56 56)⟩,⟨⟨Z504,(R Z5089 u22 22),Z504,Z504⟩,⟨Z1552,(R (R Z5847 u56 56) u112 112),Z1552,Z1552⟩,(R u52 Z2655 52),Z3572⟩,⟨⟨Z724,Z5249,Z724,Z724⟩,⟨(R u108 Z1846 108),(R Z6572 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3854⟩,⟨⟨Z989,(R (R Z5436 u22 22) u112 112),Z989,Z989⟩,⟨Z2170,(R (R Z6847 u4 4) u68 68),Z2170,Z2170⟩,(R u121 Z3143 121),Z4304⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4724,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1427 91),Z5695,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,Z7282,Z2438,Z2438⟩,(R Z3316 u112 112)⟩,⟨⟨(R u91 Z558 91),(R Z5131 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1592 91),(R Z5871 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3637⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5317 u22 22),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1959 37),(R (R (R Z6726 u4 4) u68 68) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2945 121),Z3883⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z5468 u22 22),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u108 Z2263 108),(R (R Z6875 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3192,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4986,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1500,(R Z5747 u56 56),Z1500,Z1500⟩,⟨(R u52 Z2553 52),(R Z7540 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3417⟩,⟨⟨(R Z643 u5 5),(R Z5165 u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2797,Z3708⟩,⟨⟨(R Z909 u22 22),Z5357,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6768 u4 4) u68 68),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2977 121),Z4124⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z5507 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6926 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3209,Z4516⟩⟩,⟨⟨⟨Z455,Z5057,Z455,Z455⟩,⟨Z1535,(R Z5779 u56 56),Z1535,Z1535⟩,⟨(R Z2591 u116 116),Z7758,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3491⟩,⟨⟨Z681,Z5191,Z681,Z681⟩,⟨(R Z1763 u102 102),(R Z6204 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2841,Z3783⟩,⟨⟨Z932,(R Z5398 u112 112),Z932,Z932⟩,⟨(R u108 Z2145 108),(R (R Z6804 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u52 Z3063 52),Z4212⟩,⟨⟨Z1358,Z5590,Z1358,Z1358⟩,⟨(R Z2350 u38 38),(R Z7008 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3260,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4676,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1397 27),(R Z5668 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,Z7255,Z2404,Z2404⟩,Z3295⟩,⟨⟨Z508,(R (R Z5098 u22 22) u56 56),Z508,Z508⟩,⟨(R u27 Z1560 27),(R Z5851 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2662 52),Z3589⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5256,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R u37 Z1882 37),Z6584,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z2929 57),Z3861⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),(R Z5444 u22 22),(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2197 108),(R (R Z6853 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3158,(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4910,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1446,Z5705,Z1446,Z1446⟩,⟨(R (R Z2458 u16 16) u44 44),Z7347,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3331⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5138,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1603,(R (R (R Z5956 u4 4) u68 68) u70 70),Z1603,Z1603⟩,(R u101 Z2738 101),Z3645⟩,⟨⟨(R u80 Z815 80),(R Z5322 u22 22),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 Z1970 37),(R (R Z6748 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57),Z3891⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R Z5472 u22 22),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6883 u4 4) u68 68),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3197,Z4436⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4995 u112 112),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1506,(R Z5757 u56 56),Z1506,Z1506⟩,⟨(R u52 Z2557 52),Z7699,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3437⟩,⟨⟨Z660,(R Z5175 u112 112),Z660,Z660⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6010 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2804 u102 102),Z3718⟩,⟨⟨Z918,Z5363,Z918,Z918⟩,⟨(R u121 Z2102 121),(R (R Z6773 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2981 121),Z4144⟩,⟨⟨Z1330,Z5526,Z1330,Z1330⟩,⟨(R u101 Z2316 101),(R Z6983 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3219,Z4532⟩⟩,⟨⟨⟨Z475,Z5072,Z475,Z475⟩,⟨Z1540,(R Z5784 u56 56),Z1540,Z1540⟩,⟨(R u52 Z2600 52),Z7782,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3519⟩,⟨⟨Z691,Z5198,Z691,Z691⟩,⟨Z1787,Z6254,Z1787,Z1787⟩,Z2850,Z3813⟩,⟨⟨Z936,Z5403,Z936,Z936⟩,⟨Z2152,(R (R (R Z6831 u4 4) u68 68) u104 104),Z2152,Z2152⟩,(R u108 Z3094 108),Z4244⟩,⟨⟨(R u91 Z1378 91),(R Z5594 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2355 u38 38),(R (R Z7015 u70 70) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3265,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1401 27),Z5675,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,Z7260,Z2427,Z2427⟩,Z3303⟩,⟨⟨(R u27 Z518 27),Z5115,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1571 27),(R Z5857 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R u52 Z2672 52) u56 56),Z3614⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z5276,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u101 Z1894 101),(R (R (R Z6714 u4 4) u68 68) u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2934 121),Z3868⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5454 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u108 Z2205 108),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3174,(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4940,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1476,Z5715,Z1476,Z1476⟩,⟨(R u121 Z2525 121),Z7367,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3372⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z5146,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u80 Z1635 80),(R (R Z5968 u4 4) u68 68),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R (R Z2774 u38 38) u56 56),Z3668⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5328,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R (R Z6755 u4 4) u68 68),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u57 Z2953 57),Z4072⟩,⟨⟨(R u24 Z1206 24),(R Z5487 u22 22),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6909 u70 70) u104 104),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3201,Z4460⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z5002,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1513,(R (R Z5770 u56 56) u112 112),Z1513,Z1513⟩,⟨Z2577,Z7736,Z2577,Z2577⟩,Z3446⟩,⟨⟨(R Z669 u69 69),Z5180,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1734 u38 38),(R (R Z6026 u4 4) u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2827 u56 56),Z3746⟩,⟨⟨Z924,Z5377,Z924,Z924⟩,⟨Z2117,(R (R Z6778 u4 4) u68 68),Z2117,Z2117⟩,(R u57 (R u27 Z3012 27) 57),(R Z4164 u112 112)⟩,⟨⟨Z1348,Z5550,Z1348,Z1348⟩,⟨Z2325,(R Z6995 u70 70),Z2325,Z2325⟩,Z3240,Z4548⟩⟩,⟨⟨⟨Z488,Z5078,Z488,Z488⟩,⟨Z1544,(R (R Z5798 u56 56) u112 112),Z1544,Z1544⟩,⟨(R Z2641 u116 116),(R Z7803 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3546⟩,⟨⟨(R u80 Z701 80),Z5205,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1813,Z6494,Z1813,Z1813⟩,Z2855,Z3820⟩,⟨⟨(R u91 Z967 91),Z5407,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2157 108),(R (R Z6837 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3106 57),Z4264⟩,⟨⟨(R u91 Z1382 91),(R Z5601 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z7030 u70 70),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3271,Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4652 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1389 91),Z5616,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,Z7187,Z2382,Z2382⟩,Z3283⟩,⟨⟨Z498,(R Z5084 u56 56),Z498,Z498⟩,⟨Z1549,(R Z5840 u112 112),Z1549,Z1549⟩,(R u52 Z2649 52),Z3566⟩,⟨⟨(R u80 Z713 80),(R Z5221 u22 22),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u52 Z1821 52),Z6548,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R Z2907 u88 88) u116 116),Z3835⟩,⟨⟨(R u91 Z979 91),(R Z5431 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2162,(R (R Z6843 u4 4) u68 68),Z2162,Z2162⟩,(R u121 Z3137 121),Z4292⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4712 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1423 91),(R Z5692 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2433 u112 112),Z7278,(R Z2433 u112 112),(R Z2433 u112 112)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u91 Z550 91),Z5125,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1586 91),Z5866,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2714 37),Z3632⟩,⟨⟨(R u71 Z770 71),Z5304,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u101 Z1901 101),(R (R (R Z6722 u4 4) u68 68) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2941 121),Z3880⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z5463 u22 22),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u108 Z2253 108),(R (R Z6871 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3183,(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4962 u22 22) u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1496,(R Z5736 u112 112),Z1496,Z1496⟩,⟨(R u52 Z2544 52),Z7387,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3380⟩,⟨⟨Z628,Z5154,Z628,Z628⟩,⟨(R Z1654 u88 88),(R (R Z5992 u4 4) u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2790,Z3692⟩,⟨⟨(R Z904 u22 22),Z5347,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6762 u4 4) u68 68),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2974 121),(R Z4096 u112 112)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5503 u22 22) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6922 u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3206,(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5042,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1530,(R Z5775 u56 56),Z1530,Z1530⟩,⟨(R Z2588 u116 116),(R Z7747 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3463⟩,⟨⟨Z678,(R Z5188 u56 56),Z678,Z678⟩,⟨(R Z1760 u102 102),Z6196,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2837,Z3760⟩,⟨⟨Z929,(R Z5383 u112 112),Z929,Z929⟩,⟨(R Z2140 u44 44),(R (R Z6800 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4188⟩,⟨⟨Z1355,(R Z5583 u56 56),Z1355,Z1355⟩,⟨Z2342,(R Z7003 u70 70),Z2342,Z2342⟩,Z3257,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4664 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1394,Z5644,Z1394,Z1394⟩,⟨Z2392,Z7242,Z2392,Z2392⟩,Z3291⟩,⟨⟨Z505,(R Z5090 u22 22),Z505,Z505⟩,⟨(R u27 Z1554 27),(R (R Z5848 u56 56) u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2656 52),Z3574⟩,⟨⟨(R Z747 u16 16),(R Z5251 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6578,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R u57 Z2915 57),Z3858⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),(R (R Z5439 u22 22) u56 56),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨Z2181,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2181,Z2181⟩,(R u121 Z3144 121),Z4308⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4728,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1428 91),Z5699,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2443,Z7286,Z2443,Z2443⟩,Z3322⟩,⟨⟨Z560,Z5133,Z560,Z560⟩,⟨(R u91 Z1596 91),(R (R (R Z5953 u4 4) u68 68) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2729 101),Z3639⟩,⟨⟨(R u80 Z809 80),(R Z5318 u22 22),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1960 37),(R (R (R Z6728 u4 4) u68 68) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2946,Z3886⟩,⟨⟨Z1148,(R (R Z5469 u22 22) u56 56),Z1148,Z1148⟩,⟨(R u108 Z2264 108),(R (R Z6876 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3193,Z4416⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4992,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1501,(R Z5748 u56 56),Z1501,Z1501⟩,⟨(R u52 Z2554 52),Z7688,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3432⟩,⟨⟨Z647,Z5171,Z647,Z647⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2800 u102 102),Z3713⟩,⟨⟨Z910,Z5358,Z910,Z910⟩,⟨(R u57 Z2067 57),(R (R Z6769 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2978 121),Z4128⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z5508 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6927 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3210,Z4520⟩⟩,⟨⟨⟨Z459,Z5061,Z459,Z459⟩,⟨Z1536,Z5780,Z1536,Z1536⟩,⟨Z2592,Z7762,Z2592,Z2592⟩,Z3495⟩,⟨⟨Z688,Z5192,Z688,Z688⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,Z2845,Z3799⟩,⟨⟨Z933,(R (R Z5399 u56 56) u112 112),Z933,Z933⟩,⟨(R u108 Z2147 108),(R (R Z6805 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u52 Z3070 52),Z4216⟩,⟨⟨(R u27 Z1365 27),(R Z5591 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2351 u38 38),(R (R Z7010 u70 70) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3262,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4680 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1398 27),Z5670,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,Z7256,Z2406,Z2406⟩,Z3297⟩,⟨⟨Z509,(R Z5099 u22 22),Z509,Z509⟩,⟨(R u27 Z1565 27),(R Z5852 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2663 52),Z3595⟩,⟨⟨(R u80 Z753 80),Z5258,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 Z1883 37),(R Z6618 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2931 121),Z3863⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R Z5447 u22 22) u112 112),(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2198 108),(R (R Z6854 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3166,(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4925,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1447,Z5708,Z1447,Z1447⟩,⟨(R (R Z2460 u16 16) u44 44),Z7356,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3337⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z5139,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1606,(R (R Z5962 u4 4) u68 68),Z1606,Z1606⟩,(R u101 Z2740 101),Z3661⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5323 u22 22) u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 Z1972 37),(R (R Z6750 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2950 57),Z4052⟩,⟨⟨(R u71 Z1193 71),(R Z5473 u22 22),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6901 u70 70),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3198,(R Z4444 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4997,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1507,Z5759,Z1507,Z1507⟩,⟨Z2566,Z7700,Z2566,Z2566⟩,Z3439⟩,⟨⟨(R Z665 u69 69),(R Z5176 u112 112),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6018 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2805 u102 102),Z3719⟩,⟨⟨Z920,(R Z5366 u112 112),Z920,Z920⟩,⟨(R u121 Z2106 121),(R (R Z6774 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2982 121),Z4148⟩,⟨⟨Z1331,Z5527,Z1331,Z1331⟩,⟨(R u101 Z2317 101),(R Z6986 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3233,Z4536⟩⟩,⟨⟨⟨Z478,(R Z5073 u22 22),Z478,Z478⟩,⟨Z1541,(R Z5785 u56 56),Z1541,Z1541⟩,⟨Z2632,Z7786,Z2632,Z2632⟩,Z3524⟩,⟨⟨(R Z694 u16 16),(R Z5201 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1788,Z6256,Z1788,Z1788⟩,Z2852,Z3814⟩,⟨⟨(R u27 Z941 27),(R Z5404 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2154 108),(R (R Z6833 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u108 Z3097 108),Z4248⟩,⟨⟨(R u91 Z1379 91),Z5595,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,(R Z7022 u70 70),Z2361,Z2361⟩,Z3267,(R Z4608 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4696 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1403 27),(R Z5680 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2429 u112 112),Z7262,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3305⟩,⟨⟨(R u27 Z522 27),Z5116,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1572 27),(R Z5858 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R u52 Z2673 52) u56 56),Z3615⟩,⟨⟨(R u80 (R u71 Z759 71) 80),(R Z5293 u112 112),(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R u101 Z1895 101),(R (R (R Z6715 u4 4) u68 68) u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2935 121),Z3874⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z5457 u22 22) u112 112),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2207,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2207,Z2207⟩,Z3175,(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4942,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1483,Z5716,Z1483,Z1483⟩,⟨(R u121 Z2529 121),(R Z7371 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3373⟩,⟨⟨(R u80 Z603 80),Z5148,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u80 Z1642 80),(R (R Z5974 u4 4) u68 68),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3670⟩,⟨⟨(R u65 Z859 65),(R Z5333 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1998 101),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2954 57),Z4076⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R (R Z5490 u22 22) u56 56) u112 112),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6911 u70 70),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3202,Z4464⟩⟩,⟨⟨⟨Z406,Z5003,Z406,Z406⟩,⟨Z1516,(R Z5771 u112 112),Z1516,Z1516⟩,⟨Z2584,Z7740,Z2584,Z2584⟩,Z3447⟩,⟨⟨(R Z670 u69 69),(R Z5183 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1735 u38 38),(R Z6058 u70 70),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2829 u56 56),Z3749⟩,⟨⟨Z925,(R Z5378 u56 56),Z925,Z925⟩,⟨Z2122,(R (R Z6795 u4 4) u68 68),Z2122,Z2122⟩,(R u57 (R u27 Z3014 27) 57),Z4168⟩,⟨⟨Z1350,(R (R Z5568 u56 56) u112 112),Z1350,Z1350⟩,⟨Z2329,(R Z6996 u70 70),Z2329,Z2329⟩,Z3245,Z4552⟩⟩,⟨⟨⟨Z491,Z5079,Z491,Z491⟩,⟨Z1545,(R Z5812 u56 56),Z1545,Z1545⟩,⟨(R Z2642 u116 116),(R Z7807 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3548⟩,⟨⟨Z703,Z5206,Z703,Z703⟩,⟨Z1814,Z6498,Z1814,Z1814⟩,Z2856,Z3821⟩,⟨⟨(R u91 Z970 91),(R Z5408 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z2158 108),(R (R Z6838 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3112 57),Z4272⟩,⟨⟨(R u91 Z1383 91),Z5608,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z7036 u70 70),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3274,(R Z4624 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22080 ok22080)
