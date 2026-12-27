import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s42753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 1071953475719888944) (lf 57349)) (node (lf 53328528793625) (lf 1116999922454822970) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311901) (lf 1026915283644481566) (lf 68723839311901) (lf 68723839311901)) (node (lf 125909316706469) (lf 15973376110) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110511187435657) (lf 3539273) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154436131) (lf 864776900026302492) (lf 3154436131) (lf 3154436131)) (node (lf 8412670172895966150788) (lf 8412580087702768582708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091627) (lf 738665109706276872) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567594819598) (lf 6198817661073102192664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510330785989) (lf 98415686418444) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 120955675049996) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 134152768102578) (lf 1135001674567352348) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218709) (lf 87969520574496) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054703836) (lf 8707745992987516633114) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1204359) (lf 3309861) (lf 1071953476928258096) (lf 1204359)) (node (lf 88521223381137) (lf 1026930679290298440) (lf 88521223381137) (lf 88521223381137)) (node (lf 8523341855) (lf 810742502201393192) (lf 8523341855) (lf 8523341855)) (node (lf 1612353545167495206) (lf 12013535312) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 95117487743109) (lf 3359063) (lf 95117487743109) (lf 95117487743109)) (node (lf 31338833158153) (lf 131952670801960) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328519692063621130) (lf 1080980471687053376) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503584176538449985582) (lf 882780299124572168) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2080579607) (lf 107212988088350) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 7896017195049270280216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711950551) (lf 98415820636174) (lf 16711950551) (lf 16711950551)) (node (lf 1040503) (lf 87970459942926) (lf 1040503) (lf 1040503))) (node (node (lf 51131384602653) (lf 878307491728326696) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466535) (lf 8264952078723155656732) (lf 1466535) (lf 1466535)) (node (lf 17114603735) (lf 1062947929356861476) (lf 17114603735) (lf 17114603735)) (node (lf 70927023611969) (lf 96767761055776) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 565253) (lf 3391797) (lf 1071964470836330564) (lf 565253)) (node (lf 2617548835) (lf 1117010368419266646) (lf 2617548835) (lf 2617548835)) (node (lf 35738221944865) (lf 9298185926231953539112) (lf 35738221944865) (lf 35738221944865)) (node (lf 16711983273) (lf 76974940848136) (lf 16711983273) (lf 16711983273))) (node (node (lf 96216999387271) (lf 3375461) (lf 96216999387271) (lf 96216999387271)) (node (lf 11342749833) (lf 1135009370343440442) (lf 11342749833) (lf 11342749833)) (node (lf 14832738445) (lf 9150621013826612281444) (lf 14832738445) (lf 14832738445)) (node (lf 132507192107185) (lf 1071931486695702536) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619768329) (lf 136352529252472) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849681) (lf 8486511163792654336024) (lf 132503030849681) (lf 132503030849681)) (node (lf 1117015867253227672) (lf 84666422288410) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056315) (lf 107761669537806) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 116561320181844) (lf 1302559) (lf 1302559)) (node (lf 8120705081) (lf 1080969474154692636) (lf 8120705081) (lf 8120705081)) (node (lf 70925010214945) (lf 107764152565820) (lf 70925010214945) (lf 70925010214945)) (node (lf 3358983) (lf 10738466848) (lf 3358983) (lf 3358983)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 120954869743696) (lf 11208302727)) (node (lf 10773348927598900822020) (lf 136355549569144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 138554572636284) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 84671522357256) (lf 16040960235) (lf 16040960235))) (node (node (lf 97317584773263) (lf 3211631) (lf 97317584773263) (lf 97317584773263)) (node (lf 15906218149) (lf 138554572406908) (lf 15906218149) (lf 15906218149)) (node (lf 5839167571) (lf 9127780360) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 720652911562194956) (lf 2056439) (lf 2056439))) (node (node (lf 32437673615379) (lf 1144021517937393688) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855301943827363070096) (lf 774711505353768988) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14698569883) (lf 87964957171744) (lf 14698569883) (lf 14698569883)) (node (lf 70926889607277) (lf 720660606801412122) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10805829783) (lf 878307492533633076) (lf 10805829783) (lf 10805829783)) (node (lf 67624059232283) (lf 9371954881531346681884) (lf 67624059232283) (lf 67624059232283)) (node (lf 59930162520133) (lf 990899682174271556) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260687) (lf 8781532974780047196196) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 11811815472) (lf 155655)) (node (lf 10625612834976808796184) (lf 954870336271843392) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11658900736126696767516) (lf 8264952079822667284510) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16443547845) (lf 1466496) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3342667) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745435815) (lf 1116978479159509020) (lf 11745435815) (lf 11745435815)) (node (lf 180324806459400) (lf 1080989266974900276) (lf 180324806459400) (lf 180324806459400)) (node (lf 132507057627309) (lf 8707601867903835865096) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704687635) (lf 3375485) (lf 5704687635) (lf 5704687635)) (node (lf 16040468655) (lf 8264852997332330070040) (lf 16040468655) (lf 16040468655)) (node (lf 134705007206597) (lf 9396215820) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980582645) (lf 990868890010124300) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521691) (lf 878300893987373086) (lf 51129505521691) (lf 51129505521691)) (node (lf 466983) (lf 8264925057125391384604) (lf 466983) (lf 466983)) (node (lf 121510330736797) (lf 98417297031204) (lf 121510330736797) (lf 121510330736797)) (node (lf 14093889002893577470014) (lf 130852219371546) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 1597587) (lf 3424553) (lf 655420) (lf 1597587)) (node (lf 123705863938193) (lf 1135017070347386952) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114341567) (lf 8264925063722461151272) (lf 17114341567) (lf 17114341567)) (node (lf 16175128805) (lf 1071977665580089436) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552966797) (lf 3178845) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920724719606218145800) (lf 16107536528) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925325) (lf 9150593972437638709312) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 129751499767816) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080563207) (lf 107214061830190) (lf 2080563207) (lf 2080563207)) (node (lf 167129056133160) (lf 7896044216647034552344) (lf 167129056133160) (lf 167129056133160)) (node (lf 15101239497) (lf 9530433550) (lf 15101239497) (lf 15101239497)) (node (lf 2089207) (lf 8781370833098833657870) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569869) (lf 1008913530189774888) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023615) (lf 9150395794262824747036) (lf 2023615) (lf 2023615)) (node (lf 17114554527) (lf 98417297588260) (lf 17114554527) (lf 17114554527)) (node (lf 70926620958785) (lf 882793492458733600) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 14764703824) (lf 13221568645)) (node (lf 1351843) (lf 131956429316192) (lf 1351843) (lf 1351843)) (node (lf 96716463925156082222497824) (lf 1144046258022760488) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16174882985) (lf 8781280757807751200776) (lf 16174882985) (lf 16174882985))) (node (node (lf 96217938911367) (lf 3359079) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416524425) (lf 131954281414720) (lf 12416524425) (lf 12416524425)) (node (lf 7449747535) (lf 1144052859924365436) (lf 7449747535) (lf 7449747535)) (node (lf 958563) (lf 8781289767206029213708) (lf 958563) (lf 958563))) (node (node (lf 10330428900450345598984) (lf 107213927677976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766673) (lf 9298194924635115274264) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 10335182874) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 120955809267726) (lf 8523833435) (lf 8523833435))) (node (node (lf 18144022421519) (lf 136352529481848) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526453) (lf 9298059818845317169180) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 2023484) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 87969520812064) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3440961) (lf 1071977666184069212) (lf 1122313)) (node (lf 125906229502117) (lf 1144050657881211000) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9150422825756193669166) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 8781343808202534502408) (lf 16040943843) (lf 16040943843))) (node (node (lf 97317584773257) (lf 3482023) (lf 97317584773257) (lf 97317584773257)) (node (lf 130304007577741) (lf 5829873772398985314328) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 135798813491208) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 738667310071709708) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897477251082) (lf 837755296490422283) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417827) (lf 7084306414808068325404) (lf 417827) (lf 417827)) (node (lf 68725718605909) (lf 10737836064) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492573) (lf 7231862351899992031258) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87421577519247) (lf 1026927929504596020) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325083) (lf 9150620974244193681436) (lf 12819325083) (lf 12819325083)) (node (lf 59930162274341) (lf 1466448) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195157) (lf 129753378816036) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 11812208688) (lf 286739)) (node (lf 10625756967207516209176) (lf 1035935129564659776) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 9297969747952281223198) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 135804450734160) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 106507) (lf 3260753) (lf 106507) (lf 106507)) (node (lf 11745419399) (lf 94568604368926) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 9298276004821570879540) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 792708306576998408) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704687641) (lf 3383707) (lf 5704687641) (lf 5704687641)) (node (lf 131403519221903) (lf 9297870665461944008728) (lf 131403519221903) (lf 131403519221903)) (node (lf 188024407908374) (lf 990890333708189708) (lf 188024407908374) (lf 188024407908374)) (node (lf 16980549861) (lf 8707854071681992327180) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 1026927928028200990) (lf 33537051025421) (lf 33537051025421)) (node (lf 417815) (lf 9150368772665060474908) (lf 417815) (lf 417815)) (node (lf 8265136760400524181660) (lf 11006271524) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816703) (lf 1071941381092147226) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 872488965) (lf 3359023) (lf 1048636) (lf 872488965)) (node (lf 123708011454617) (lf 1026937276360065108) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 1080962877890134056) (lf 12819226783) (lf 12819226783)) (node (lf 16175128777) (lf 1112519965682810988) (lf 16175128777) (lf 16175128777))) (node (node (lf 918828892453732493) (lf 3293533) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824393) (lf 900818891184865332) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794243) (lf 1135039060378615872) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 1062924286098538504) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893319) (lf 109964250185800) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 9150422813661565763608) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295834777) (lf 1062947927880466446) (lf 14295834777) (lf 14295834777)) (node (lf 1693423836756623476) (lf 8117306060842591354894) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 121506572230797) (lf 1116999921246863400) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076653869361316282518) (lf 8486340029205837201436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465285902494) (lf 12013928496) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 14167680481138641207360) (lf 107762877497376) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1105927) (lf 3506487) (lf 129757136912476) (lf 1105927)) (node (lf 1351717) (lf 1035953271707844708) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 131953476337716) (lf 106115288670369) (lf 106115288670369)) (node (lf 1080990369708572840) (lf 78074452492296) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 927837190414786694) (lf 3539303) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128654538801314) (lf 131956428898400) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695887) (lf 806222407751811080) (lf 1695887) (lf 1695887)) (node (lf 1007667) (lf 7231817308207136849932) (lf 1007667) (lf 1007667))) (node (node (lf 101715631349897) (lf 900827138058944536) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607913) (lf 6641539521041959993372) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107586587) (lf 135800021450778) (lf 6107586587) (lf 6107586587)) (node (lf 16980599003) (lf 990869989521752078) (lf 16980599003) (lf 16980599003))) (node (node (lf 86440483642843358226989070) (lf 900827139535339566) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953526441) (lf 1080980469271134236) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 129754385449020) (lf 6913040483) (lf 6913040483)) (node (lf 3178765) (lf 8117360116132747804708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205143286557491204) (lf 3227973) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412490009117514285188) (lf 1026904287588679704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868501719538221060) (lf 9298194936729743179822) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056427) (lf 720650711196762120) (lf 2056427) (lf 2056427))) (node (node (lf 792721505079378056) (lf 3473779) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 61026184060967) (lf 6862891440528599253016) (lf 61026184060967) (lf 61026184060967)) (node (lf 8043744303020015894674) (lf 1071955126732570632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 8781442889593360089100) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 900827138327379996) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861204) (lf 87966299349024) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419804) (lf 792718202181648410) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12819095707) (lf 1135014320561684532) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026805) (lf 9372062967922403770396) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134568224772871192612) (lf 14765416540) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3326229) (lf 1062939679261327396) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3391779) (lf 96765613834288) (lf 1106053)) (node (lf 106113677910169) (lf 1144021520621748288) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 9150593953745941037086) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 135805524607056) (lf 1892455) (lf 1892455))) (node (node (lf 1206980094170578948) (lf 3375445) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1384489) (lf 1134993977180651550) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 9150593969139103825978) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 9127297032) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645553180690) (lf 3211649) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 16040583343) (lf 8486258962213521129496) (lf 16040583343) (lf 16040583343)) (node (lf 14430150857) (lf 806229005224329230) (lf 14430150857) (lf 14430150857)) (node (lf 16443547829) (lf 7231817309306648477710) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093911069) (lf 1144021518340046878) (lf 4093911069) (lf 4093911069)) (node (lf 1515687) (lf 7084360458003596869660) (lf 1515687) (lf 1515687)) (node (lf 9298167940976408625308) (lf 98417297195044) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023841377) (lf 738678305187987488) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 106501) (lf 3211569) (lf 130855037943876) (lf 106501)) (node (lf 8265006124671624773776) (lf 1135023667417153620) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356260913) (lf 9150422822457658785832) (lf 35738356260913) (lf 35738356260913)) (node (lf 16712081637) (lf 5903588682303826657288) (lf 16712081637) (lf 16712081637))) (node (node (lf 9961448981879698046982) (lf 3440993) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318121808009) (lf 131953476108340) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738501) (lf 1144046260170244168) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762365821102) (lf 8781641045777941495816) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7895918115861830975622) (lf 123158389719136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524493969) (lf 8265042148516679974936) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950489) (lf 806232304564568090) (lf 16711950489) (lf 16711950489)) (node (lf 2040053) (lf 8781442890692871716878) (lf 2040053) (lf 2040053))) (node (node (lf 120957017759898) (lf 107214464712756) (lf 120957017759898) (lf 120957017759898)) (node (lf 3825639449) (lf 7379562406379015110684) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 96765009854512) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 10738073632) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 15838740588) (lf 2617368583)) (node (lf 55528894308389) (lf 1144039662764933220) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624206496) (lf 954868685662224448) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925227) (lf 8781289765007005958152) (lf 1925227) (lf 1925227))) (node (node (lf 88520417992845) (lf 3260781) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879686309) (lf 1135032460087623780) (lf 11879686309) (lf 11879686309)) (node (lf 1513262256791076936) (lf 98415417982984) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056437) (lf 6493974566855176880140) (lf 2056437) (lf 2056437))) (node (node (lf 828750302635278472) (lf 1035935126880305176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497320616) (lf 8486213928416270598172) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832853147) (lf 1112519960179884058) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 8707854072781503954958) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357615255) (lf 131954482987054) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622825) (lf 8486511165991677591580) (lf 16711622825) (lf 16711622825)) (node (lf 106993846205060452603936802) (lf 13154312260) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3293453) (lf 1071946878650122276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 84122371432583) (lf 3375433) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368103) (lf 94568470151196) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 8486340042399976734772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 200118431989860) (lf 8707583853505326350344) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 221203) (lf 3408249) (lf 221203) (lf 221203)) (node (lf 61026049777679) (lf 8486204919017992585240) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433477) (lf 1112473779751305228) (lf 7852433477) (lf 7852433477)) (node (lf 8121131109) (lf 107761535320076) (lf 8121131109) (lf 8121131109))) (node (node (lf 981871590655615122) (lf 1026927927893983260) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094074917) (lf 864785696924631068) (lf 4094074917) (lf 4094074917)) (node (lf 12839492374438441811996) (lf 990890335050367008) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1139548161054703836) (lf 990876586591354906) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1318945) (lf 954870335869190202) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 6862945487022662680606) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789637) (lf 15839158380) (lf 15369789637) (lf 15369789637)) (node (lf 3490073) (lf 1071946879858491428) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 107763951239216) (lf 155653)) (node (lf 53330676293663) (lf 1135014320964337722) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810909) (lf 1135001674701570078) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443613413) (lf 15972884590) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261177481) (lf 3162443) (lf 110512261177481) (lf 110512261177481)) (node (lf 6912532515) (lf 954848892573876252) (lf 6912532515) (lf 6912532515)) (node (lf 1646665) (lf 1080969475765305396) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 90169080578056) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 945853788618670227) (lf 3539321) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702695) (lf 774706007527112728) (lf 11879702695) (lf 11879702695)) (node (lf 14832804037) (lf 882803942651101196) (lf 14832804037) (lf 14832804037)) (node (lf 8389566517) (lf 129751768203276) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214830107) (lf 1144021518205829148) (lf 2214830107) (lf 2214830107)) (node (lf 1098979476296319140) (lf 6862972507520915324956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890928797) (lf 98417029152800) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104597410012) (lf 10335420442) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1335431) (lf 3326245) (lf 13153894460) (lf 1335431)) (node (lf 106113677893785) (lf 1035937878545055816) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575611) (lf 864785697729937448) (lf 12953575611) (lf 12953575611)) (node (lf 16040911075) (lf 8590909520) (lf 16040911075) (lf 16040911075))) (node (node (lf 95118293082253) (lf 3424599) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339370061833) (lf 98967590404148) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695949) (lf 9298113881832055013440) (lf 1695949) (lf 1695949)) (node (lf 13503584176538181550126) (lf 882780302345797640) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1677910023) (lf 107213659177000) (lf 1677910023) (lf 1677910023)) (node (lf 1450033) (lf 8412526029114077249560) (lf 1450033) (lf 1450033)) (node (lf 15101255833) (lf 882803942785318926) (lf 15101255833) (lf 15101255833)) (node (lf 974951) (lf 720654011073822734) (lf 974951) (lf 974951))) (node (node (lf 4093878285) (lf 900827139132686376) (lf 4093878285) (lf 4093878285)) (node (lf 1466519) (lf 8412526031313100505116) (lf 1466519) (lf 1466519)) (node (lf 17114603727) (lf 1071955128611618852) (lf 17114603727) (lf 17114603727)) (node (lf 70926889590881) (lf 792721500716531744) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630814725) (lf 3473717) (lf 107760730112068) (lf 4630814725)) (node (lf 6644080675) (lf 1135024766928781398) (lf 6644080675) (lf 6644080675)) (node (lf 70922862567473) (lf 9150620980841263448104) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369576617) (lf 630578719991365640) (lf 15369576617) (lf 15369576617))) (node (node (lf 96217938927759) (lf 3391845) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716705222793) (lf 900825488254632000) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906480269) (lf 1135039062794535012) (lf 15906480269) (lf 15906480269)) (node (lf 16175194289) (lf 78074720927756) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214797321) (lf 138551552508028) (lf 2214797321) (lf 2214797321)) (node (lf 106114751766697) (lf 9150593950447406153752) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117010369560772760) (lf 98416625942554) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523849851) (lf 882783597659455502) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022454295) (lf 123158389948512) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825541145) (lf 9150449837458353291292) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401323032608) (lf 491571) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3383707) (lf 990879885126402080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3309885) (lf 1071986461069115472) (lf 10134610055)) (node (lf 10773348927599102173188) (lf 138554572824700) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 680003) (lf 8486313017503677579310) (lf 680003) (lf 680003)) (node (lf 15906726115) (lf 693629114774667272) (lf 15906726115) (lf 15906726115))) (node (node (lf 88520417976457) (lf 3285391) (lf 88520417976457) (lf 88520417976457)) (node (lf 15906218125) (lf 139654084034686) (lf 15906218125) (lf 15906218125)) (node (lf 6107603027) (lf 16577003528) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 8117288045344570212364) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 878288799225069596) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466419) (lf 6420223628153316507676) (lf 1466419) (lf 1466419)) (node (lf 16846119067) (lf 98417028595744) (lf 16846119067) (lf 16846119067)) (node (lf 68727732019293) (lf 87971265249306) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 105014166282383) (lf 900827139937992756) (lf 105014166282383) (lf 105014166282383)) (node (lf 11585104751533025091634) (lf 8486529180390187106332) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 59930162520101) (lf 1071964475467087940) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293455) (lf 882795695508586532) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286727) (lf 3440927) (lf 120958090969136) (lf 286727)) (node (lf 10625756950164884652056) (lf 963877535526600768) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11658900734477227950108) (lf 8412526032412612132894) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16443547813) (lf 1048695) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793297612932) (lf 3178833) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15503532199) (lf 1134992877669023772) (lf 15503532199) (lf 15503532199)) (node (lf 180325276262408) (lf 9298185932829023305780) (lf 180325276262408) (lf 180325276262408)) (node (lf 139104127590573) (lf 8781388844198808289288) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3557007385) (lf 3416479) (lf 3557007385) (lf 3557007385)) (node (lf 131403519221927) (lf 8412426949922274918424) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364932) (lf 16577036300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114405) (lf 1062926485121794060) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946378253) (lf 878307491057238046) (lf 1946378253) (lf 1946378253)) (node (lf 466967) (lf 8412499009715336232988) (lf 466967) (lf 466967)) (node (lf 139103053717661) (lf 135800692375588) (lf 139103053717661) (lf 139103053717661)) (node (lf 14093889002893308969022) (lf 10335813658) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 1597603) (lf 3457321) (lf 14764703804) (lf 1597603)) (node (lf 123708011454621) (lf 1144024269602144328) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 6862999535715749363752) (lf 12819325103) (lf 12819325103)) (node (lf 16711999717) (lf 120954869743667) (lf 16711999717) (lf 16711999717))) (node (node (lf 774704907479523460) (lf 3195229) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318121824421) (lf 138550009004156) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695939) (lf 9298167925027583557696) (lf 1695939) (lf 1695939)) (node (lf 140203907735759) (lf 130851011411976) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838725143) (lf 107214464483380) (lf 5838725143) (lf 5838725143)) (node (lf 167130062790702) (lf 8264979098121896673304) (lf 167130062790702) (lf 167130062790702)) (node (lf 16711950549) (lf 16577052686) (lf 16711950549) (lf 16711950549)) (node (lf 2023655) (lf 6493992582353198022670) (lf 2023655) (lf 2023655))) (node (node (lf 85837127663781805736280076) (lf 1026927928699289640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1368215) (lf 9297969746852769595420) (lf 1368215) (lf 1368215)) (node (lf 17114521759) (lf 90168544387108) (lf 17114521759) (lf 17114521759)) (node (lf 14167680482238421467200) (lf 10737909792) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 15838576720) (lf 11074117765)) (node (lf 15235063971) (lf 1117015865977405536) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241696) (lf 837768498280611892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16711753897) (lf 630578723212591112) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198828687) (lf 3408231) (lf 113811198828687) (lf 113811198828687)) (node (lf 6789194545579406164104) (lf 1135012668878323776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465167) (lf 16576380979) (lf 5436465167) (lf 5436465167)) (node (lf 958515) (lf 639588121490604044) (lf 958515) (lf 958515))) (node (node (lf 88520954929289) (lf 878300893584719896) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607917) (lf 6198817663272125448220) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241869907) (lf 12013748250) (lf 6241869907) (lf 6241869907)) (node (lf 8523833403) (lf 129751902421006) (lf 8523833403) (lf 8523833403))) (node (node (lf 34636831121423) (lf 138551552737404) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622761) (lf 9371846795140289593372) (lf 12416622761) (lf 12416622761)) (node (lf 15101304993) (lf 120952453562419) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 1071944680835235872) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666164743) (lf 3547567) (lf 22541666164743) (lf 22541666164743)) (node (lf 125906229436549) (lf 1144052856904466556) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 9371846805035894243374) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 693629117995892744) (lf 16846282987) (lf 16846282987))) (node (node (lf 720655664502898824) (lf 3359091) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 130303739076749) (lf 6198808653873847435288) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 990866690986631176) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 8117306059743079727116) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957988797898440714) (lf 837755297094647836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 417811) (lf 8264898035527627112476) (lf 417811) (lf 417811)) (node (lf 68725987057749) (lf 12013797408) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492541) (lf 90170288537626) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671579287) (lf 1035935128759353396) (lf 10671579287) (lf 10671579287)) (node (lf 16845889723) (lf 9298194926834138529820) (lf 16845889723) (lf 16845889723)) (node (lf 64328208785445) (lf 974928) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227925) (lf 130852890460196) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 990888681219424304) (lf 548883)) (node (lf 88521357631641) (lf 131954483134528) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 9298023791147809767454) (lf 4362592303) (lf 4362592303)) (node (lf 130307497435301) (lf 129749620490291) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 122891) (lf 3293521) (lf 122891) (lf 122891)) (node (lf 15503581351) (lf 810734804009386014) (lf 15503581351) (lf 15503581351)) (node (lf 1646729) (lf 8412580091001303466042) (lf 1646729) (lf 1646729)) (node (lf 9298240007368015970476) (lf 8117360100739585015816) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704687645) (lf 3408255) (lf 5704687645) (lf 5704687645)) (node (lf 11745419407) (lf 6641584554839210524696) (lf 11745419407) (lf 11745419407)) (node (lf 1761491) (lf 1062947927746248716) (lf 1761491) (lf 1761491)) (node (lf 16980549845) (lf 8781641047976964751372) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069837) (lf 131954482855966) (lf 51129237069837) (lf 51129237069837)) (node (lf 93696104730989123072213014) (lf 9297942725255005323292) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344028) (lf 12013830180) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114718399) (lf 84670985928730) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 73733) (lf 3440943) (lf 13153992772) (lf 73733)) (node (lf 123708011454609) (lf 1035944475614822484) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325167) (lf 9150395800859894513704) (lf 17114325167) (lf 17114325167)) (node (lf 16175128745) (lf 129754385612908) (lf 16175128745) (lf 16175128745))) (node (node (lf 918828892453707908) (lf 3342685) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879653543) (lf 954862086713409588) (lf 11879653543) (lf 11879653543)) (node (lf 1925315) (lf 1144046259633373248) (lf 1925315) (lf 1925315)) (node (lf 9372026984762366017742) (lf 1071931485487497224) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429659287) (lf 116557896908867) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526737) (lf 9297996766251510611992) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711852185) (lf 1071955127135223822) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 96766553096206) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682637) (lf 1135014319756378152) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 1144037465285836958) (lf 16577331248) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3162371) (lf 882793493264105504) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 130856648556636) (lf 1006706695)) (node (lf 29139809902627) (lf 131956697751652) (lf 29139809902627) (lf 29139809902627)) (node (lf 869299194036617376) (lf 1135006073687605300) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1117019166727536808) (lf 639585919246123016) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 927837191354318991) (lf 3178861) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 128655344124076) (lf 1135030261064368224) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040714383) (lf 806229004821676040) (lf 16040714383) (lf 16040714383)) (node (lf 811091) (lf 84671790792716) (lf 811091) (lf 811091))) (node (node (lf 10805780617) (lf 954870333587488792) (lf 10805780617) (lf 10805780617)) (node (lf 132503030800529) (lf 6862900449926877265948) (lf 132503030800529) (lf 132503030800529)) (node (lf 1810651) (lf 990890334647713818) (lf 1810651) (lf 1810651)) (node (lf 16980598971) (lf 1062927584633421838) (lf 16980598971) (lf 16980598971))) (node (node (lf 10551816850933027127318) (lf 954870335063883822) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12953526425) (lf 9150539909450900865052) (lf 12953526425) (lf 12953526425)) (node (lf 6778806307) (lf 130853897093180) (lf 6778806307) (lf 6778806307)) (node (lf 3195149) (lf 792723702961012772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152082650513412) (lf 3260741) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8412526037914533249156) (lf 131951597060120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 7379535397975390371892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 87970057289736) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079361672) (lf 3506547) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34637904994319) (lf 7379400274593406222360) (lf 34637904994319) (lf 34637904994319)) (node (lf 1744981) (lf 98415418540040) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 882782497342455820) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073885339) (lf 954870333855924252) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466515) (lf 9297915703657241051164) (lf 1466515) (lf 1466515)) (node (lf 12839366271999406669852) (lf 98417028759584) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658288700) (lf 8117360110635189665818) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10671546511) (lf 1144021519816441908) (lf 10671546511) (lf 10671546511)) (node (lf 35738222026781) (lf 9372080982320913285148) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134604253569890156580) (lf 14764925020) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375385) (lf 1071946878650286116) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3457315) (lf 8707854091473201627184) (lf 1204357)) (node (lf 106113677910161) (lf 954873085252239432) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341883) (lf 8486529181489698734110) (lf 8523341883) (lf 8523341883)) (node (lf 1612353545167495266) (lf 130853897093200) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 147335430619140) (lf 3391829) (lf 147335430619140) (lf 147335430619140)) (node (lf 22542605918217) (lf 94569275457576) (lf 22542605918217) (lf 22542605918217)) (node (lf 647179) (lf 1080989267377553466) (lf 647179) (lf 647179)) (node (lf 69826438291503) (lf 990866690986704904) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981059645284696068) (lf 3309953) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 16040452239) (lf 9150341748868272947224) (lf 16040452239) (lf 16040452239)) (node (lf 16711868629) (lf 806234502782550030) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 84671925010446) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241394717) (lf 107213927809064) (lf 6241394717) (lf 6241394717)) (node (lf 1515671) (lf 7379508363183486566428) (lf 1515671) (lf 1515671)) (node (lf 15101288663) (lf 90167940087844) (lf 15101288663) (lf 15101288663)) (node (lf 70927023841345) (lf 8117306070738196004896) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 13154385988) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 1144030866671910996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356260897) (lf 9371846801737359360040) (lf 35738356260897) (lf 35738356260897)) (node (lf 16175112393) (lf 6051162634893771505672) (lf 16175112393) (lf 16175112393))) (node (node (lf 9961593097067773902854) (lf 3490145) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879653541) (lf 1135006071808557108) (lf 11879653541) (lf 11879653541)) (node (lf 15906480325) (lf 1117024664016584800) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762097385646) (lf 990866693402886152) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 125357412974692) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 9371846792941266337816) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711753881) (lf 738675004706947098) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 882783596854083598) (lf 16712114361) (lf 16712114361))) (node (node (lf 990879889489084556) (lf 107214867365946) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120639541) (lf 7822284264148849655836) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313297) (lf 990888681219186736) (lf 70925010313297) (lf 70925010313297)) (node (lf 3326211) (lf 120957017227296) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9666265043505212620807) (lf 3506491) (lf 15972958318) (lf 9666265043505212620807)) (node (lf 10773132748219717271556) (lf 131956831969382) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 869299194036617376) (lf 1008911881190768704) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449976939) (lf 639585922467348488) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015053) (lf 3309933) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686285) (lf 1144039659342381156) (lf 11879686285) (lf 11879686285)) (node (lf 184723389923400) (lf 882803942382665736) (lf 184723389923400) (lf 184723389923400)) (node (lf 2007267) (lf 720652910220017676) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 131954482806808) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 1080950782456741916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794259) (lf 84670985691162) (lf 1794259) (lf 1794259)) (node (lf 16846119099) (lf 8781641049076476379150) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357615247) (lf 1116999921649516590) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622809) (lf 1080987066340999196) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 16577495108) (lf 15504023779) (lf 15504023779)) (node (lf 3326221) (lf 107763145932836) (lf 3326221) (lf 3326221)))) (node (node (node (lf 84122371432581) (lf 3408201) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751782947) (lf 783712106733486108) (lf 2751782947) (lf 2751782947)) (node (lf 7822338331541218279556) (lf 9150422829054728552500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 200119438647402) (lf 8781370829800298774536) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 679955) (lf 3424633) (lf 679955) (lf 679955)) (node (lf 61027123585039) (lf 1080949682676662296) (lf 61027123585039) (lf 61027123585039)) (node (lf 12544308438262509879364) (lf 806232303625043980) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131093) (lf 882782498147827724) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983952629915) (lf 1035935127148740636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93091568025198314593337380) (lf 954857689472204828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890978005) (lf 1112510064977739808) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105000128748) (lf 1071941381091983386) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 18144022470681) (lf 1008913531397734458) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860061) (lf 8486258965512056012830) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369789605) (lf 15838666860) (lf 15369789605) (lf 15369789605)) (node (lf 3162395) (lf 882802288551755824) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 882802289357127728) (lf 286725)) (node (lf 53330676293661) (lf 1144021520219095098) (lf 53330676293661) (lf 53330676293661)) (node (lf 11658630518499585720348) (lf 1080959578684112926) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15906676933) (lf 16577839214) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 3195211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154436103) (lf 1008892088102420508) (lf 3154436103) (lf 3154436103)) (node (lf 44535120437257) (lf 8265042163909842763828) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 738665111048454152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3556974611) (lf 3187075) (lf 3556974611) (lf 3556974611)) (node (lf 12819243183) (lf 6862900447727854010392) (lf 12819243183) (lf 12819243183)) (node (lf 16443482325) (lf 9395658764) (lf 16443482325) (lf 16443482325)) (node (lf 7852564565) (lf 130851279847436) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 878294296917508126) (lf 18143888236557) (lf 18143888236557)) (node (lf 134152566751396) (lf 7822203199355556839452) (lf 134152566751396) (lf 134152566751396)) (node (lf 139103322218653) (lf 792723697793630244) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089087) (lf 120956614574106) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3375401) (lf 990899676335603772) (lf 1597575)) (node (lf 123705863938201) (lf 131954818703432) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575599) (lf 6641611585233067819048) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 1062970470351863900) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 3490135) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920724719606218145828) (lf 105564660170816) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679555) (lf 9298122889031309770816) (lf 1679555) (lf 1679555)) (node (lf 140203907735787) (lf 9127460872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838675991) (lf 11543904323) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622121) (lf 8486313005409049673752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430052505) (lf 9529876494) (lf 14430052505) (lf 14430052505)) (node (lf 974935) (lf 8117288046444081840142) (lf 974935) (lf 974935))) (node (node (lf 6241361933) (lf 954870334661230632) (lf 6241361933) (lf 6241361933)) (node (lf 1564839) (lf 8486313007608072929308) (lf 1564839) (lf 1564839)) (node (lf 17114603679) (lf 1112519960850972708) (lf 17114603679) (lf 17114603679)) (node (lf 70926889590849) (lf 8117360113933724549152) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 8707854102468317904964) (lf 9463472261)) (node (lf 10699552943005363372067) (lf 1026943873429831776) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 70922862567457) (lf 1117024660258488360) (lf 70922862567457) (lf 70922862567457)) (node (lf 16712081609) (lf 8117197971152999383048) (lf 16712081609) (lf 16712081609))) (node (node (lf 113810124972175) (lf 3457381) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416589993) (lf 1008911879311720512) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472097415308) (lf 1135043461646352504) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177905) (lf 639588118269378572) (lf 16175177905) (lf 16175177905))) (node (node (lf 3825475609) (lf 139651064135806) (lf 3825475609) (lf 3825475609)) (node (lf 97318390276241) (lf 8486529178191163850776) (lf 97318390276241) (lf 97318390276241)) (node (lf 1117015867253129368) (lf 135800021286938) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615707) (lf 882783600880680974) (lf 8389615707) (lf 8389615707))) (node (node (lf 18144022454287) (lf 125357413204068) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639529) (lf 9298023790048298139676) (lf 8120639529) (lf 8120639529)) (node (lf 1585337444088905760) (lf 1466428) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3424519) (lf 1062937480238071840) (lf 3424519) (lf 3424519)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 129750962896976) (lf 11208351879)) (node (lf 125906229436579) (lf 139654084452478) (lf 125906229436579) (lf 125906229436579)) (node (lf 811075) (lf 8412553062806469427246) (lf 811075) (lf 811075)) (node (lf 16846266603) (lf 8117261021547782684680) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316510998665) (lf 3309935) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318390243469) (lf 1135043455203901560) (lf 97318390243469) (lf 97318390243469)) (node (lf 102157552558725185994768402) (lf 74772159815688) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023635) (lf 8781370831999322030092) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 878294296783290396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434227) (lf 6641584557038233780252) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 135800423940128) (lf 1810525) (lf 1810525)) (node (lf 68727732019261) (lf 720660608143589402) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10805829775) (lf 954870335466537012) (lf 10805829775) (lf 10805829775)) (node (lf 94905178124558541550665754) (lf 9150611967044938924060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 55531981545509) (lf 107764153057348) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326223) (lf 11006509092) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3473695) (lf 129754184122416) (lf 548871)) (node (lf 10625756967207516225564) (lf 1008913531800387648) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11658900736126696718364) (lf 8486313008707584557086) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15369543845) (lf 2023552) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399558) (lf 3211601) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745419427) (lf 1144000076923781148) (lf 11745419427) (lf 11745419427)) (node (lf 1646789) (lf 9150620987438333214772) (lf 1646789) (lf 1646789)) (node (lf 9298240007368016167116) (lf 738665114269679624) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704491033) (lf 3441021) (lf 5704491033) (lf 5704491033)) (node (lf 105015240155279) (lf 1080950782188306456) (lf 105015240155279) (lf 105015240155279)) (node (lf 1540295949585891350) (lf 98415686582284) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712114389) (lf 1071933684510752780) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878299) (lf 954870333990141982) (lf 4093878299) (lf 4093878299)) (node (lf 516147) (lf 8486285986010308657180) (lf 516147) (lf 516147)) (node (lf 139103053652125) (lf 882803944261713956) (lf 139103053652125) (lf 139103053652125)) (node (lf 14093884496544902529086) (lf 990876586591518746) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 873787397950718084) (lf 3506473) (lf 15838576700) (lf 873787397950718084)) (node (lf 106113677861009) (lf 963886881576763476) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325087) (lf 7084360464600666636328) (lf 12819325087) (lf 12819325087)) (node (lf 15504023721) (lf 120958292590684) (lf 15504023721) (lf 15504023721))) (node (node (lf 918820095555379332) (lf 3244381) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 92919941079177) (lf 837768496401563700) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 9371954901322555981888) (lf 1794255) (lf 1794255)) (node (lf 140203907735727) (lf 9127854088) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893331) (lf 107214867136570) (lf 10268893331) (lf 10268893331)) (node (lf 1369129474381430824) (lf 8412553050711841521688) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101239449) (lf 98415820800014) (lf 15101239449) (lf 15101239449)) (node (lf 2023639) (lf 90169483231246) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397517) (lf 1035935127954047016) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023591) (lf 8264979100320919928860) (lf 2023591) (lf 2023591)) (node (lf 1144037465285902542) (lf 96761050193968) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 14167680482238421270592) (lf 990879885126238240) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 15972810832) (lf 13221601413)) (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268019740704) (lf 864790096044884020) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117024664420122824) (lf 5682236760618164142088) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 783713206245908614) (lf 3424615) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12550791341) (lf 131954818285640) (lf 12550791341) (lf 12550791341)) (node (lf 7449731087) (lf 12013461584) (lf 7449731087) (lf 7449731087)) (node (lf 1007715) (lf 5903651734897633214476) (lf 1007715) (lf 1007715))) (node (node (lf 10805780631) (lf 878304192119652376) (lf 10805780631) (lf 10805780631)) (node (lf 132503030833297) (lf 774706007795548188) (lf 132503030833297) (lf 132503030833297)) (node (lf 8255152219) (lf 16577151002) (lf 8255152219) (lf 8255152219)) (node (lf 17114833147) (lf 130851414065166) (lf 17114833147) (lf 17114833147))) (node (node (lf 17044242358287) (lf 139651064365182) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416622745) (lf 8265096193911231774748) (lf 12416622745) (lf 12416622745)) (node (lf 1843361) (lf 120958292295740) (lf 1843361) (lf 1843361)) (node (lf 3227913) (lf 96768029491236) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 711652313672171544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 8486511175887282241582) (lf 1613893) (lf 1613893)) (node (lf 1958123) (lf 6051252706886319079432) (lf 1958123) (lf 1958123))) (node (node (lf 792713258540826760) (lf 3391859) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1062946280693858444) (lf 774704908015468568) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 990890333439754248) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 96766418878476) (lf 1859795) (lf 1859795))) (node (node (lf 87421711769747) (lf 878304192388087836) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482931) (lf 8412471988117571960860) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 10738393120) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 738675006653104154) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 105014032031887) (lf 131954483036212) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845856923) (lf 1135039057962696732) (lf 16845856923) (lf 16845856923)) (node (lf 13134604257418382426180) (lf 2023504) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277077) (lf 11006902308) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548899) (lf 3277089) (lf 1062946276331094064) (lf 548899)) (node (lf 88521357631633) (lf 1116999922857476160) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362592287) (lf 9371846796239801221150) (lf 4362592287) (lf 4362592287)) (node (lf 134705543946405) (lf 129754385449040) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 221195) (lf 3342673) (lf 221195) (lf 221195)) (node (lf 15503515783) (lf 1026907586123563038) (lf 15503515783) (lf 15503515783)) (node (lf 647235) (lf 9150485882748046737466) (lf 647235) (lf 647235)) (node (lf 9298226494919463764140) (lf 8781442887394336833544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182836931263069306884) (lf 3441023) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 16040452263) (lf 6862945483724127797272) (lf 16040452263) (lf 16040452263)) (node (lf 1761431) (lf 1071955127001006092) (lf 1761431) (lf 1761431)) (node (lf 16980549813) (lf 6051225688587089690638) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569883) (lf 1116999920575774750) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515699) (lf 9371729701549977747484) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811278492) (lf 16577232932) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1148555360443678910) (lf 7231862355198526914592) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 120959433146436) (lf 2483101701)) (node (lf 8264866511433774596240) (lf 131955624009812) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114325151) (lf 9297969753449839362088) (lf 17114325151) (lf 17114325151)) (node (lf 16711999689) (lf 130850474614894) (lf 16711999689) (lf 16711999689))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 11342766217) (lf 1008905282241953844) (lf 11342766217) (lf 11342766217)) (node (lf 1925339) (lf 9371900862525073948744) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017710) (lf 74775381278728) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429642899) (lf 116561319952468) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849709) (lf 1080969473886257176) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950537) (lf 78073915924494) (lf 16711950537) (lf 16711950537)) (node (lf 1693419988264583224) (lf 792711605111881742) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 87971467575436) (lf 1144021519011135528) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362543157) (lf 9297996768450533867548) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465017401502) (lf 96762392371248) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3195139) (lf 8707745996286051516448) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 14764998748) (lf 2617319431)) (node (lf 55528088969251) (lf 1117018065000661092) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115624272048) (lf 864793394579767354) (lf 106115624272048) (lf 106115624272048)) (node (lf 1117024664419893416) (lf 8117206978352254140424) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 927837191354310790) (lf 3195245) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128655344107682) (lf 131956697333860) (lf 128655344107682) (lf 128655344107682)) (node (lf 53331750412361) (lf 806234502379896840) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 693631313797922828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 1008913529116033048) (lf 12416458905) (lf 12416458905)) (node (lf 132504104607889) (lf 8264852999531353325596) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853203) (lf 1062947928685772826) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 1071934784022380558) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551816850933027094542) (lf 1008913530592428078) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 16711688377) (lf 9298113862040845713436) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 13153894451) (lf 7181492323) (lf 7181492323)) (node (lf 3244301) (lf 882795691481989156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083657170950) (lf 3293509) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8412526040113556504708) (lf 1134990678645768216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 8264979113515059462196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792478821) (lf 720650712538939400) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 61027123601455) (lf 7895909108658213191704) (lf 61027123601455) (lf 61027123601455)) (node (lf 5704933445) (lf 806222408020246540) (lf 5704933445) (lf 5704933445)) (node (lf 2007157) (lf 9395732492) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776339) (lf 963877533110681628) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 810742501396086812) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 87968916832288) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180253) (lf 882790193923850266) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12819095695) (lf 878307492936286266) (lf 12819095695) (lf 12819095695)) (node (lf 68723839311931) (lf 774711505487986718) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418382180388) (lf 16577691740) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424537) (lf 90168544067620) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 8781641067768174051376) (lf 1335429)) (node (lf 123705863954577) (lf 963880284506996808) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228243487) (lf 9150620975343705309214) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012121219110) (lf 135805658841168) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 147336437276682) (lf 3490133) (lf 147336437276682) (lf 147336437276682)) (node (lf 26940786663433) (lf 810740301567524904) (lf 26940786663433) (lf 26940786663433)) (node (lf 876611) (lf 9150611983537613340730) (lf 876611) (lf 876611)) (node (lf 13503584176538450182222) (lf 1071931485487333384) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10182981059645553131524) (lf 107212585435160) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 131403384938639) (lf 6862972505321892069400) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150809) (lf 806241099852414990) (lf 14430150809) (lf 14430150809)) (node (lf 9298276040562678857908) (lf 693632413309550606) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537319477261) (lf 878300894658461736) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023609) (lf 7822230220953321111580) (lf 2023609) (lf 2023609)) (node (lf 17114603739) (lf 135800692539428) (lf 17114603739) (lf 17114603739)) (node (lf 70927023808609) (lf 8707601881097975398432) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 990899676335702084) (lf 4630618117)) (node (lf 8265006124671490523280) (lf 1026938375871692886) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 70922862583857) (lf 8486511172588747358248) (lf 70922862583857) (lf 70922862583857)) (node (lf 16175112361) (lf 630578718649188360) (lf 16175112361) (lf 16175112361))) (node (node (lf 9961593105863866925062) (lf 3514795) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716168319113) (lf 864793392700719162) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758931085) (lf 1135039062526099552) (lf 13758931085) (lf 13758931085)) (node (lf 9372022478413690945710) (lf 8781713103371979554824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214797335) (lf 126456924602470) (lf 2214797335) (lf 2214797335)) (node (lf 106114751783057) (lf 7896161310237346398232) (lf 106114751783057) (lf 106114751783057)) (node (lf 1117015867253227720) (lf 806234503587856410) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114361) (lf 9529950222) (lf 16712114361) (lf 16712114361))) (node (node (lf 120956816408716) (lf 107215270019136) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362543145) (lf 8265006121918684200988) (lf 4362543145) (lf 4362543145)) (node (lf 53332555735073) (lf 1071955129416925232) (lf 53332555735073) (lf 53332555735073)) (node (lf 3514795) (lf 129753110380576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3195197) (lf 1062970465587003472) (lf 9597689991)) (node (lf 10773348927599102173218) (lf 1117019164512288870) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115221553312) (lf 131954281644096) (lf 106115221553312) (lf 106115221553312)) (node (lf 7315742819) (lf 6051225685288554807304) (lf 7315742819) (lf 7315742819))) (node (node (lf 88520417992841) (lf 3342701) (lf 88520417992841) (lf 88520417992841)) (node (lf 15906250925) (lf 1135033559599251558) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 9127223304) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007251) (lf 7231844329804901122060) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 1116999920173121560) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497320592) (lf 9150296715071022415900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2056411) (lf 738678303241830432) (lf 2056411) (lf 2056411)) (node (lf 9372081034554964132026) (lf 990869991937769486) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10805829787) (lf 1135014320159031342) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 107764152664132) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162383) (lf 882795692287361060) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92918464454789) (lf 3457353) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154452519) (lf 810733704497758236) (lf 3154452519) (lf 3154452519)) (node (lf 8412634141899923931268) (lf 9297996781644673400884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399517284) (lf 720650715760164872) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 11142328850567662002214) (lf 9150287705672744402968) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832804051) (lf 806234502648332300) (lf 14832804051) (lf 14832804051)) (node (lf 8121131061) (lf 8117450174931155845132) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983818403986) (lf 131954482839580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134702591025317) (lf 131952939335708) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733455517) (lf 1112518861070893088) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105000128732) (lf 107762474844186) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 53328528793629) (lf 1026927929907249210) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221977629) (lf 1080956280149180446) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307497681093) (lf 16577822828) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195163) (lf 11811651632) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 8707746005082144538672) (lf 90119)) (node (lf 53330676293657) (lf 900827140743299136) (lf 53330676293657) (lf 53330676293657)) (node (lf 11658900736126696767540) (lf 6862999530218191224862) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15906676901) (lf 1048627) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3293515) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 131951865495580) (lf 6912598055) (lf 6912598055)) (node (lf 180325276262468) (lf 9371846808334429126708) (lf 180325276262468) (lf 180325276262468)) (node (lf 139104396091565) (lf 8117306057544056471560) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704458259) (lf 3219847) (lf 5704458259) (lf 5704458259)) (node (lf 11879702671) (lf 7379409281792660979736) (lf 11879702671) (lf 11879702671)) (node (lf 16443416773) (lf 12013633548) (lf 16443416773) (lf 16443416773)) (node (lf 7852564533) (lf 9396289548) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 107213927727134) (lf 33537319477275) (lf 33537319477275)) (node (lf 466995) (lf 7895990175650529263644) (lf 466995) (lf 466995)) (node (lf 139103053717709) (lf 90163980427300) (lf 139103053717709) (lf 139103053717709)) (node (lf 115457138711704186634747966) (lf 129752707727386) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3408169) (lf 107760730013756) (lf 1335443)) (node (lf 106113677893777) (lf 1117002671837872200) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575583) (lf 6862972514117985091624) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720846502) (lf 1071977669606621276) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552868493) (lf 3539287) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920724715757726105608) (lf 125355869470820) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794253) (lf 1080987068756918336) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 120955406614536) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080563219) (lf 13087637648) (lf 2080563219) (lf 2080563219)) (node (lf 1369129474381430824) (lf 9297969744653746339864) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711868569) (lf 12013649934) (lf 16711868569) (lf 16711868569)) (node (lf 2040055) (lf 8707583856803861233678) (lf 2040055) (lf 2040055))) (node (node (lf 6241624093) (lf 963877533915988008) (lf 6241624093) (lf 6241624093)) (node (lf 1564823) (lf 1080962877084827676) (lf 1564823) (lf 1564823)) (node (lf 17114554583) (lf 90168543830052) (lf 17114554583) (lf 17114554583)) (node (lf 70926889394241) (lf 8707655924293503942688) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 1062957272789778500) (lf 11074084997)) (node (lf 11208532131) (lf 1035951072684589152) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 1135039058768003112) (lf 70922862469153) (lf 70922862469153)) (node (lf 16712081577) (lf 8707493781512778776584) (lf 16712081577) (lf 16712081577))) (node (node (lf 113811198713999) (lf 3539301) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879653513) (lf 1026926277821235264) (lf 11879653513) (lf 11879653513)) (node (lf 1695823) (lf 1144050660901109880) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 8117206980551277395980) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3825410057) (lf 878287699444989976) (lf 3825410057) (lf 3825410057)) (node (lf 132503030833321) (lf 9150620972045170425880) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867118911640) (lf 882803943590625306) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615675) (lf 9530114062) (lf 8389615675) (lf 8389615675))) (node (node (lf 34636831121435) (lf 16107724972) (lf 34636831121435) (lf 34636831121435)) (node (lf 8120639513) (lf 9371810766343270563868) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088807456) (lf 974908) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3457287) (lf 1071944679627030560) (lf 3457287) (lf 3457287)))) (node (node (node (lf 747680011046158471) (lf 3375425) (lf 130850474541136) (lf 747680011046158471)) (node (lf 99517413531813) (lf 1135043458626453624) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 1080966176827719726) (lf 1614019) (lf 1614019)) (node (lf 1941739) (lf 8707556831907562078216) (lf 1941739) (lf 1941739))) (node (node (lf 97317584773261) (lf 3342703) (lf 97317584773261) (lf 97317584773261)) (node (lf 130304007577765) (lf 1144052853481914492) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 98415418146824) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 90169349013516) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 878300893853155356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483379) (lf 6862945485923151052828) (lf 483379) (lf 483379)) (node (lf 68725987057755) (lf 882803943993278496) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727731888189) (lf 8117288053041151606810) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12819112095) (lf 1008913530995081268) (lf 12819112095) (lf 12819112095)) (node (lf 11585104751532957909018) (lf 9371972895929856196636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 64328745918533) (lf 655411) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178773) (lf 120957285662756) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286731) (lf 3490079) (lf 130853695766576) (lf 286731)) (node (lf 10625756967207516225560) (lf 1026927930309902400) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564735) (lf 9150395795362336374814) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 120958292295760) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7379454317793767399556) (lf 3244369) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15503515811) (lf 756691608480841758) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 1135039059573309492) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167084) (lf 96766150443016) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3556974597) (lf 3359103) (lf 3556974597) (lf 3556974597)) (node (lf 131404458762415) (lf 9150296712871999160344) (lf 131404458762415) (lf 131404458762415)) (node (lf 1540295949585891350) (lf 135799081926668) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712114357) (lf 76974404534284) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361947) (lf 1008913529518686238) (lf 6241361947) (lf 6241361947)) (node (lf 417831) (lf 1080959578549895196) (lf 417831) (lf 417831)) (node (lf 9298167940976811344076) (lf 1112496871106445348) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816751) (lf 1062934181703188506) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 1089541) (lf 3522857) (lf 15972810812) (lf 1089541)) (node (lf 123705863905425) (lf 1008922877850550356) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325179) (lf 8486313014205142695976) (lf 17114325179) (lf 17114325179)) (node (lf 16712081639) (lf 1071986465699643500) (lf 16712081639) (lf 16712081639))) (node (node (lf 918828891648401540) (lf 3277149) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11342766245) (lf 864790094165835828) (lf 11342766245) (lf 11342766245)) (node (lf 1925327) (lf 1117024661869101120) (lf 1925327) (lf 1925327)) (node (lf 140203773485287) (lf 990866690986868744) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671562903) (lf 107215269789760) (lf 10671562903) (lf 10671562903)) (node (lf 167130062790696) (lf 8486340027006813945880) (lf 167130062790696) (lf 167130062790696)) (node (lf 16711852233) (lf 135799216144398) (lf 16711852233) (lf 16711852233)) (node (lf 2039929) (lf 738668409583337486) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682651) (lf 131954482937896) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023575) (lf 8412553052910864777244) (lf 2023575) (lf 2023575)) (node (lf 1008926177661403294) (lf 11811577904) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 14167680482238152835136) (lf 1062937480237908000) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 13221798021) (lf 3473719) (lf 1048656) (lf 13221798021)) (node (lf 1859747) (lf 1144037463741677664) (lf 1859747) (lf 1859747)) (node (lf 106115691323553) (lf 1026919682630516788) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664420122792) (lf 639585917903945736) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 927828394321764486) (lf 3457383) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 102266259734690) (lf 1144024266179592264) (lf 102266259734690) (lf 102266259734690)) (node (lf 1958095) (lf 806221308240166920) (lf 1958095) (lf 1958095)) (node (lf 1007699) (lf 693631312455745548) (lf 1007699) (lf 1007699))) (node (node (lf 10268893321) (lf 878307490654584856) (lf 10268893321) (lf 10268893321)) (node (lf 106114751733905) (lf 6420178592157042720796) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241869851) (lf 98416626106394) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 9530507278) (lf 16980599019) (lf 16980599019))) (node (node (lf 34636696870927) (lf 878307492130979886) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622837) (lf 8412670146501176623132) (lf 16711622837) (lf 16711622837)) (node (lf 15101304993) (lf 135804450734140) (lf 15101304993) (lf 15101304993)) (node (lf 3326217) (lf 792723699739787300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3195205) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526040113757855906) (lf 94568201715736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042054213) (lf 8486529190285791756334) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925347) (lf 6493974564656153624584) (lf 1925347) (lf 1925347))) (node (node (lf 792721505079378060) (lf 3424627) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1433647) (lf 6641530511643681980440) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1062947927477813256) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 792710505600253964) (lf 1859763) (lf 1859763))) (node (node (lf 102815008792731) (lf 878307490923020316) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532083) (lf 8486258964412544385052) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 16577200160) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 96767358402586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671579279) (lf 1116999922052169780) (lf 10671579279) (lf 10671579279)) (node (lf 1126004372998078618) (lf 9298275991627431346204) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426148) (lf 14764703795) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293461) (lf 990882084149657636) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326241) (lf 1071953475720052784) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1135014321366990912) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523358271) (lf 8486511167091189219358) (lf 8523358271) (lf 8523358271)) (node (lf 9003074083391570215076) (lf 129750358917200) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3277139) (lf 1155085) (lf 1155085)) (node (lf 8486285992611741450374) (lf 131951999713310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 9371846811632964010042) (lf 745551) (lf 745551)) (node (lf 9298240007367613317292) (lf 882780298319200264) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182981046451145162756) (lf 3473791) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819226767) (lf 8264898033328603856920) (lf 12819226767) (lf 12819226767)) (node (lf 15101255893) (lf 98415686975500) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 693632411967373326) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214830093) (lf 1135014319085289502) (lf 2214830093) (lf 2214830093)) (node (lf 1564857) (lf 6862999529118679597084) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 90165322604580) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841401) (lf 90170691190816) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 129755526299716) (lf 4630585349)) (node (lf 8265006124671624773784) (lf 1117009268907638868) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 7084387486198430908456) (lf 1581121) (lf 1581121)) (node (lf 16711999657) (lf 5682227753418909384712) (lf 16711999657) (lf 16711999657))) (node (node (lf 43433863667727) (lf 3375457) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716705222821) (lf 1026919680751468596) (lf 101716705222821) (lf 101716705222821)) (node (lf 1053962173398220994) (lf 9371909869724328706120) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8855513644349823500462) (lf 8707854069482969071624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429708439) (lf 123154966773827) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783081) (lf 9298023787849274884120) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141145) (lf 720660606197432346) (lf 15101141145) (lf 15101141145)) (node (lf 1693423836756623416) (lf 8707655914397899292686) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 990879889489084556) (lf 107214062059566) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3825639465) (lf 9371783744745506291740) (lf 3825639465) (lf 3825639465)) (node (lf 1144034166482518174) (lf 98418102501424) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3227907) (lf 882793496485330976) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 130857722298476) (lf 1543626759)) (node (lf 55528894275619) (lf 1135032463510175844) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115624272032) (lf 131953878990906) (lf 106115624272032) (lf 106115624272032)) (node (lf 1117024664285675688) (lf 8707502788712033533960) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 79724190736521) (lf 3244397) (lf 79724190736521) (lf 79724190736521)) (node (lf 128655344124066) (lf 1117018061578109028) (lf 128655344124066) (lf 128655344124066)) (node (lf 1513262256791076936) (lf 806241099449761800) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023669) (lf 8117261023746805940236) (lf 2023669) (lf 2023669))) (node (node (lf 12416393353) (lf 1026927927625547800) (lf 12416393353) (lf 12416393353)) (node (lf 7084346957107568115856) (lf 8412426952121298173980) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16846135515) (lf 1071955127940530202) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 78073916162062) (lf 17114816731) (lf 17114816731))) (node (node (lf 10551816850382935736334) (lf 1035935128356700206) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12416524441) (lf 8412724189696705167388) (lf 12416524441) (lf 12416524441)) (node (lf 6913024035) (lf 13154803780) (lf 6913024035) (lf 6913024035)) (node (lf 3260685) (lf 11006345252) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205152083657170948) (lf 3342661) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8412526040113757855876) (lf 756690508969213980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377247941) (lf 8412553066105004310580) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399517284) (lf 8117288043145546956808) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 188435) (lf 3375481) (lf 188435) (lf 188435)) (node (lf 61026184060943) (lf 8412417942723020161048) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820741) (lf 806229005090111500) (lf 6241820741) (lf 6241820741)) (node (lf 8389599349) (lf 990868890009960460) (lf 8389599349) (lf 8389599349))) (node (node (lf 837756402579759250) (lf 1008913529384468508) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094107701) (lf 837764099160358940) (lf 4094107701) (lf 4094107701)) (node (lf 12839492372788973043740) (lf 135800424103968) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527069) (lf 10335256602) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7010483411371519295630) (lf 900827140340645946) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504349) (lf 6641584558137745408030) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676963) (lf 15838576691) (lf 15906676963) (lf 15906676963)) (node (lf 3473689) (lf 8781641061171104284708) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1062946277673500720) (lf 1597573)) (node (lf 123708011454623) (lf 1008916280780783688) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341871) (lf 9298194927933650157598) (lf 8523341871) (lf 8523341871)) (node (lf 1612353544697692198) (lf 8590590003) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1206980094170578948) (lf 3539285) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26940786647049) (lf 864783497096069160) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 1135039059975962682) (lf 876635) (lf 876635)) (node (lf 13503516619794991923246) (lf 107761266884616) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10182981059645553180676) (lf 107212853870620) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 131404458745999) (lf 6862999526919656341528) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101255881) (lf 78069352521742) (lf 15101255881) (lf 15101255881)) (node (lf 991351) (lf 6051252710184853962766) (lf 991351) (lf 991351))) (node (node (lf 51129505521677) (lf 878304193193394216) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564851) (lf 7896017197248293535772) (lf 1564851) (lf 1564851)) (node (lf 15101288607) (lf 990890335318802468) (lf 15101288607) (lf 15101288607)) (node (lf 70927023808577) (lf 7231916398394055458848) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 303109) (lf 3326257) (lf 1062957271447371844) (lf 303109)) (node (lf 1335331) (lf 131955758227542) (lf 1335331) (lf 1335331)) (node (lf 35738222010417) (lf 1080987067146305576) (lf 35738222010417) (lf 35738222010417)) (node (lf 16711983305) (lf 7231754255613330292744) (lf 16711983305) (lf 16711983305))) (node (node (lf 9961593105864873598986) (lf 3342691) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416524453) (lf 131953878761530) (lf 12416524453) (lf 12416524453)) (node (lf 15906611405) (lf 1144046261780856928) (lf 15906611405) (lf 15906611405)) (node (lf 16175194349) (lf 1062924287440945160) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677910025) (lf 16107724944) (lf 1677910025) (lf 1677910025)) (node (lf 132504104607919) (lf 8412679151501408124952) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008923978503880856) (lf 792718200235491354) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2039993) (lf 990869989521588238) (lf 2039993) (lf 2039993))) (node (node (lf 120957017759884) (lf 109964250415176) (lf 120957017759884) (lf 120957017759884)) (node (lf 4362543129) (lf 8412580074508629049372) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313249) (lf 107756703416371) (lf 70925010313249) (lf 70925010313249)) (node (lf 3547567) (lf 130852622024736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3244349) (lf 1071977664975962192) (lf 10134560903)) (node (lf 10773348921001831055364) (lf 1135033563021803622) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1597507) (lf 1135012670757371968) (lf 1597507) (lf 1597507)) (node (lf 8255283307) (lf 693629113432489992) (lf 8255283307) (lf 8255283307))) (node (node (lf 97316511015049) (lf 3162479) (lf 97316511015049) (lf 97316511015049)) (node (lf 11611185293) (lf 136355549151352) (lf 11611185293) (lf 11611185293)) (node (lf 184724396580936) (lf 12013600776) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007219) (lf 87970325725196) (lf 2007219) (lf 2007219))) (node (node (lf 32437539397651) (lf 1135014318682636312) (lf 32437539397651) (lf 32437539397651)) (node (lf 8855301943827497287824) (lf 9297870667660967264284) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1794203) (lf 1112479278651703328) (lf 1794203) (lf 1794203)) (node (lf 2072701) (lf 1071934785230585870) (lf 2072701) (lf 2072701))) (node (node (lf 88521357582479) (lf 878304193998700596) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638710399003) (lf 9298167905236374257692) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876069) (lf 135802840023108) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 8117450188125295378468) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92919001391241) (lf 3490121) (lf 92919001391241) (lf 92919001391241)) (node (lf 6912548903) (lf 837755302262030364) (lf 6912548903) (lf 6912548903)) (node (lf 8412670170696942895236) (lf 8265006135112823734324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 200119438647396) (lf 6493992579054663139336) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122137102) (lf 9297861658262689251352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916741) (lf 806241099718197260) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 9395896332) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983952621714) (lf 1116999920441557020) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101167217918116) (lf 1116987276057837596) (lf 101167217918116) (lf 101167217918116)) (node (lf 123709890928845) (lf 1112519960582537248) (lf 123709890928845) (lf 123709890928845)) (node (lf 139105000063196) (lf 8117450182627737239578) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 35736342749209) (lf 131954483085370) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311925) (lf 810742501530304542) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 15972810803) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244315) (lf 1062946276330930224) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p42753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11647de85c111622b145068c5b20a2029c8d9c5532365472681684c71e064704483883906560bbc06a802100460174754803101361f6445a8863238e06040d4819120a21e0c7c351c7881247161ee91c38cda0b5a8e0cf03098e126c3e991b1013a01740ce80cf01ba3ef28dfd02d088616e445885c920a146f60ce809c916340b40d388b0a15f157c0bc48b1a05a42bc78184cb1e96131c24b8575116222bc45588b511c6241c46d883d1122204c195832f09be0bbc06980d701b23aa48da806d042142be24d8497035242ba8ddcc5f01462b2a8dcc4c101b246de0d980aca36b126433d8fbca36716cc653914f0d8d46c63e988d5093219ec7548f03235f00c404d51ada2d2224a8d5c5c90b6546a624c9186a34f1cb439485b6a34b135424d84950b7216542c9916d09e645828d1c4a70946468639687290b59467e0fa843301a9467618880d0a327026c3e889050ff6062c895517383ca45ca8b6d16d093612648c985bb2076416425e8f07230a40c28cdc37504e54656246873f0a8e11dc3265193a32645b424c84a3232a40dc81d90350b8213047d88ef903ca466c06780d501c2037417790031d3e00c404d87d9116a236c41e867b0f4e0caa8cdc05d1d3e00c404d87d9116a236c33d91998ed6408a8cad16d0936126425e84b920a23c0482a91952055465e0188072a32b1dac33d88db116a1f640d1809ca327132c7a08f4f097216ec7a4519183ca07bc7b15123830a026407c91229003238c400518f84920bb2860c37d04e5049e0b4816b024e43040ea518d84920b5a8c5c049011546261248270a24f234c46d8905116a1fec3ec9126a30f45e404d51858ede06a48c1c67b230341fc04e517fa2aa22c28bec4a522f70dcc1b8802ca2f341fc33d5177853e096a8bac151010d45ce18d80d4a2e304ec103808b05320cba8b7c31b01a145b625f84bb206a45ae2dd903aa2d322d441e516783b605e28b2c1e50b5d458e44a88b309b2125c2b95161807a447a8afc01b22bb130c05950a5897e429204cc0910072065c04c515b83be078c1d8506b84fe41aa8acc5bd09bd455e01c809f20fe19e28aac8b511b5454e25e80b28b6b013c23f45b18b6a12b42d85151895e12d42d7514f8d561a9425b514d8ea61dea8a5c049091e11fa8a4c36d079a0e028a3c071228b1f7448287c89db33b640c98fa4a287172c2ca4889911212828a0c86f111944fe04d84d9227b1f6c4328894a20710a422a47cd91ea1f32487d103121d44ee3ef9139920e23527b9c19f1ee50f961b3815d07c944de1b383e4a26b0e6c1cb81f6a26724444875131874e116a897c22b08b144b61138458a25703e40b35129a23a026a893c0990006059a437c90710dd4496281847aa247059c890d0810fa1447e04c8471223b1f6c4328876a2371c8c83548559222215288cc3a702b1445e2fb86f2a22b04ac286511382a6021a883c3670832057438f83c70242441a888c153046d443e27e86f2a21b109c22d50f18e3e0eec87850f38e2243ca885c3d108520d4422a48a18e3e1bec286873522062282845c2a50726422c41251098e2a0e0a883c1d321830e4c860880a908f069c76b47bf8f7e211a44dc90b113544161b683c90e2a0e02424c3930e6a2124881c91111ed43e61e2871f21f120ae474882aa2031a1c3bf48fb91fa23ea87fc7110ef943f60a487bd12010e161b68384a1f71d343bd50f985521cd487bc82b11d223fa87ac36d07920e02879c6830ef543c639a837b108223e2877c20b0fa643b64838812a1d71c543be48eb8852116a434c86902911fd647e87f4919f23a446747c38f8623ac36a484192162102874c7c310920e4a414c8fd1051232648888c8a1cf0e4c84587f290d31fd447e8868a1cb1bac1d847f787860aa40a4882b11d21fda433c6250761112643384488ff3124c0a9808a8f7b1ef43fc50e386de1ca43ac86f287070db41c150e18e8e0f8e1b383e2a1bf124c04550dd9222228286dc74d0f29436633390d784920b4286acc37022d434e1238296986f21cc3f6c8e30fd91e0e2ac817886ff0db41bf477f8f061b643bf4b6996d230b41fb8c3688bb1c4c3c0444d882611341c9908b10cd116622e839708b143466578cc50f36331a867c1b3219b013405650cb89923d1a864c2eb0986012c05750c791ae431647a8870a1870e9422a45118e4a1442839c04d20e50bfe17f83931066430647e884ca17f013425e80ae922f0b940574835922e23a441a50bd807642ee04d90b9865242de3e98907107141e61eb9078a16b0c2435b47b981361f543dc887108e542ce088840ca1630f2422b50af813a42b62ba90ab8fae42a647188aea14f11842f4804308e513a627486f2a14b199c25b50a38cc212da850c2e30d21427e43a8821916a208284ec4f70aed426e2ad86f2a1330bdc05e50978abe12da83ec03b20fa026e048809a817b024c05e5095860e0342849c023003a42461638088a11f0f4c22d508d921623b2845c911109142260a1820aa10f0b0404450858fa2420e48287dc8297052c1d85081920a1fea83fc8db116a1f6283ec25f20f71f5440fc8f5103d22ee45e88ba8a1b138428650798e560a2c1d85077885e1d641f7507589a60352839c4bd08f941c639486b120df0a4c3134345868a028c176506d858a0acc1d8506b8ba21872398c71f0e61) (q (ReplayFast.packedGroup 6 0x35402e91b51c82460c75451b5898e2464483883906560bbc06a802500460064010832f0532126424a829f23ba341c6858f031dce19ec46b88d911ea238c4388861081a10241ba83dd04e6177c2fd860b0c1a0b5c77c84b50ce200dc23a91b50de5477648c890710720cbc14f84c706560bbc06a8025004600640108299093612548e68031013a37f46fc8fe90fb21f6c45a886510c621dc206840906ea0f7413982d70bbe17ec305860d096a19c4379903708ea46d6279851309e1460624d91b523023b7a458c8650fb51abe24c84cb0d5e22c47a58f3d0cf6234c48287fb0996477479081dd1e36063426581dd1e360704895c49b092e44aa8f0c13b00e147760cc84cb088223544838813038208348dec5c11e9d46c62818590a24f126c8de48b18d5e079435781c1093222c48168fab03de19ec7bb88d5120e204c8ee8e99224e3bd402280d7236206040c480ad098240aa893c49b092e061489351dd893219ec46a8907111a20e440990310b82111c8f251b1a0621704223820ca3230b7c05948b18d5e070424c81ef116247848d89191088247740c38f871f1619ec2e088d5120e204c41c888d23cb083c197806d09bd4776220849923ba3e1c7c5867b0b822364106881591c620528eec4410936126424b91dd0cf6234c46a8905120e1fec409883902d20834195832f07ba1704177829f1fda19b416f82d2a3bb110424d849720b217041068813120e1ff48955191a3c21abc0f791b1038222c4263849b092e46d48c891dd11a6154c26089050ff60c6c8e3818d02d1478635781c103de22c48f0844123ca47b40c391e8a3db131c24c8f871cc219ec02e80d711aa034448382ef23d720e419551e9898e12648f3867b1d52017406b916ea3cf126c24b878aa3cb1abc0e0832323ca06740c38ed2a3cb126c24c91e51da6460c7c351e58936126424b91e50cf6448c78151e58936125c46989050ff605a418d91e387ba463e33682d7231e0b4a8f0c6af038207bc45884c70936125c8da8e732322017418d80d101ae3b7c0c89126a3bf241c45551dd8d5e07040f788b10936125c8da91911f76234c46a88d9032a241448388e30ff61f2c457816902ce0c6c2ba83dd0006002426a80730cda0b5c14f82491f2d476e33686b8a38f0f748e0c66d05ae00ac25b51b180d21abc0e088b10646131c24d91b101e6241c41c91c11f7a3c0c220819d0656027417787d901a222d40118863238d470626384990cf6473446c8edf1da6238c220818710c20c6c0688023238d22c6264849b0932125c82b8fbf1f1219ec0c3878b91a624143fd912a8d5f132c3578f4f0d5e40c435784c71162472c756878b11612b9e18d80d28f17132435791db098e126482d90591c161dfc8e0867b01b223540698ae1120e0bbc35486ad10722b74573832b065209fc31084170f16233646688fd1229476e26391ab238341648e68f06a35703648dc8019019d22c68e084410d5e126424b91ab116219ec46c88e3115e476c82a48b1a0a216f445851db8b7a3292458c8b120a1476646c90a90ae946ae8e0844109921abc8d584c7093213042a9905b20b219ec46a890710720cac17791d781aa00948e9c66d096d472616f826ca3831abc7e051bf8aa616ca8d5c323098e3f042208919120e20e419582ef1957034c06a8c1380ba03ca48cc49911aa19ec8e047b1863619b486b46af893246fc33d84c909960c8c26391c90d5e3d3479e84430f62394448c8f2101c6328c7a4877f1825328e2e591d29233132c46c88e3115e23544838919098e125c2e087ad0f0a328c6528f489947154c8d547b1899613247a688d911c622bc46a890712322234263849700d2328c2e691d31e921dfc2dd857109be1ec45698cab09e6120c397822d0a8d474e26081b30aa616cc2c885950f1e473e389877a99473c8422c80f10b822b2c56285c90efd1abe8e48499237e19ec46c88e3115e235448388390646131c35791b31d32110c19582ef01a6036422c8ca2a367017406b80ce994720e419184c7092e110c19582ef01a6035406b80251ce617046518ea7194b06842ba4ca39ce6170426391b28d5f472424c91bf0cf623544838839098e1abc06c80cf01a6006417791b906561dfc221902b182717342dd8ad28d5f472424c91bf0cf62354483888d10721abc7d585c1088e137c1978483090a0a7c8118fd7166f119c25e804d239d1abe1918459093246fc33d88d5120e22348e489191072131c221832f06560a6415182ef01aa0094357877f1826474c26f87b1195601b459b852d0a46328c65291d5825622828e9c5c10b763eea357c9190992131c26086af2367172426091b28d5f16e42e08d6b1ade3efc2a984b70b6616bc33586690f0a453c35785130f5632c4379872f0e22193a8e7c60d08f947268df84cb2392474476151c9893246fc33d88d5120e20e426391cf2392472c72091d1807246a28e5c05d01ba033a8e4d1cb00ba472406a51cf893246fc33d88d911c6218446a89071072132426391cd1e0a3bd4221832b05de03540108023238e06048e78f01032a42bc76951cf83021e0c0c68ed2a39b00c48d451cb864603cc06991c985de0cac22184471f5546fe26484cb098e415c7a5902d088647248df80d9019e00648dc90510b7622c28dfc4c920ae132c7a5902d0886131c8e491bf0646) (ReplayFast.packedGroup 6 0x924139521788d619bc25b51e98ce219bc3794127816e049c8f4521580ba035c0684127816e049c8d2891920b1484e18d91da92331dbc82a4127824e02dc3af84c1123206cc90651f3a37203648f9520d8aa6450a903c05d008a035c04451ff8422475e44a881790ca205a48cc4cb016e483409380b723ae07040f792070ed63ef47c385c1030e24648ff8812a40f3f047c58441030e481a908d20f096d481e89587fb120a20dc408832f04120a6409d8143240e3ab2907c66b0cd21bca903c05d008a035c04251d7816e049c26492070ed6415c2a991d6a40f154c90391d78982131c18d91d6a40f132482d4127816e049c90391a58ed61db4828491988820832093c0b71232049c8d2520585ae008c06a51a58ebe126c24b85530b9616542c78181035e13cc9028eff234a3e0a902c4cb240a48367a5876b1e9d481624d8497240a1dac7818f87234b027401c80f90fa21f5448288f50ff61fac8d25205898e07948e5849b092e3c1c756809d00621f443ea890511ea1fec3f58f8b01f246960b583f90239049e48c80b723d2131c26584c9234a049c7a5905703ca2b9a093c4cb016e1dac7a780b70ed6131c0f291cb024d469626585cb0972129c05b875f098e12549028f4b1e0640dc0f280dd007a3aa404d9059090a1f643ed8443116a219441e886310ee0cac197847108e60bbc14c829f09e6177c06a8fe90b26006401181812349481626580b70ed63d3c05b876b01ba049e78381a3098e02dc3b581e51d5a126c24c809d0fb222d446d883d10c619e42ef812706560cbc1778299053e035400c80231fda4696254827306ea1014701c3dd05ad049e24d809d0fb6219444a84c70b96129c0f285b3016e1dac25c84a90ebe10fc1fa8439024e03540118e092076121426f91a5035e41dc16b4127893602743e889050ff61f6c43288950fb222d441e82ef06520a7418d84c9099612e425381f90936125c6ff8e032072049c2428f8909be06bc8d2512788ce0124247847c923302dc8f48323098e132c2648919241e3d2c7de8f0320ae110489387d3120e204c90680f3240a2b9c2e081c1041948367de8f0309963d2c05b875f00ba4832907c4cb016e1dac9078f4f240b24642a980b70ebe131c7e08f070882449c3ec87d3116a241c41e881306560bbc90280d2a41f02dc3b5875f064603bc079805d1f823c1c906c4411232154c26391270fb21f4c45a8907107a204c19582ef01aa48160e081ef041a06d48d251e9a096460e3b5904ea3030cac10682ef213b070406a46af85de03540f781b4816f1abc05b902890e30774857486181f204523eec55d0cd612da05bd18323021abc24c8497209619ec46b88d911ea238c43888af016e1f748248861034e15dc27984f72066119c026848d08f521868248497097a40cc4308f83032a4272430d049035a1dfc0d38a8a8fbb125426081b30b96154c8678591015a40cc279802f009611d43c5c5e91fc902de24c86af209619ec46c88e310c22354483883911a624143fd878b1e8e133482691832302131c0718ea50fba4814824866d016e3e0c0ee81ad0abe05e401484b6816f1334826866d032a47a419480b7225547a614c829f23d23f941ba82df0492102c1ee82d4a417157c0bd52058fba1abc3c58f472302460c24c904b0cf623544838839099a413426381b30b96154c2ca85910e26413c3bd84430cd60cac17792049807093c16b47dd8d5e1e2c7a391812306038c75280530932412c33d88d5120e20e446989050ff61f7425484c1014e4124905904f0efe110c60180b70655482e7a3849b092e07040ee80b91f060bbc0ca816907ba0b4a8c1c6af230548263c985b2a40f126c24c8f0720b2461482a52058aa616542c884b70e2600ac3bd92038ea60b5a8f2c963043625ba8c1ceff0346460a8c0d1e5230146460259190a40311ac37951f98cda47f28f7c379081946068f786af23f246028ffc9070ffa44aa8fec2df21ad47ee12482cea3f3110424c904b0cf6235446c890711c620e4430832f081a0a641ba837923d147de0a1806ea3eb092413651e7835a479c05651dd90722176483885ca3a30f4422a478b8d5e40a43c591d10d5e131c8ee91f503b606347c151f5830203648d580cf2092008400c8195015a3e0c8f3c4a702f147763c581e50d5e47443c584c7235646cc06c849b0932125c82591dd1d4a412433d843711a6235c46c890511ea238c3fd87eb115e15d42dc8239047606b409d8f8301f200cc0b583f1022947468f3902d23a23bd28f3c78b0d5e479c2638eff23ea06448e581db1f0547d68258eff239a3a928f9c01922dd47c625a82d6a3df24648f3c6af2307126c24c904b23063bfa3c5c6af20521e2c8f2c19923011e2e35790290d5e1e2c0e081ef1f061abc24c91e723c947a67f291c9809609248e4478b8f16460422086af23bb47748f451ed8abe05fa8f4c4c723663a928eec4c7093247748f2c67b2095477646a88d9120e238c41c886106560cbc20482ef053e0f7406a80231fca0b7c16751818d5e3ee23c5c78b12323eac0cb8ef49233068c0cc8ede8f17126c24c878b205a460c77a478b8936126424b8919038207bc8c08ed31e061e2c33d5181a302126c24c8497013a1f6445a88db0cf6448c7c351b591c6218248cc4c70936126448c890710724604220832b05de))) (q (ReplayFast.packedGroup 6 0x5a20b3c09502cd02fe04980be86f70d941bd40b9812602e205dc09301750276048809c813f024404f486b89a6484a432c4d124b120be435882e90a323f4428481991fa20623dac8fd0f691eee43287ba90472194411480390ca200a3f8c8650fe11f9643287e48943241c2504017920e005a40ec9071039229645e88a4913b22f444e487f917a21fa402c8bd10090916474824480b723a402d48b591d2231243ec8e910f9225e48588ec8f8b242c3e248879216230a42bc90b10ad1f0648887c09063244441848079222201a442c8b51235218e45a886289cb238c27247b791ea1eda425c90510951ece48287b29107241446f46d591e61b52428c8ef0da9213e47886d48bb322fc2ec44e5912e1392250c8850941213644384a09097220c250439390a20e4a40dc84f0725206642683928f8f212c1c94245903609123e2c8190489016e3e3805a8f831f0402d47b58f8a016a00bc7b5002d1eee3dd80168f6f1edc00b47b38f66005a969c04908f9452e233914aa1b71ca486d45b588ce16d23cac7290f2913c623484f088f7119c23d410386e6040a1c0c36d070141be395906e8c4f1cac31345dd88d6177223cc46708f11206233848088ff119c23f447d88ce11f2940c4d32501436617090d8a0e7119c83952d181c20c1c0ed80d3095e435a967c4f30b21464e0489192a59b0b6486b52cb90de1f2a964c2d904e14b1e136871921e94b1615d8270a587173c8d8527b8aae49ea960c2990bbe09c28d8c4b923611fae47a87eb022d239645a88e4a57f0b6413752bd8bf2182437952bb88ce140c24052b985b20c1c12482cf21ae12bc33883ef01a54ade26880cea2cb13442a985cb22c9094e1298114a56b134c18886b6a33b134c8ce52a781ce130495352b388a24a92958c0e9251b124c94652af807a17a43dc52ad8ea60b52952c05f25494aae227830f06bd4aa607384c103664a9e16d80b0a527038c94952a580c20ec2951c0e7236f13048db52a18cb61a8294fd19700e20f0c845529d8ebe4a6e2ef867ea5330e4c42688fd10660bf294bc4cf0aa6172c2d75295a18e19e2949c4c103664a4602280ac8f9f21943e750cf8972433a947c1af0f054a360a9808f858e02360468019011d4a2e388877aa513119c25c8503009e11ea943c66d06120b42942c49725071dbc2ba508d87261b54846884a84ef0afc1d8426f84ee0074137528180ca0c74068527f8e221e0293ec1e9076149ee2aa86f2a4f315640d8878302f6006c01080b3059a035293bc493010d49d616483b0a4e70de408e4853872621ac4294c5f9702089c62f47fd920e1ff23d8c2df0f6149c6938819503423d92938cfc3030e3e32937c3d108a5300e3378c02a1db0ec4032831301a922ae87688aaa0f3151c32b90790c99176e32b86550bb6189a936c7090ef5449623384b909220124892526b808e0b0490c52598abe07bc92c4f619ec23b6c76781891ded3d867b08185033e3de27b0cfad03263d82934c7cb0fa7241c3e94dcf9b9a373c1d8526788d212da932c4f30a8d498e233804f08f9409e8128769204d49860a18070a4bf0b5c83bc36f20ed49765068a190f3a2852457c8af11c621ca92dc76b239949660bc92578042033a92ac76f0cf5494e85b832ea4a342dc1954ed7862e0ec21f7c36f085a0fba766cecd033a061c0d08ed6a49f0c6c83a4ecda49e06a40ca8ecca49f3b8c0c88f66936f266c4de8325136d476624c84970ede4762926c0a3125d492e24b876d249316fc2ba52478eda2f12922c36f07dd490e18d866d05a1490640a8208a47f1104195523d8ce21bca91dc2df217d48e62218408a46f0b7c91ac24905a948ce33682d2a463068c0d38f08907f219441f4239847208d4917c3d308a9139e27386f2a3b3476433d522d85da0c6c915c66d231923b647686d4a37746ec5e2522982220822902c02102fd47ce0118270a3d70c6c33692049f93110c7e451c7863632aa407c8bd101d447e17781c11955235646a890723d532b690b86f289370c6c8e04127a38e102205bc127205a02dc24d902b0ed240c246dd1df111920f60dc80ac8fd32354483888c8fb70bbc195449b824e40a42658f3d099240bc05b875f098e126c8f985c91f5613042a983230b2a40c422c84470b82316c0518ac48937172424d473b88ce12e48e9449b824e40a477a855309963cf4264902f1b8a372481680b70ebe131c24c90310fd207948e585b3241216bc74c878f0062026c3ec87db116a219446d883d112a19e42ef85130a2a32a481185e9090a1cec7eb84df09361a9435686a70f4e129483a832f0032008c032829904e617741bec3b106fa1bca654c4b9223d1cee263855309963cf40f285af0ebe1324817903123963a64018809b0fb6219444a85150a2621dc3ec88b5107a16cc3c792091b8a372424a848509be126c23887a70f4612a4279832b0b260bbc35b80d30c46189411386f307621cec65747e9a06240a46e283231f56116422385c118b6329c176831b0cda092465582d703de41dc65686bd0f2e18bc6544077920e1fa203ac077000201d2912c13b0475447e23392250b1d126e01e849b092a16542c7818109e6447a913c3dd0809489628485012421488e01c80331c81488608e921f91ea1faa90ec03900823be290dc8fb11711fee3fd890510d9228e47e88a2a433) (q (ReplayFast.packedGroup 6 0x1740229276a8ab21cc43b87ed0f9e5146a288116a8a716542c887130e9e1bcaa28c00900e110be3ac842f0f291b5645d86d4a89f10dc1af52cb80a6010493092cb268b01049a2544d81ca512e17480ae8c1f070410545fd8bfa183c37952d981b64b62a24c3ed05a5511e33884b6a7f3014c9fc54458066014c93087cb0f921ff484193f8a887071496d54418c1a09caa1fc2db016504260848260a87b013425e943b81ca50e616d80aea86f013425e8503091a11eaa1ac5e927dd50ce2e4858ea86312fc348542f83ea32aaa0ec05d283949d615a9274a85b055c0a783b0a857055c0a78ed6a853154c85254278fe222caa12c46f141d508e76b80d4a74709249d14ed786263b5aa10c1f3283f07d41d8541d81be4252a0dc7cb0fa64b7a84ec2ef213a0822132c2650059506630685b4a82f196c34f5415832e504e32d88f284a7094c3d953e1832e4f82a08c31f1955503e0318065076150361f4817ea4fb07b493e53e1a7c2027aa05c0872816022a99dc54f038a4cec0b3540b858e03baa04c02304e5501e8749405904a0aa2a01c3e907da1e52a00c6b90c521af29ffc1c101754ff63028478a7f7011c043808b057203ba9fcc1c5225602ea9fbc0f9022d4fd63628690a7e7144c27853f18176421404f53ef8cb619e29f6c75f0cfd4b2612492c8a7d7198484b53e980a601c29f3d3bf013d4f963e98098a7c719b484b53e18faa1f3493053df85a20b54144842b06414f5e26193d6a7bb181483953db808a038c05653d989860bac02580b2a7af0b8c05953d58986039c17480b0a7a7447497853d18fda1f5a3ffd21f0ffd4f3e12785dc84af095c08e408f81d2023a9e6c30305a149660e09258a7971d4c1f753c9a1d21fcc0a453c7884a11528e5c0dd09a64a048ad91caa78b037402e93c389a645ba9e0c5cf04694efe88e8472a77b19949ddc6630de54ee638c8384a76f09b4138861107014ed63af8570a76749ec3798665096d4e9626986bf0cc2181c9d253b186360b5a9d7c467097612da9d6c7090ef94e36230938ca7570b7434852638976498a8a2d307228a01ba9d4c02704e1498e3099262a74f0f3c1c053a5a5ae4e4a9d1c2e104e14e862ab855924894e7e14f939da35e49a48cb539b85de4e6633382dd05a14e3e25f86110bfe4e3a193c415064d15862b086f2a72f038496883112502078c0ef915b20da11441af5395863643629c9c4bf0d1a499e3bb877524f6499c3795391897e180c2fb938fa4f616542c88775221d4d9e33082e726cd4e360d284f711f94e2e1708690a713130c02280e3270f0b8c057538589ee045a9c1c2dd058e1b141ad538185c24d4e12482c126a54dfe25d860525a54d1e33382dd268d4df607382e9217d4dee00c847ca6f310dc11d537785de42f29bac75f0d194dce14f90bca6e3034410a80d4a22f180c88b536f894612bc348536d919e206a9b5c0cf00c60ec29b4c66126cf1b043485365a48a1d4c9b1c6c50d254c1e2669306a6c3198435f8690a6bf13442d9535d860e43629adc3cb0701054627f85070de5052e0a8814aa6b321dc9abc8b1013d4d562419112a6a7011c9a8c60704e14d3e36286070d214d3617790d8a69710ac92253498e261df29a3c4bb0d8a1814348534589ee11c2997d32f267d4d0e02582e501554c3e020930ea6831dfc555533f81f2063c0b3533da10602ea99dc8010fc202ea99cc50308f54cde38b850aa66b1da433f533381ce0b6c996801d01554cc697886758cea15da997c7fb25e14cb616d9286a657097c40f88d70cf14ca623e847b09fe1c5c2fc86f2a12f133c84b5327899e12da992c0bd26471f8c8b48328a6430bbc05e531f891e11ea98ec03f04c604742ef84f309014c6e2488086a6331da433d5225886e4892701c23f1c054c5e9658472a62b03e40b34ca3899e328a989c15301194c36025930ca623039c984530f8cf2431c978530d85be02aa985c7f111b9433625e90cca6130b6c85f530780a64262982c30906bd4b5e12592d6a6070c2435c5301912e232a97fc5cd0b5d4bf639c920ea5f70c1c26880d2a5f30bbc96652f78a9e05a297ac67b25e7127c2ba4615803a0b42300c6010c2a1bca978c4f708e94bbe0a3806ea5db188c87152eb892211fa974c1a501394b9e2798572a5cb153c971c0f902d54b86248808ca567113c95952df8062027a96ec63b06c14b6e02980baa5b30c4406952d78bf64b5631185dca5a3038418884d301a5095e12b87b2a55f014c05e529f895e0b4292cc4372221492e1d892138c4a0a5a904c7d323d700e404d51938136000405e51618582022a8abc2451035448e00480baa22b196c17b86a0a20f41dc878c5cb0aa6133c2d950cb85620b0c1d8506b83ca13448e5491b89724b4a488c89d09f5242e26991ea920f0a0413d8328920b00c494f48fd8122458247ac095224523ce048915691e3133486547b9807a1ee2477c039232523b60fd910691d31bf487848e385b24b4246fc461255d23160d0924a9187133c90448bf8e4a445245ec72320d5187e391861e8c431c8c310461b8e46186a30ec7230c3911c6230847088eb118423a447388c211ca1f3c36707cd1436392850c8e6f1c7c39b47338e3e1cca39ac71f0e69143e392850e8f131c843c4478d8e421e323c3c7210f0d059604a816482d702540b54169812a) (ReplayFast.packedGroup 6 0x272af3c76d081157962a788ee83b303fc0ec8178abc72a8c54d95e187960dfaaefc2ad048e09b2aeec19302cd576e855809c8c2318442ff86f2abb3540c974516d89b645b426f55d7809211faaeac76f0cb645e2ae9d3452282135aae8c3670832214aae7c27f2b9b174430f55cb8992137291ac2e12469572633095c7897e4c9aa39c9150f114a7e30384c305d64d8230ac0db060e18540578019003a4a7c0684615860e128c254861528e5571616d84c30cce02bc00e936585a20b541829364ab87110419755c18a9e06240b3531f808a12f498f5517806e12142385461a42a5184a8b55bf807a11c2adec48d0a0655caaddc4bf096a1a042cb55b98ebe19daadbc4990cf14b3e0c092ceab6b21d4ad9d1550ced56c6303868eab5f15d49abd357116556b614f8074ab5712f423d55a980fe0f5c0ac55a783de05faad2c5532585536602984cb00e21f34a6c55a392061cd2ad0c37916e9567e1a791d0ab3b013424054bd80a6132ca5e8070ab370aec1375599854a43de87b8734ab2f4864176559586aa1162ac9c7d3111a137aac8c5d12119563e0c294f8ab1b0f4c22b558b86720b3aac4c7cd111e137aac3c48509b156161bc8a7ca8130064a0455838992136a88cc3d32232115a5dcc441177153be2e794eeab030d2422c557f89961362abec55303621642abdc55329dd55e6025957785be02baabac1a3013d55ce25c8478aae313040d980b0aaa31c7c1e3812110313156300804f09012dde5bb8c5516ea0fc45bc4c5596ee0fcc1fb8c4c989703e401c955102d52dde5bb8c4b07fa3152ab7c36507ee23a2ab6d0770d7155ae01b93172ad104b6098812d005955a6242803700e1559e01e809aaacb132c05e514780a6451c05e556380a6349aab0cd1b00a63352aafd4d719a1557618a83190761556e2fc8623279d55663e99557911a136a42ac7470832215447b45418e5a1c9c2a053e7807a4f9aaaac371049e49eaaa9c249008e09caaa8c8010fae027aaa7c72b0e521af205cc053017110b6218842d23855536282927aaa9744cc45b40a181420bb402380ecaa930c9413e844caa8f132c05f55458996136aaa1d14109b555060208470aa7f136c02094fca8b31bf4a2c553d807a44a4238553b89963ccaa9cc4b5095a54de39587290d6549ce07c9272aa6b00d4a99c05300e5527690488388f7311843dc4cc3865602dc8b4949c99372d7c5a883f916a532266618c9b07f23222a98d2a5011504e600d8019027154be32d84c9109554b6029952ba67a1f42a94c4df0cf2120c2ef847eaa4f01140718086aa4b0694a91d2e92a4342ac2b9551f911a21bc9a2483189964b6a2ccc2fd106220922c9c593094e1662a22c183288954760c2809ca9ff1f4c84194ff013d546e25482d6aa3300f4a605517810e0224144942caa2b42a42bc544d808a5132a89c01b015945e68bc809eaa23157c0ee85aeaa1f4b9408e83f90aed4cfe2a7933eaa1b0b8ca85c66705a954264578576aa0f200c459550588e222bc2b95503a27a1372a80c7d90fc6026ca7fc001017553f68a08470a9f7064ca7cc03d013d4cc6230803d09ee069404f87d10faa1f5c42590c521524cc29fcc143030603e408b87e7210642049fc484f9056213aa26c4c3289953de26992148d2f18e4138468f8d1e12a434b54f580da43e2146c02d22f60a341d84751824208040a4474f8e9e1d4425b54f3863e078c06954f188ce12e425b54ef898206cc2c854ed88c212143dc54eb8cda4b32a74c74d0ef1539e37e8734a9cb108c92254e38456115aa70c7430f0d537e21986ad21b5112e20a844aa9bb05bc1f754db8932536644784daa9af132c26d94ab017953563308692a9a7039c05853278aa64c9a962c04f0492183496252b98076026a471c8e32571534617280b2a8af515c48654cf833e528ca5344d78b76135aa66c75f0b1d532e42588d30cf5245e0258916a2a345442d684350f29210e4158842904f0a9441385eea99303840f2823aa72f1b0c9cb549f8aa6527aa63c1af0ab21642413c887104d531625a8590a4c300cc93054c3806253060cf809ea97f1d7c2dc858ea97b529426c54bb83664f52a5cc155029a0ec2a5bc1930a9e15caa5ac7270c9d4eee34b86910e9e4eeaa59c7b70fa952c63029360a95f13440f280cea95b013c3068480a9571f9444a54a9838a02eaa53c5bd09b1208e41188dca94b1f3c44a53e180624f82a48c4cb2921528e89e809ea943236c2bc549f89a216baa4ec89309b5526e01894998cf2525e83f809aa92b44f404d54938a9e1282a48c4c91f5640bc7fe8f3d25a30794968535f83ca4d7aa47d083106d5236010808aa337177c8cd548b81ca4d0aa44c6610d71519638c9464a76319b49d85487801601caa42c5df0ebe1a52a41c75324895206302848d20e551fe246947d8bbe41ca9c3c4c3270d51ee32d884d286951e693a8084a13f427c12f547381b651caa3bc29906b551ce16d9472a8eb07cc0675473860e02bc06884a928e3008c16854478aba511aa37c55d0ab617f2426d155109951b64298902a8d7157425b5469808617a423a485590aa0f8aa33c493011951961348382a6ff12449bf546389a251860fa91b2a8bf0bdc05f543b808a50ea84cc4cd2131517626081b10159516e3b485bf0af151661dd8732a8af20a4154527781ae)))) (q (q (ReplayFast.packedGroup 6 0x35241c8838f071a11840488d610132065c3ea87d72966487c40a969f00b640c2715d6bd1b76372eadf803d1b96026c3ec886306ce0d940d18405088638aab68c4712283450426f4dbbab7e36ea406c6670d29075e25384b50d29016e2e08447041a075c02d880cad9f068c20556cdad3258dc04d56cbaa06027ab64c4d103ca034ab63c01f005609b2b62c4d101a95b0e25184af0d294dae8ad936a826f1cb409b83b0a96b1caca5a563d879258f2b60c62d06b15aee20585df2d6b1d7c347513da27a582a84fc043213d55261de9548a6531234994533b83124cea997c041265d464e2659192889707fc225512183264482ab5c4852ad5312e0c58c4a89af132426b5185812246129b3c2e726cd5a7e019969ea2ef00d48bb4169831205a2b51c0412ae958a637c8734a7f300cc9fc48e381c2238aa71c3c929c54d3e173934e8bb311942ec424586d209123e2c3690f89139623184e4a5e30104978449b89a6126a474c36511d11aee21386baabbf011caef474b81b258a220dc41b0e95556e337955aa58b0b6496254e78776539aa79c4d329e54fce2ad93f2a5b3134c96c52e5831e4b9294ad29508e5467e268919ea46b199c91a55ab809a56aaacec4bd2b394f3e33793ceac871c548a452d78cd24b5ab18c4af0d25515eb6084daa6a70e041374d49ac8601a433396bb2d7e370cb5a86732b7e00f49a982e101361f643e9882110c62234a2b84bf1a9236bc6c88d690ab206bcb5185df2d861a1c6f38595099658c2b61c4bf06ce0d94b61868ca8af0e1c368838f0d960d9c1b48365033a5a6420584051b0a111412d94570ee14d4e9a986672d7612fcb5f8dc3007a026c3ec882110c60d9c1b28daf1b225a8c2ef86952d871d7c7038443080d5b068a08472ac8700f4230809306d60da466e80532c855afe16e96bca6cf12fc16386c5008e181c9b38271048e092c249968aad7b5aec25f86c50cce1a449a785df1b225aae01e96aaad7756fc6f756b98c0e361ab5ac18b2d6a56fc6e18def097e172c1b5836729f21f44840816b0a921f644318365244213cc2c7875f081558be33385cb097e0d9c1b294290b6641dc91a89df070a1ddcb1756b7830a06446b056b586d60d9c0c594f90fa242040b281c51ad15ace0cb81a31ac15ac6279840b0ebe165ab53c4f32d4d488601e836b06ca4884a7c56af888e0caab56c42506414fd62ef93f4ad57026c3ec88212d455aa6160808ca9670dac1b4803d296653e2b26c0472c995a9e2e58590ab7f00f41b5836525d213dcadf53d3807a4f4c97456a58b761372b51c36906ca00ec13055bf834a488691087d4a59f56fc96794f891fb118447e47bb89961184049836b06d2014c242803709b61eec44a56a189ee51a28a9c04d22a55a7e1b583652d3b050c08a517786d20d948bb569b86ce0d940d4876f08155a661b38365033a5a5e2208404ad2b547ca5356938aa650cab48c8b311624ba2b47c55f28195a3617b90bcad17189c3285689a85a022ab43d60b227a5872889c05d01ba444ab42c1e324e94246024849121215a0e4469544a257060c895568183724332b3fc02b05a159f60bc84ad019d59eeaa190a6acf3550c9a25677a4d201d2b3ac41d04fa048448256738316027aa18c667286159c638793a6acdf0b9c333934e8ee71f0c4848772acdb12dc900c4692401514624b84d88fe316f4242803709ee050c0cd91630f9e1fc4a2853f7891a2cda908c18327ed15ee23385010af64842b35c5df27dd51de1779476acd319b436190b4accf177c23c5665a69211e2b31c559035e4b0ab30c6052b79597e33382d0aafb1304abe509fa13e11cab2ec04d0a0656aab2dc4cb294d037e02e80df23391aee10c958c8d6b1aec25786b4acb306940d18e9aa9d714542d74f61861253aa766cecd1ec1595e38d9148acab1be4434c3c50e65112e09083bf10d2112ab29c06d0551594637b8732ac9f0f24884564d857209c2b25c7430f115926265952daa5a4b7ab23c84106f5591644984dca23b00f404d911d28d141ee83d8260ac8752cc04d56418b9608daaeec4832a7944862a795dd224202723a5c74b0f11506e0188053283601cab1ac5df27cd059eb1a8166ac7f015c02c8818ac7b109c22b563b89e658e607c811c81fb048c07e43cf879e1c3c1c15637a36a1f5a07ec12101fa58d624b80baac671c6c87a56318b721372b17c71b0b1d58b649c802cac570f54881562983b606b48f380ad0042128c0675627832e0832b12c32f216e0272b11c293064158861eb83b0a91f02fca47832aac3f110c3b687acac3b067c04e54f7863653dab0dc1c5030a02fc3ef87d30ffa027c0018164ac3316e42d9561786520ef41955615836202cab09c1a90139584614f832eac1f132cb06c5bb2bb103f607e812102cd4c8e98382f72645582e2de84dcac1312cc35e56078d5a1b1a844c19b2111579e22195e6ac0b0f5c16551f7806a0a7c8fb43ab87560b2a8d5c4d103ca46aab01c3cd06fd58060a18074ab5b050cad655ff8cda1af2afec2c9011957ee0749312abf312a416a55f791b615d2afac4b30059185616d86148393015c0e480baa7cb4f9444651f3803247caaf9c047259157c60e0813b0b7208eaaf7c37915755296265805309b6529403955ed89a203420b4c54f038a05a2af5d15b019957a617b90b9a172) (q (ReplayFast.packedGroup 6 0x1746838df901ae0114903917b0582364c30b96018bd224ea895d12b2c023bfc82590091d4a3ee442f9049028613dc0cd902908821dbcb6685bf209d5b3610888ab0af1217e01b85c90982154c0a196cd1f06060c07c949f1fca51a4279858f20521d7c2208379081a045490f885ead9b1724abe96b309e65afea348fe4ad7b46d446c867ea997196ca6556b984ee3612b5bc01102395ace26081b123215ac60c48572ac2b1304b0a5601890644acb0056ab863e07d483a56a7849a484ab4cc5470a7e1cfc2d581370c4a1af2b1bc4d12c6232ac18f831d285958c6160805d03ea030c869942ca8f71184a3d53ab80ba134c18d866d20ea0b440f481ed003a093493a93ab011558be15a86250ca9580677f94dd89a23d9a895c461090a44ac72086d11d523a3cadf8e612c023394755962f1d4e172426085530306527c7419469286a13cc46c858f236a3a643af844123dd527e2a984c10b921344025824905be464405794dd293e16cca75851320ee040c91b84b3059e030401654dd85be092406191fd059e19c4a6e562f812a153cb059619aa5e222ab00ce611d1e3aa4268831b0cda47f474194690bd2580483a80d31216008c01282d10146029ca238e9920ee53940c3844128022efab00c4f32c0213dc75356018b9213042a991c12796163a13bc2af04ed56fe24281ef0abe52546728eab1d3211040cc95bf004205e40bf81b107ba3a9cb05876f111a217420455bf9d32196c2af81ef09a20354177942f227219ec3b58eaca85f196c44688e1285d52562af81ef09a20c6c06a80d3004200940bc80a523a544ae26884831ece3b7c781942b22563c14a4a8ee72b7750d48aa88932a9b514cae55495890613447b38ed31dda3b7c02e80470582022c09d8157029e481476b8183074a32ac0e0949527de236440a82092967110477a54959da6060c77685df08de554c77a81b508a6595c2208bbaa257120c2688f6728563b4c7818edf28ea3b9ca3485e909e60c6c65581c109ee3c042e4912b0cfe1d7c0da8592a257234c8aa9081112644aca305475890613447b3805d008e0b040458157029e0c6c8699204a8c31374a29c5c11e0d50ae24184d11ece3c0c0f7855f19560bbc18d8f050992196ca158ee7286a234c8aa8883112650be35084dd0f0a5862a15c05d0906011c160942b01154ece0d885590b2d434e31290d2a757055ca16927d2821097e27b8572801f207c007825ea75344e441c534b836248862ac817aa40b0ec476b942ea2ef17a433c4fada8a612da7b3c05d01ae0114a304e2b8b2a55342c94dcb833a08326ddc5bf088a08326d7c05d008e45ea6d6c30d01a6109c1ae426b8316065c0d28f6684cb09ac1324d8784de44141b04d8580364ea26b0cd732c02339a6aec06328e935262a781930ae935060f7920520e934ee394872d03ca16da69bc4bf0d1e56ec34a4d35834a068c7d64d1f81c20c340f180cc99cb1324755490d88a20b141b04909807a2036a4a84da900f39f42dd8e768f6b199c9d5477189923efa368c4851ce51b2e25f93b289b3128cb184391828649840048114871f1b14ad8438d8cce0c1c16941d18aea15e424b846f09b105ae1b9836f02f9016e01e8d8501361f644318d4900b60d9c1b28d1f034634d4202405b80b600f404d87d9104236140b58ce5101a45dc1708d9682d700f404d87d910c605ac6e1875f06ce0d94b67416b80b600f404d846101220da41b587d10f6642043ec88631042357425f85651a920e44368838f071a1b2c1b383650ce607440fc8daf02d6102c20284430ee2243448488071a6e35041708d3b22ee1ed26a0c1d502c934de0d78d3682d736bc0e8805b007a026c3e9888d0fa242046ae836b06ce36b417081af1b0e3504b55816b244215246b04daf830236b60e88d5d097e48320e8c03d01361f64431836706ca5acc0e88dc29b0b016c16e8dae9ac313cc25f858f0b7211bc26f4d5d9b963572672cd7119ca40a26aed6bf1b75356e26881ef019e0ccc06a4d35888634d202dcd4900b6349269fc4f32a4534de2ac914299cb00f4b664ccb813e58dc202480da0d633923e0c2491b010746b4c8d6080b7016c2ef8d3f101a07e402d85df1a920e441c3836b071e0e341b48365007a118404896ab0f721214b5c809b0fa21f543d9921f0f6a1f0440587f30292074469b8191022907460fc815b03b607445ff8b030ac71c648a445618ac61582406c05b0bbe5af401e880d2d565ae404d87d910c6332a69fd6ab0c0e365a69bc6071a75332eb4c86071ab920362ef96ab0c0e361202dd6bd1c56016c69b84bf007a34fc665809b0fb2218c406836706ca1d7c20584070322110c6ad4ccb897e332c33386950eee36b43ba8d81005613448524dad8aae55546c0c2d526960b4269fce2b00b612fc1b38365007a06bc2ac8dc301361f6443181a32d62488269bc4bf06d60d9c01e8dad1a6e34fc0c8809f0fa242040b2816b03821524268962e9a6f06bc2ac81a32d4e488202dce2b2d7a00f402d8db520525b346b8405b8aca5af46a4839106d61b441c786cb06ce0da41b28673007a11840488daf00b6370c04d87d90fa21f4c43190810f662234b4c8d372d6e05ac202840b092e110c3b884db121a12143da405bad7a36bc1b38365007a056c02d809b0fb2218cb4c81a31ac310142218d8080b7) (ReplayFast.packedGroup 6 0x5ba43b28e6d8992403a3b2c1271cda1d94b6a84da8ecb049c73696e90eca39bcb3c8fa49cdf5454737476589b61724737888d10de1d94a8b4e6f9cde3a5426496f31d26555c32d96e12a8239fab79c4c92d29550643785c90eca5502b74ce6d024e1ec47d090110b82137cb6ac88d10de429c7e655158fe2402a84ed51510e5423628986f29cdb049c806476589e639b2093c1272daa525484e8f96824f049c84e96d50eca560c3d88fbe8ecb00dc446886f08e617842f385df2a2e223c3e6889322d244e43d88fbf0cb635b46b48fab0cf646243b2829900ea01cc197832909ea051c09f805508264232b6acfbd213b5b54b749495213a5bc626f96ef8b823fb284ec1272dd25b5444a8817111e1f344499169292a050c930805109a23f5c2208199213a48fab74d6d5024e5bac44787cd02865ba2b76d48704b55bae05b84daadd301d414f8fe8adab049c3d8917d2daa560c8ac9052adc7092c2ee420f8382083ab6ac037111a21bc23985df111e1f3490ec14325ea01d2736d57d293d049e0938e79243a525473656d3a18a223cac1530d812a5ba290ece790f6239ec32d8e712b06223489c867b0ed639f2093d30d1d52525409384df0b823a32093c041292a223489c885d10de11c49a28e87024e3a2c32d8e810cf61dac7464127898213cc269831b1d0211040cc8553243a049aaffc3dd08114c363d8930d19ca136a986c88d10de45f498684c9268a3ae2986c0412619518e3b794338cb619ea986c88d112645f48b4886f08e6177cb4a930d1d35508e2ef9188a61b570c97ac2992313012c16f9188a43b154c3af9432a42b1dbc0d092f4a367028c8f9517d898246440d8949ea257041c3d94db780a203426bfcd7f1dd9369646788fe9aff3b7c268849b1b4a35fc7829583111e1f346db816101e6033c0e0849b1afe36947829583112a205c0a196dd1e0d36de02892609b4b05847204d7f9afe3b7a6c5c897119622f26bfc31b02c203cc269849b01a232ac0118051238602dc26d888f0f9a498444a8817111a21bc42e83dd0382487471e4d5f919205b647b873482c3126c0b0816d1a1e38646af8d9d214e44ac43a4d5f808a035c37283af22f905b60b0849b1b6e36cc02280d70dca0ebc02e8dfd1772362c6bf865b2dc205b46af4d8b9bfa2ee437283af2366362c24c84c92dc236926c5c4db111a224c4379169214e4854177923f1b1548562689214a367011406b917d80ba05b616f8249261a02bc25184a5236600b40b681029ecf1f0c47b4db79a1605825dcc4d30e521cac18d95fe82c305845dc8eef008a36dc02e84d128c6485418996e310a12ee60b0849b2dd62ee48be84d10926011402e846d1ece1b7c377917b2daa36625dcc16117723ba4b75849b214e21d48aa94351e1a21b484084932da65b825dcc161093601748b0814f02ae124ca1181ef1771508e2688d0d28452ee67708ed50306055c0fa9029036a114c5dc5161808e124c8b056eb82c23c2c70a8accadd3153ca9756e78cb65b8293bc87522aa19fa8bed2772dce017406b804502ae053c18b917cadcf485425791fcadcb17a455b517d86260ec416f917c81ff03fc01656e381ae1344a318d5d24e95b8602185e925295b7622385c1041d5b5e1b6837104e55b5630b85e9144145f68be80aead2f099caf0563189ee5b42566c4d12d2d058624d816101ae124cb1884d30d8e2b32b4bc4931ecd5a262649056ac63011406b805d1ece24c48bd416182c23c0a15ec05d249d0ab615e82ad07614876220921c82c3058477654db88861dac20352298d8e194290ed5410332437e914840482c3126c0b082f5a92a3b9a0b0cedf00ba126c17a831b02c12146249968885eb3b7c02e849b21be05867828d051a12560c4498895102e45a4446886f10ba01dc89c865b0582011c2368493011604ec90e954109ea13e423985df0bc2554c1ba867b1dea1d94220819910a20cac1048405022a216417a816107cd437e02e84d320ea034416080471a0e0174b1890dea92b429c02185e9218a536c94a4ab78cb64a5224dc49b156e37b4a15c48519c52ade55b849aa2574554a1a94f71c392ade24186e30dae0e742368d0b1bfa035c90382c10c2e36541c185e9156e0de46e4449badaa5b5ca15912b10e61fb443a916922aa402482596dd2dbe126c7dc8fe5053e570c814449b90c6455473a8e850bd2126c75793351d69126ea4a8e630982154c24d902907ba060c1bc9696adbf4134a1a8fe4adbb412c8aa87b11d4a3ee4826865b2dba3e0ca4f9049270b062401b814301f24e12b6ed6b320524954824525789a207bc92b817eadb711bc2bb56d98ed619eab6bd42b09065b54b6b8e1529b95b5e24196d5240e50ac160804500ba44ac43a91552dae45ec6cc84ab286a485418d8e1aadaf120ca6e96d5a8563bfab69c4d11a1a3b8424f831b275632ac76a95bf83824c560c19314a7570bb49d5542ba2564314447887522aa1214a1586d11c823aa4adf8e8322ee1264b67c4dd2d63170475655bf890a3a3c3688ea92b7e1ec4672960b293e3a9aa3ac54f2d6150aeb67848329ba5b3c89590c5111e21cc3f6887522aa3b7c781942b1da651d4773917709325182a3ac46d1dbe0174241804728ea0b04782808b027648740c180f9022e11bc9f7512ba25637a4b67c483090a337c37786df08da))) (q (ReplayFast.packedGroup 6 0x26c3e9888d0fae20543ec91692372120c88f90791f2e3facb7795caa0f3049c8dc848327ca00f404d87d922aa45a43eb8815223e01743ea921f22c20b0409d90791f7e4fbc2ef846f2aa60dd408f81a31f5541e602e9161029e055c09d81272372120c9f2803d01361f648aa91690fae205488f87d5243e1f4484090790992478283cc05d22c2053c0ab813b0582049c8dc848327ca00f404d87d922aa45a43eb8815223e13443e9888d0faa487c3e89081012e13742dc91e127de177c91495530e560db490283812cae0e9439c86c720f14786268803d012e38147008ed7032e32ac0e081ef1f124c5407c849f022e11bc33c511f80ba025c88f8f971fda1704223832b05de589c83a511f89a201748b0813b23c2447c6b78d6b28f5447e22396dd223e0caa9f2c127007a026c3e9888d2c6e3ef4b4493e4ac6f46e4093803d01361f643eb87d322d2205444684d31f7a4f9426a9637088e4162b1bcfbd012e0cac1778cab2c4f0704b13547b80ba51ea9f2c4dd0b8241628dcc12727ca58dc80691b9121247340fc90110ed652428dcd1b927ca3a3ab1bc12727ca00f404d87d3111a137c7d095fd8b824042aabcfbb2a83170482a55158ce20b42a4fc3c9076146e6835812727ca4034a4f8fa12372403aa4fc05d012e237c7e68db31b62124ca3dd1612c6e3fdaa3cc5df0f714f96093803d265f026c3e9888d2dd5478602e916109263fdc7048e0d2c6d46e69f29582a2ff1f4c04d50878b82137a7fbc047210d3a0639f854495cf54e48d348ef859207d40f9885e82c30704477412782c240240938ff70e9605847c18ae7024e3fdc06c816122fe3a048d591e1237148962a7932ea3730254824904d1fca02dc2a7947aa2ff0584825516589e651a2860c04722251d2ea8a874aa043172c2a988c2a03b45549f750019c36387476b4ae7824e3fdc06c900109a62b9a800c1e5024d3ffe26881e501a93fde0b08efe9fa31cfc32a4e5d80ca018c01185cd03ca4b5c26991650aa6144c2d988c30f1e0ec413b86f30c164302358c6ad0d62193a0b0c12702c2397406c8e811fa13f4ea2a9507267d3f4680c8485090611847e891b922261d2c7538eab1cc2196c9868e9911a649527e8c4850906444c7544e7fa2fe19fa72ec12702c2397406c8e8123723fdc7ff9019006e3f44800865b2a3e135c73f82df252a17a47e95001a00217343b786c720421dfc2dd8cbc9fa346e480e8e7f0cb60b7c94a85e91fa13fde06c8e811ffe4064a4f94951fee132426d888f0f9a224c8b480d903ca1734a5796c900a20bbcab4922506553fde8dc8ff723c30b7c73f4fffa03247847ff501fa8f24d127ffd1ab0b9a406c7ff901f0d8e1dfc2dd876d1979545600c801b01b2076c0d6967ca3c3406401b80d903ca1734a5796c92d12014417784db1986223c21b823b0f9a4782a4fd51f2dd5521e2ef864ea8f321cc85494558a9e13dc0c78572a2e7052ca3c4e5d824e058406c901922e641ac6728e5ca2e745cc7544e5d9cba3a0600c94ae9cbb1d2c8dc8e5d1cff036405784a30e9607942e694af0046515272ec46105be521c72e90a70bd25b8443a865b22aa49e474e4e5d9d16397474080950a9e39faa43ceb92dce3a1aa2ac0af094e12a42d982d50eb23602950c72d0e5216c293cc76f0cfd406606c9018a2e701148b7c4932225406618d96c882c3049c0b084852031427e93a814b01193e9606e81531f4940668358e4082c305847764fa5abfa472a17ac5bb09bd05860b08f0105ea223426f8e958b763c1a1bec76f032a15d217ac86f268a3c020b0c161024e3c0c17a80b7292a3b9c01b805109b6223c3e680730532223443784730bbe00840328063004600641be82729aff110c783437d89b62234437951709e6224c47291391cde173c1be8f0509a207942a9865b0b6619ec3c2875f0d42163c83b82ef2a350df61b684db111a21bca8b84f30b9e134c96b8d0b03ca154c9f985b311861e3c1be42f585ea02dc26d889311ca35fc74a4f658e7e0ec274ac5cf09a207942a980d50b660bbc3c292a11e0935fe01b84db111a21bc23985df09a6173c0f291650aa6469c06a85150b66230c18e86b10d5a341c6bf4e9389a245ca0b0c1611c8139be0ed928e96731c641c04861acae0e0438a859290bf0ad42499275026e126e393854482c341ac093c49b02c2049c7378ea510be40547d18b391f9e429c2f4887510e645548548861202640a40d0876f0cfa127c2ba85bf2031218626084d110c23dc40f7927890c340547e790a710e61fb401b9029030e050c1bc88609673217c7d18ea522fa3a4c8094b07ab6a11ca579c75f0b25217e42f8ea5209635d46b88af31f864d1427b887510e6455485490290ede069c2bb8579093e15342a593190cfa171c2f385e10da92bce57996b31d2a3d92579c0371f32429c2f4829f10ea208413183792051217e752904b0f9e134442f8fa51eda07bc2af81431d263fbc2e481b12afa16bc28c851d160e2ce40fe8af29f4b3a948be8e932091217e752904b10be30dc824485f9d2a217a3e7c037214e17a414f8877213e1f3ca43485f8286217c43b87cf00ea0a7c7f24e9582b6527a749c03702864d1427b819b28a930de9a28c37270939fe3b794ca9cdf049c77f4d7f876209dc39f864e8ecb134c028916e824f058424d8d7f024e) (q (ReplayFast.packedGroup 6 0x48a405c953d0fb210dc43181a321654c068c19312a5f3196c9895277a44249dc8148f2f25f2429a93bd221007a3cb42f49301252948b62f49277214d48860fc803d24423d5c9169331a0524c4e0d1876b22f14886191803d1e9e4884a488908a603126448452f9807a21dc4589574a59f17a43b5867ea493177c9644d9b9d0a5b947594d97807a46bc46f8d971b3624147f9523d91be3fd2916c65b1ec23d52914d1af24d24fa286fd1af23521f643e891552106437c33d50679d6a387c7119067120a46ba910c9090ed646a2902c4990cf5471e07482b926254716265880c920b133402987d10faa420c3e680bb017a241403851b9807a525a8c1c65b1ec23aca05cc03d235e014c3e887d521061f34038807302760a6405c45618ac205fa8adc749260144aea7e84daa23f06a4aea510f83824cf286fc65925f24aba05cc23b06be070417780b8920b048420e82f9120943063e9886f259d41e6282910e9f4b067c72ec769249135d639087230d3935c627b8eb89ac30b5c601923c9957196ca4c48ef899220323e2c29f2cee4ae2141c55f1a8105862498ff6819305840649008824f06bc91040c9824e3e940b080c905064132151c06f028e04fc3e388970f8a03ec3d942838cb600f404d87d922aa0a8c33d424585060912151d1832051032606482a311dd1d9618d866d0ec923be336831b024e025c3b2cfff004623ba2a8c1a50ed245e2151c2a306363e9409380250192134c0b08097012211b45dc922b06de02dc2a884c52092474c2a493308aa3006472e42bfa25601c2151ce930193049c2a8809701e64f0c0648023024e025c18d9000820f03cc9e140c982c21544093803d01361f543e6809701e6032414c81071f72050c3b2806e820f0afc079928109a633a467381071956033c18f806304ed041e67381f32181032606481610aa2049c01e809b0fae205404b81071f72050c0cb831b1f72134c65581c10412111c8274107807a026c3eb88150faa431490f87d910c645a404b80f31cea065c9e180190046041c23a831b1cea134c65581c123860f74814844121bd041e73a84d30bbe11bc1398eb506ea5abc08e82ef01f232ac0f78e6281933e9409381610aa21ee42f0953d007a025c07984612786026c3ea87cd012e03cc94084d300a2018c0648299057e465c6b08ce92182504413b40c980a2008c00c85df01361f543e687d10fb2218c04b84d3012209cc83c8071020e04343d991c701361f543e6805100e204fc8cb829d054649846ba8d7106ea008c12887d910c603248e1824507ba40a440d8439080941e6011801904e60dd48f980971cea065c814907924594306674941ea0f311049134551a0d61542800c66d11df0bb4168455182c23ee4093803d1f4a026c3ec915502c2025c2a888ef02ae053c15e907909a232ac7f29435200141e609381611f4a154447782bd007a026c3ec9155029e055c04b84d1195641e42ef93ef200141e6160814f02ae124c914872b20de1bbc76b48ef807a026c3ec916922aa017404b9161057a134465582ef2d5e3f94a1a90668aa3049c01e809b0fae20540e085510276065c104844102c240a22a8cfa50aa2049c02e9161038205840f78fe5007a026c3e890810fb24554a1a88ef1f2115460938fa502c21542477d315093e45da2a8c19700ba45840e0803d01361f5c40a87d5218a1f6441081f303ea154414c90790bd251a41318111041608242dc84471c4223ba83ccd991b3a49d22a8c1f503de065c269805d22c20704249803d01361f5486287d12102023404580c3003a41e42f4946927a613cc2a88f8d0cda17246a79698a0f315447b64fa582c2412a736c7390de5217e2ac817e8273145409c455181f247140b24161a37212140b08e8f0aa205848dc8483024e40348078db31b6239b432d885f218203740a98fcd011a17a415a82c911e64c3c8ad81812782402a42fcfa101321e263e9888d2bfa13722a8c1612372120c6d98db11f4a049c8dc81611f4236c46d9900d0d32120c01e809728f63f342f4809b0fb21f4c8aa888d0cf256dc24f911f09b91356388861683c71e24aa585c482c3049c8dc848302c2078c242803d012e3aa404d87d90faa1f4c8aa90c5111a154426984d51d0617a48bb94690cfe56dc32c84f30ebe137418d85b90ad63a9c2c982ed28e24dc22a8c03d01361f4c44687d911ca45543e8809108c2339475584dd0cb654bc9f785b90cf61d142f385e10ace3a9c2a4865b19c2337426881e5285e16cc17782f10f0a3ffc34e80212b9a39bc4658e610aa2225a26ac1272372058424181e3090a00f4754809b0fa622343eb90a90fb2455466f942b06363ffc00c8e5d1d4e069427b885f092e13542b9485f81221374998849f0ace19ea0f1d0c101ba054c046829902a6037402e803d20f2026c3ec87d322aa45a4446832905de034406684c709a6078c0ef84dd0b720b2442f8e0123c350d46c950798532037402e8fe91bf237f485e82b505920bbcaf546d18992505a0b0c1612372049c01e809b0fa6223436880b709b91b4624296b10da1058602e8127007a4f9404d87d3111a1f648aa91b90906025c83c82510bd245dca1a95b7093e137488f8fbf1ade35ac18d93ab20ea05847b1511fa372120c09385c120b6017404b8e0d1c120c6c9d5907502c23e2a83cc127007a) (ReplayFast.packedGroup 6 0x1fa49f74d5d89a23572b59d6d3214d33e667c8cf707615a661839398ad13011caea56839dbe16f4780567dac060232af9c18b1ef138c67178e31076150ae0db8a78a6e31c9c39586d70dc64dc2998c19703163d8a872c6e121c94c06a81809aa58f111420451238572011c12492c7228d13c618282aa856f13f4278426d8ac609b2155c2b705560ec269bc1c522465702413c47308e2177c2798d3684f7209c13d938d0ba6412213dd42b104e4c0413d84bf0d8a57cc16386c5007a124caf593310bbe11cc9f390c50302065c0d1888f1ac655fc2dc93909b0f0b9c6c3542ba5624c02148c37928550a361468291076159de1bc8c50a60309ec362803d01361f5486284730bbe59f4b3b9331260159deb3b8826acfb174c413567584b600240358114904f09ec413938d1e91361e36282bb0c0e361c1c755f3a052068caf94faf83ba4a3a13dc0df209659d413d80df293e0264b518fae84f74ac413d567781be0c8cb3b427bacea037c01e846101220c8c04d953d0fa21f543e690c508e61c142e9827b1d6159de01e809b2a7a1f5486284730e0a1f343e88461012209ee91480532a660f0c15f825504f559d606f8f4aa55b4ab46c0563785ba1a4ab1ac5bb0eda0742a3ccd271a561bca413c03d01361f54862947908e5174e01e91c484f709ec2e98826ac4f093416b56198eda15e2afec5df0f6957ceb1a87b4a9930714ae05141a28211caa3dd6b503a151e62ef86c5266312fc3da50878d8a4dba7fcc5df228d21de0f888c281bf21dc06f4f1f88521ae243bd4791b4d037e01e8ff910ee369c7fc8f1f01be4cc27fcd47b1b4e3c7c06f803d11be026c47787d3111a421c7fc4877a14e21dc4589067013d3c7e46f8f1f1fc94cc601e8ff3266240a278fc03d1e3e237c04d87d3111a5bc2185c30b299151e6a3c9146abd71cac39386549e3f02e401e88df1e3e47147cc55d586da0dc4136559989a207bc067541d89a2507285ac66d216953f6862888f2a8953b60e082ef017d532618783b0a93f1f4cb4154998d860c241ad5497a0da0d6aa48c75f081951c61b6949ea3b70c248e1484f909e0a92760c30923b53a36943802320e9369e7468ea51d82369c3dcc2bb007a026c3ea921f0f9a52443dc4da79d1a369a760d4711d1b525ca4c8ec111be00f404d87d3111a421c7b08e8c9d8300f404d87d3111a421c4778ec0a92f237c01e809b29321f4c4469087292e3fb2a48c5df2921526601e88ef11be02e47cb8f611f7d434e03290d2a92f53b42ef82bb007a026c3ea921f0f9a52460cb839106ea4afaa3dc8df01723e5a9f4c4cb111a222c44787d321061f3496f92db03f64fa2a38c0b91f7150be3b5942b888a1032a08c4af05ad4eaea15904e87df0c448e1886b0eb20fba982c36f06e20b5a8cbc76b28650c3607096c9061a17340f292a1295e01942689196a3730f14acc5197a9724dac22894c8a1bf1b444728e1f9126560a05cc0b91ab303846abc3072d9132ae8dc867e91e3355c6ac83b08f171da4a1942a3916246ba05cc2a31ec223c49588ea5017223c43c58cab2ace1f6441087d5243e1f447a38053205200f4048846103464eaa655cfe511e302e4242803d2562026c3ec91551d5a3a0c2f4867f0ed63a62151ccab209a0a8c9588cab007a4c12151d33d0bc202e423785e70bbe465c15d8cab007a118416c826f11e20dd48149411235e1f4484192af05f20bec3ea921f0f9a024432d884b0fb22394029825121be35d43b587451c3e068c151806d023d504632d93131ead32ae05c848519564ac47554cab807a32ac8cb85df228e0b6405c84c9090600f404d87d90fa6239444684dd285e4554a089432a85f02e4a15c4851d59507e004811ca8230aec2ef865b0f321a7430c865326a71cfc39c9352a7cb21cc3f6811ea7570de4131826100da004412953318cb64c4c7fa53059d6a196c9985197a60a4ac401e809b0fb245548cb85e927de3b0433f876b1d394dc630b8652a67b00f465553058172121401e809b0fb24554b6f501da03a1f6293bc023003a021a91ed0a90aed4886a5c823ca32f4ac47415183a61a234a8a3c2b92be541a62dd901ea0cf068c8144e358e521ad26d5d6192b05369e46f8fe49b3700f46cd40b991be02e47969221017300f446f80b9238a3f9205cc03d017203a446f809b0faa1f343e890830646369c0299229232e36ac7b09067099623bc95780bb1bfe38d4b3a4dab807a02e407490689b4f00f46d391c51d69369e04d87d922aa471481491832db1366e8a392af0fbe1f4c437809f021a11c26cbc49f0ae102e605c92771b2e0c8c01e92b1247a026c26587d10faa237c84187cd1d1a36ac6d38053245201cc95796750175365e05c9277064600f48e293051b2e4ac46cd5305a4ee02e495886c3007a4714814803d238a1dac0d1933d013e10dc3ea9305218a0a64853941b1d094cf601e81a3013e1f643ea8863218a103423890a7022248a474250b38ed62b8205cc25124ee0c8c01e80b90d86471495890b320cd4c069c68eaea1674ac401e9069a38a42cc81440b984a249dc191803d25623d8405c930120ce23bc9c69068a60300f48e290290ed6437c757911f1d6542ce3b5803d238a437c98040b99ec24ac41289277064600f405c91c520cd02e62e792b124ee00f48e290290ed600f48e29301235e))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc84180bd28f12a4e1b8836f2a192a461fb80a3177d2a3e1b7836d18462da40518a9e930f2a7c12c8aae90bf127c2bb45738bbe449a03dcdb10ae635acb9e807a9003119c026917a80f701ec69341f785ca012cb8d407d911a53fc445407b9002217c0c2809d19a6132c0e287d1210602ec000805100161f54862950110420e7c1d1815b03ee261c024898700f601f45488347152d01ee37786df130e011c30b836d00f62a4c54a8b0d151d01ee37786df130e011c30b836d00f630045ff8bf5161b09646c9407b930e01ec023834d161a364c6fc8dd70bd251a40888260930f0dc41b98987227a0d344c9802ca27b24848bd4987930e45ea669c85f038a20040c2964919bd217e6a58cd310025cec0c080990fa6223466f84cb2c92070442f960b2e6d334e4008cd30fa244f4b9d8181013944f66a18dcd833a027242fc36f06e6217a669ccd321062004265837106de0dcc6a58df90ab205fc04c81c10fb202ec05f915500a20bbcb748dd723b60b3c70082d923c1334e84184cb06de0dcc6698dcc9aab0dbc1b991ed1aa9334e4008001099637c4408c19f227a027a400c6ef0dbe2004683881119a603940228d5324c20144b74917b1bf2364c30b96011bad498684184cb06de0dcc6e6c0bb038247b46a54d5385ca3502669c8110996334c6a9805319bd354e841837106de0dcc05d80bd03820bbc676d1f102fd334e4008d072b1606e4b9d8d5319a633b43f88d4699db354c6aa86eb0dbe0dbc1b690cd22a60d243c08d430ede06845da8bab07e22f12408d58b1a0e200426587c90fce222c4088ced2e76582c6a94ced83022c0c67680531b9a49840a18033090612146f095ab166e13cc6cf8379023d2046ac58d0710021bac36f80e51a965cec0c08781287a37c46fc85bd115220441b695d52e723704105876f1b4e044455d55d58b7a13dc6d38dc4ab8300fcb69558b9a0e2004b928d4a94db1304a1d480194da071426580f91be25704400970e9607132cb054ae98996071496d90831116582a536c39f0746056c0fb8d0709820714574891728760e541d1836d02b229b40a18cd919aa0b6cba04ae9830607141ca837107460dbc072815915d20b94025958b2ba92ba6072836d15d2028cba1974119aa050c581574381ca0dc41b78cd9059e050c1a08b0cae830de45ff4ae986da2d44574814319b20de466a573f9116572a8edc37106de476a68bc5c11a2d5cf6b958db099ef07041b7837323da33dab9dc55f02d55ce61b78373038207148f68d46ae6f0dbc1b991ed1aa5313e33986ef0dbe0db412883790bd2185c627572f8ede57bab95c37106de0b74a85572985b23502b78c2ef238551061b8836d28815a26242827a9af305fc0bb8559037d350615c96888ae715cc6b54d39830206940c58d792de234e22b9cdb12e565cbc23397291a0e13442b98df10972154cade85032d2612dc2ef86050ebe196404c97371bf115ce68380310b7a067ca6187d50fae487c40a90a90ae637e402a8e01062235047d28e089a830dbc2a4854f1a82352a2b9c36f06e64ff427981432112045c2b981c101f215240bf8d4aae6f41fc33e572fae5636c46eb972f1a0d5cd66eb9733890a337ab97d41d2e5e5cc6b968df8ae5f55cc66f572d86e25a62b95c6151b615ca6a0e8cdeae4f0c4426986610d821adab92c1b12de1495e2af9256ae470174b74572180a200b2b78c55902d54eee25f93bb0eee1a3a365c6030d955a7e0c28f84ad07407495c55b987320e9422b4007800e0034a975573890a037a6d3c1a12de1015632d941d00aa369c26495731c820264b4387d90fa63a9c8aa888d2b06120c91155739b4e0154ab995b91e025a0c0cd81430992582c44a881704223c1c2228ef4ab7355cc264865b0972140cb49875f1e0e5b8444691390cf555ce264865b01325a1c3ec87d322aa223426d96e109064154911c4b90a065a4cadc95729b4f50747528eff00aa02643ec91550066196c6d390490aa2413a6d3d5bd0bbe19e202ad22300aa1324a0e8e4101321f4c44696ce80ab488c26480551df20264427c7d3111a5b8481d40558992196ca0e832308c2121401b8da72d66136c684888d111e050c43787cd00e2545c239800709f213d42f084a100aa066477a40558992136c44787cd111a01dc89c80550e8a50ca1c8c5c90b2501569308055028601d41c8969f109d488e814941d1dfe488c97c904eae3f00c4477571da61a222aa27c299289d15a62b49432ae370aecaea571990460982b8bc4f32b550ade08082b690c30f34430484f876e213ab8ac5b30a2e16dab89c1ef01a9454625785c90a264542b88c10127e55c3e448960aa99b49eca66570d8c1a56f215fc60d091a195a12ac255057d56e62ef95b8ae1700c440656bd83320de43b596bcae13199c9d7570780364fcab82c4d128515c0e3ec91552e034fbcb7fc5df2b795bf61ee817eadf713cc9fec4bb091a4ff2a25c4c328955be60e096c4adef2a8cb018a6eadeb153c0c48e5c8bb3090c2ec52c78ed64b1ab5ed6bd285d5bce1e282a4ade31dbc2bc56ef8e2a0e1298ac7fd2629444e024848f22255bae30a8f04add3119c024917a871b0b741c656e58076027ab70c5c109b95b7e01d880cadbb26e412c89c4adb31ba43bd56d5807e06641bc8114ada70de4130507b83460de483d809ead6b) (q (ReplayFast.packedGroup 6 0x34749574d2189e616d2680c483238e01ea668c07b040a02e467f8d228ae715cc8ed8d011a66346cb94971f19a1340603d8205017215cc1b7837309965514446888b0fa6420c6808d8d1a42535c05d82ef03824c1425a817f013a36240c88d3c9a430144b7495609a0355144459083099601ec10280b91a020b6468c8d4105de4abc66d4d019a0234761778d1986e20dbc16c82ce9a03013c23395451116420c265837106e65c8405e4cff809e0aeca204573807647146934205840a15cc6eb4cd789964aba2b9cdf92e5615ca616c485199d2c362af836f06e634fa54ec2e70576181c1374573953a37e41b792350ae633542428037152633f440691c50992346c67d8da28ae7010c5498b0d090a335c2b98cce961b30b41778b0d199e33fc680829f19f60ca468a91691c3d2c3640691c50992346485e829f161a33ec6684d199b7a33ec68e4d13890a560ca5593069a0333fc1b78cf5246a529414f8cfc953b37e4680802f003e344c69384cb1a32026c3e9888d09ba2a743308e090b76571c6f84d199526341a689d06b00f5340603d8d0122de349a54ec3a1073e2a72680cdf906de48d42658df9152630b41778d93008634046838dc501360de40d187d10faa420c90f80bd0016002483d8d1188de0472680cd93008647146834cf9a56201ea67bd41d01912a7e0338800840b081454f8df899df12349314a9f8976181454f4c35ae5637e254fc48d08f9081654f8205009a33bc67a805309963404689807b07420e7c1ca83a3186a02f43ef90830ffa33dc0e086052b7a344499f81dd19f133de027804d19fa0de401783a1073e0e541d1836f06e61f9c30293fd2b7a13cc68881a7023a03e48f68cf899df2a7c102804f19ee368468d8d890996068c67792de99ef0814017807b06de0dcc04d87d5243e33dc6988d2106f2068c9fe84f3023a03e468c855f1a7f07740bf4d17801659d267bca9f099600bc04d87d121064abc1778cf7185a374267bca9f099600bc04d87d121064abc17787d5243e1f64410837106de0de40d18cf72836096c13184830022177c08e84f32a3611e267bc1a306f22a7c265802f01361f4484192af05de1f543e9888d243e345c008811500da30b4ac18cf69a2f2a7c2658053005e026c3e89083017607043eb90a920f6177c68b95bd1c4a38cc3b685bb1a92355268bc02f0996026c677c7d121064abc61ac2ef185b199c9824a9f8092337a54ec6670fb70c849824205809e01240268205199e33bc66a972d19ae15ce95c87d922d2199c9828cd905de0cac2218cf2840b013c024804d00f60e841ca837106de0db46fc820519fa5a6454882cb19fe340414f8379153a30c46158687186a0fd41fd8c2d044e2d92102d72d009e006403d8db11b260a7c9bb8ffe80f71f6c6fc807b06461f6c10280c906e20db454f85732e4636340238d170fb2455416082730bbe4fbc67d8de29a2f08142b98a9f00f60c8c3ed80c92e4636346d784b11ace345c04e951d030205ac6a345739a2e15cc904888c8ae701ec1918d170fb60814064857309be136c8b685b91c4e35ac66f9159239a37c43af85530a06163a2b9c4830ae601ec19180f3153e345c102836f1c4e35ac6c99257251218346a58df10b6a06142de854f1a7d2a7e03d8d8304a2345c95c87d922d235ac54f832f088e3822713c07b06461f6c10280c91bad360e1028cfb1a2e01ec19187db040a0324b918d6725721f4c4468de309925b846f24d39a2d248fa68bc5731a0d33ee1b8836f27610816693820505de01ec1b8836f05ee470c7004cf786e20dbc8e18e2e840b08146b54cf1911a222c3e990832325081603d8cf11a4e132c1029193017e1f643e99169111a0cac10184dc840b1f7c3f190830fa645a4445809d0656081426e4cf18ae633ec67a84cb19e202fc841888b1a2e1372678ccf5038a33da609c4d3182641d2669d1ad2d5d324e8eb820c9827304c0694c81a0e21952611c4bb0c0a1a323edc7db0ae601ec1b8836f246a199c16b82ef184634046c492b90fb245a4b579030984701ec3ed844106e2199c1b782d705de15cc6838c01833a2fd6928809c952b16f4020969509ee125ca824a9186e20dbca8547db9ac601ec3ed84431b051f6e2b98cfb00f634e404e87d922d20dc41b786670fb60b5a2b9ca930ae6375c37786df0ae601ec6b58bf504a2185c19180c9073e0e5454a845306de0db46fc8dc50bd211046408c9315222b1a5fac32301922af46c94bbf890a52525b4c44113792af616f8a94952f02bc2549236952b0e841cf837106de0b3c16a866d06412a3e1b7836d130f2abc55e83f9159515ce549807b1ad60c8c1cf839508a6200402884bd130e19643368dc5151e017454b80b7152a2da444691390ae619e25b4d60b286e389a54ac6ef0dd61b7c3788a9505ee51e254bc3a1073e0e541d18e311a620bdc54a4a8f80f60c8c54b82df151d2c36678829f1b452a3e03d8441072a0e8419182cb151e2a7e66f829f1b252a5e400837106de42fc16780c101e1261e549807b1ad60c8c1cf839508a637141b8836f05ae48dc400832307420e542208a9705962a3c6c9844106e20dbc16b82ef00a20a7c677923f107220dc89c9083130e5594668498786de0dc416b836d06360304678898727dd2a5e177880100ba014454ac6ef0dd61b7c378923f016e) (ReplayFast.packedGroup 6 0x57d40bb817b004e47c2afac18110c2580c4238a9780962a5aaf9c3fb1b5d531625184a70b653b2e1e68ecaa1ef0f342128ecbabe651c25bfc76b17012d863ce8bf296732f745ef8a7b8f2e2f82155c303049a57d416b42199e8a09ec765408181022ce41919657079a0db4b01838104a21b5c37a870f04320564227822d29720aac13c8a7b16fe46e45b04daf8f4640c210cc3cd07021c648a3960281030864bb68223037236bc0da96030982020448b4daf879a5d9210cd76d079a0864b794a7b84a20c8c1988a7a84330f5c10c82232415361625482d2967306046d78b3906aa5dcc1eb97672eda18ec35d8d852eea0cfcb2b90f7298a0b4a6c2c1771b0a580abbac3cd07ae2ce4af9833f1b5e3b342279471049a0b3a123c24704e157ce36b838096735d9c1e68b392be55dc625284b10b215d9e15d9602abe75db4af9853b0c9d57ce6d7976d079a5d9c1ad822d010205626d7c18106925dc4118977310c20f5cbb882192eea211e4238daf034a57ca6d7c8471b5d5dd60c0920aaee74d0cb015771aeda0f34b79c49302b143de29b976c950709f48dc4a7b94ee2a0c53d8a8904fa5bcc1e286fb21ed5db6bb6833f06960f5c8fd9602a04b40940d28ef2aedb5db4b01576fa0da195abb6d1490e1e5db41e6822d0692448c0ac576d8576195c32a82692ece0d6abb5d76b204e40b2bb5c76d0ed64112bb4c729085251c2bb3c4250e560a4ca38576584460562423c1a3031a211a5dbcbad17661e745db576380560b5abb0c56f0ada28ba1ebc3d72c0548a6018922887af108c1eb958caebf1dbc5c0575d8ea653921ebc223043208b4118842307ae0b6411c56b98072447aad4c3c511410f5e21183cd07021b5c38c836d2d72086411183cd07021b6485794e487570f5cad4807f07555c5e2419716addb4ca4338946aa5c3054c970562182a6519aafdc4932bf54fa601893e8abf749d4b9d52bb809a130495d53bf85d609c2996c037277e46ba940c01d26592c0e26581c50176420c4458b028b47011406b80ae8263134c02e9281010e02242d181312c4148ce1849232952f0b7c54b54a18bd24822959c4f72a49432e1448320a1471c6c13a42c389a6428a158c5bd2942529a09bc1532bf60b0c15892b303ce078409b849b21954aceafd815301d24a8411d92b3089e021c09c90caa98b12a4a62483b806a20e441d881d0f9a5bb2131c66705a5097601a806e800b098c002825caeb71d6c6c0566d874a0e5c165565b899634dcb2d46818eea1a043bb966caeb307840f382acaeaf198426793aeaeab19b46b5573faa5e5cfaba9c42708a95d461bc9030ae9f16f4a9284972d0d5d36026866b097a133ca35574bad6a572aba4d20f1ad55d1e4469582ae8b0f2c1339108a783054c9e057438bd25a0aba0c5052d251f0633387c0ae7b009c0bf573b811a0224030942ca8d7119ca3593288cd712a4335410980220422b9cc26300da0452b9bc31f20e95cb61e59108ae4b0db41e583b0ae431064870526184ce0f3a868c3ed1ac1332693090d1199232cab8dd0c927b206cc078570f897a5a9e06b9290ace73ffc07952618f0a4982abdc0392ce5434e15790d29d1b0c6c7465115862a5a9a810c4cd222938562e5957a856f155415b4ae783ce40822ebc4cf15cd09162eb82449a77134469d438f85ce0e3a6b9c07b1ae515fe1028e1484af00fc12b4253807e094a2bdc57f0af542460749090aa53148c2db42558c1a452a039c25500e553ce25385aea6d74a04a79936aaa47548c3ec87d309e645544469528add30c6c0f78e24ada7132cb43517580ba472c06e9174ad8b09241365263891e498ab4ac7a10d461a842ea861eaceb035c91d564981c6054cb22c4932d51580667b80d7219134de4468d371115575601a829f00e51b2e2fb86caab8f0b8c34a5535853e54d2335c66b2651525e2428dad899659e2031d19d00c60c443618dad292d567eab980c8ab1712149c65545890a5b9aa8ed1552c8954369568694909b196c42693eeaa17111c81854ff895e1a32a68d3d5035a5712a2fc24925595106266945ea48349043f0541b8b7640c298dc04926354f6e3b4876f206142b60d290ad25d14ed60d496e4a6ef1ab42198794a6b3006c0108088a5e7008c00e8088a54f10ac16a5261a1a24984664c79f199149863cb8cb099931e946645215866e0f449e35209807a4d6423a51ed8846567a867c0d9219d43be0cb90ef013147860d693daa3af177cace51c78c2a03228d6c4f3276945fe0d188f2a2df0324076516d9ad619649115159837e482a89ec441041134de3fe90831a6d3e9602e9598920b1f44841930712093b3e0f785b29c6716f4b05888d23be44e490a4e31ac3a1f643eb915521524c6424f8fa49c5f064c96f4e2788b22a92712c05d2d8937e604e87d90fae455485492f30cf9378e07190cc9ba30484ae895a290870dec42182a69b171c8c2e88d8a9b7b136435c4131825e04c40674daf9dee063c7674da18cc617726c1d083264135ae23384b9264d355684c94ab09bd168e0688431019d16762d1859d096d351e0c9809e89db064404f413589da04d40814d418096534269fc1b1254d34f603d8ddc9a6700ec8e24d3188523406211875c99a315cc03d82050172334467f8d0119b600c4698917f0fbd34c667f807b040a02e46808cdb0996))) (q (ReplayFast.packedGroup 6 0x62c07c85cb0aa6027c3ea921f268e12e437586df20520de408e84f30ef6163a70fc07b1bd13796018803b19a936a68ed8e1a900336a46868615100212f41d083a32876019a6e7d4452e2e4fe26d4c07b2622341a6b1cd5900f534568ed8d149a330c1c68c4cf3843e033a66dd5f928752a7e07390be91ab358c46a9731153d23566b18a9f283a235432d8cdb19e618546e28da919be341c01a865b223e4ae48c387d90ed64554b808e2c9b5333546d48cfd0ed6367e01891869b1313442e581e5237d33ce66d8d63153e507446a8de91bae364cb9a96e699b7358c46a8a9f283a07dc67f8ab719b602e46834cdb9bba5cd4681971f19b530b606d80e1156f01546b94a9f953e358c6168d0d05b6358c55b8a9f185a3434072804506e20dbcafc80ae985b2a7c55b8d63185a5ca46cc4c2d9ac65cac2bf90290076235432d8c2d230d2ade54f88d51ac62adc6738d0d00625cac2bf865b230e40a4616c76b1c412ade55b8d6305b6358c1b8836f217e0d041674ab7953e23546b1837106de1b140fb8d2d19ce37742bf8d99099a014c32d85e90cf2234c84182db26420b3a54fc8d51ac61bbc36f955f153e2adc0fb8be100f6039c0fb82050ce61bac36f836d0ef630b46e08de51b1a1dacaf74c2d840a196c61685e91b1233546d49197090a455470f4c2d8082081433986df0dd61dec1b69295090a335466c8cf30ed60de46454ab7953e557c102867311aa358c37786df185a177c30b825119a255846678485006e2ada616cd632abe2a7c10288d51b3e373c9f788dd22aa22c444992b92b0630b46814dcf953e2354102865b1ac6367c2f48d031bca00ec8c3876b1b81367e102807b06da558405c8cfd05764afa54fd55f11aa081432d8d631b9e33fc6d48cd5153e33f4a4d8031230e177c3b495bd1b3d2a7e1d083a3153d373e46a82052ac64ae43ec915527de177cade820525721f648aa803b0cb6461c1d0839f072a0e8cab58e2d0ed6373aab5c2050cb61e2c8c29030aac7557c1d083a300ce200468355619a0633446c6555f80f64ac46b148d591aa380280ed01d235d538613f8842a92b0bdc26693249ac7358c6f454738d0e1e5c50b4749890a5292003c4c90cb6234c4418d7511ba20fc84182f7204242641959617082e001cb1f874928e51d0e264865b1aea420c17b902121320cacb0b8743082e58fca3954658ba2232c44385f2a7cb110c1954d6391aa081433986c69a47028c0794d1b8886111c6b14abd928a2a3e3cf894091ab1b0c35f88d5151e15fc6f48cfb1a4611b4b9a94951a364f9455e8cd49a37525455e8d1a9a471afc46a8a8f1bd233ec1d083a31a462a7cb9a4d2399f60dc41b78d2319b6200402896f12abd348e67d83a107464f9454f8d22a7cb0dc41b780532de2535a90dd56129ae346a693c2ef2ac92a3e2bf8cfb151e34347108ce71a5a00c48d780530fa2420c69391a90ed640a2693c37106de5bc405e4a8f9a0e0dc41b78cdf235e558c3e890831a4e5bc4ab248d58d7e15fc3618a8f008e0b04b6b85df06e20dbc6d896f11c1237143b5844311aa19fa547c6bf0d86486c6d8857f0dd61b7c1ca837106de470c9e3877b1bd20dbc1b6807b2526038c9f290311c5a2a3c3b78ac195760fc456053e59b8a110c547521b8d861afc1b8836f0cda0bb416a4af38fb236f48aa84f315e619fa894c41d024243a287bc48529b1401e029956a9dfb12142394c999932057460c4ecb895219c49944dbd807a44a423a4bf388d2119c25285950a152f9e3ae920097c31b1430b4bddaee61bdc5ea4bd7884a0cf422d4bd1884a0cfc22d4bcf878a1cd25e6cfbb2d3e3c025dbc04125e213dc9f24baf97a22f6c2b58bec972b19846de480b8eae426a404ced1031e3bf2367c12b03a6202c40488a310ae143c36783e4972703cc67b80ee94ff00e453f4b91884e10941eb4b4f85722d3a44dc8ff11f222d444d85f30da613ea5c5c0c9200d2e1e022915c80f303bc03c80d4820704d408184eb0a792d3e8f98ff6951b12942598694951312ec2404a7f834a4ba49e8811e94f71214484490f8462116a0f1c7430842078a1f2c41907c91cc6210964a879b1cc40bbd21b0b8902060408177079a430a434c9790059106e4b8802c881f12acb044177a20a05da1ebc05d019905deb2b83d72ed205dc48797672eda0f34bba94652de62e142078baf17ce2f3c5f28bd72ee6106a207cb852de6243cbb3976d02ee5da41eb965710d2103c5db8b872eca29ec5ee440facae05dc48797672eda2e1420788698df21c145e9440f81021164b2b83d72ed23b2c207842702ee243cbb3976d2eea5bcc87b83cd28ca2d3c5c28869045a29fc544841b151921a65e68bdd17be2f84382873111ee44cca708bdb0d362f643198bdd16d621a45f04b8797e62f7c20d8bee970b0f343878380969f2e145a78b83172a2e4c5c58b890e0a1e64b25841b122a2e4445188bf0a4e2e1a20dc79d08355dd60bb890f2ece5db40408a79045a1162bb9c6fb0e022fbabb6c22303695d9e76584272ed2020422c8223045a08c4b01804b298a02b2bb2c7a30f322fc2434c86911ee44ccb25490f9d96109c04083d72eca12d40bd822308b1106e398890f08355d9687b83d7231a580a0bbc1772de70204afac23108b147c6261868c82ef020422c81811d96109c87b83d7045a) (q (ReplayFast.packedGroup 6 0x44e433f902d0d0e1a146204b0196162d2c5fb810b16012c2e58c8b5116162c3c0858b5c96172c2c5aa810b16112c2e5858b5721e62d665af8c9b1b5d2c2e1fb90310f46042c58590f316212d466078c0918162d448798b45abe6304258cc8bd1196232442088f7163258a46074b198e0e09641bd83f729ce2d7257cc7950d4e4ddc5978af9183a2fec6068b5918360964ab74af995f22dbc617810b16312be65928af919822d146378bb117c52be657c8b4797d2042c5a34af984b22e34ab78af8971b1c7c20c8367024255bc5c6827d18c751b4a734b2598c632345d28b25176309f44764b2f98f22cbc0858bb0abdf1d6483b93770f2a42bc2af801b004200a48a780a70d1241d4acb80ed0c76022aad3c3c908a9443689a910cab3f00ecaba4cada88e32b2aa1c4bb08f534de2658d3709b9501e209827d077a501a846c7690b76550a6fdc6610d7e1aca6fbc5470a7e1ce484647f38b7e5862193cea9012237ec6fb829905823fa412b812300b205243f990e905e60c9c05f556ba22a21422fac441033a58922f8c5f10d9217d2ab1d48305ad126e396849aaa3b3d849ca80c8a66b16eca8e9334aac31b2c161555f83ca08daaa2c4cb2601550e8d49300a9ab32ec65e87a5194d4f06a8192b8a10b054c24985cf278208f4213814a83bf077cb424fad8d7e53520c5c18b03463dda2ecc4f30bb1379693d8fac9a8b026c84290988aaf155c6a1c18b034a3e122abc19703163d8c01c81a30302350c2ab8f75090a37948e28f169a87068c0c58d432cc23dd26a1c1810346062c0cb8f630aa6121425f85cf1a8635148608595111a1dd43bb9583240257247bd45579a86351496185550aae543e95e95bcaa0b49ec280920f29e153968a68b768d97155425686caa8df51bcbab545186f200fc9f7930b0239354e16f82491aa64622a0dc423084a470a9fcc3c907a209ca851c50b0c16428a9b1c68714254d6e25984a526c54c5e43990a910ea45540d3876f0aee4afe24f8676a5570934189965ea4df59b49374d8d85c6130c3338695009609246c69188a54703e42a784f7268a21b443990810fda42a4a8751cf8e9e473a94cc2870d36446a89bc419226e074c94ac80f10b5486e13e8325054915c643990c52152223ca288570a3af0ba48ae509f891e04de2e68136969f0ae45a792f304da0232716c6c3058e03a4955814a9c4313ccb334e1fa7de234c46e908311624264000809a9c370a7c9914e01abe209726f2d59f2059378626584852a85374e956869299db0fa41828cec9b83199c26184b69b470f4414482ca9b27183424685b48ff74b943fd92f09b1b09d41e58d638e2a0e026abc75321d5354e9ad82749a9703240784d1d8cce48d486c84c30c0e10aca4186949a3300dc98b95329a2b0b8cb2f4ca989a632a2681c567286533fe26182e30b4533f617b88d311ba45540038883107e224c810832b0f42572a67cc0e52d0133d6a5294d709b6536414d82a11116420c05d8cdb883a048494c4ca98b0615f42c58ca880c7134c0314cd98576462266ad703257115ee284857a99a3153ca824ccf809602b20f1c79903c533363ad817329c901e603c80f2993f1bec2708896991f1c0c1ff837a991315742d64c4f824a052261ac22915ab028c0df412d825a0202550c4c92d49222606d89168e8b13cc8eb414b8296018402f909e8297021c04482b5029515ce26584c91d9107de16788f11b6215cc6818dc103ee039c3a283791b1915ce4788363059e22246ee8db12e6a15ca444c2cf11e2370416788f11b6203843a283791a3236323a2c8d506da2ae2377c75f2b5d17662ef8dbc859f0b3c61a8db086e3177c978436f8cb6133444441f783ee36c2167cde91b6201ec05c82cf1a2a23c46d881f723b60b6c6d18c4f1ba50b3e6d882cf0c2a36c403d80b906c6333c1b7954519f90dbe6d88d19059f36c403d80b906c60b3c67a8ccf00a61214b5994d71a3a33f2167c07b0ce60d8c4788db10dde1bac36f837106de039c0fb82db0c2e0b3cab882ef0f02176424295452435176646a836f06da335466c85e919110d8e6d8837106de0d8c16d8cda86c723c437786df1b625cacb948617154215fc64f865b08c2507403488d506c62b54048827b0172120c03d8ccd1a5a366495c84cd0bd20b1c6de87d90fa222c432891551096186433e84e30bb21c043a2889710f6122a56acd0d19f236c2550c8f11b62235437586df06da34f46ee82050ce62a846818d53008a4a8c6e08d8d1bc21dbc3c08379191d2a864788ddd040a19cc6d88d3d01d2507446a86ef0dbe0db404b8cd12ac2185c56a8ab904b20b1c5504c9f9b62476c70048f19b622adc4784c2d89e6452a55bd2b11c3d23c66d888f11ac6200404b972b23b615fc70d8ab7185a355a5d7c36f06e6157cad348f19c3e2c346d88e1f100233fc478818b1a9523c66d888f11be236c44008cd10ae6379404f87d5243e1f644108cdf1b8a364c6a595bd01f20de42ef973891e320046688de51002081404f87d922aa0e841cf839507462ebc6a1876f2866476c4784baf8a9e1bac2b286df040a19cc3c0809f0fae42a446a836f06da4f6cad785770b72506c2798baf15c2323c64f83f11b53089c6584cff9c3e339c6a78cff268e20040188e0f1a8e1f648aa857f1c421e2c6d44cff99fe366467388010062) (ReplayFast.packedGroup 6 0x10548744337878658a2099c425066e116a040c08110821162040cacf044e2f2c0408b3b021659c4643412f866e368a040c97b0a72229c6438081025e04cc2d848a78a6632d429386bb2b1a446422c8cb7182a109421182c70e4a25ac45f8c6b192e30ec453827d076e57424bdc22d159d25ae090812b1676149c65b49698d1649fa4b2c0a301dd11762c5845c92b305bc9e5494d87a20d0c22a48ed8446423a229c3d10686114a465c5852201210665c8355159d203e247918a8dfb556404e46d384665602367d0dd0a211b360c7900a8d571c941c988a50a2106ae0c581aa8d4b057489b4689a4ea124ca9845efa81e03522d3c06d02510f3612c806d29c109160ae86aa83a704444b9417b822604344a5417792ca259c12c8978821f062c0878edc82db042c4bf41298e0e0964421410f83063b42035c22d211d005e1aa84292b4e10dcac084552c56442c89681f9046608b410d83b32bde05b43a685a7025205ec352801718ea2eb40858b2a802f1c8c0bb8b97176a2bc44b48b6712d60d9437e87a304fe4044399903111ee23fc087810506f244a441582a7065601ac41c8245002d05de0bb86cd163d05de0858c7d0dee1e8c2b681770e6905ee63d8b3102162eca094c5a702da0d5421495a7221644b4ac0822d043657bc22a83b3046658ac09487570e9a1d040fc878f0e4605ec36386730d0a1a242ca81d316e22d745f28ba915fa09fc12c85d10e0e210446385ee83a70f340e98c1919322d0c355c121226d0f361fd83f71921074e465815d181e042c58741298b4e0d54214910b2b4e11541cc816d0dce1d5c3aa86cf0e9a1d0436c912d2b0208b410d95ef076608ccb1584370d56074caf7817b03f216541e684d10d8e0c84342865309061b4c40788ed20623ff40948b090f462c42094d02902ba44dc7bd8f17119604a46aa48ed87f60fdc59348cba06240a42dd8f78901f2bac57b8aff15de09641fc88e88da70d9c39186d3101e2d6420c8121119643a447b873529ce1be45d148cb84fe0a1c5b1484182425742407c72317122d545d08287225223dca7346d38da623b4407810b1811203e0858b448da709fc143810b18490f3639181f9096e2fcc36386850da60f34407827f12ca042c4ce43cd92ae257c4a386f90f465d841e6480f901e47940858988901f048447695d117ba568a369c98f135225dc4aa827f11d91aae3ab86ad0d56232c8e045a786aa10a488595a708aa0e640b686e70eae1d54367912d2b0208b410d95ef0b4e1ab435588cb0da612da2d3c3550852569cb15910b225a5604119822d04361154af7839902da1b9c3ab87550d9e2cbc3a686c70d121b4c25b84d10642203c2d38b46901f30345928c2e8b4f169c818880f16821e8c5a4480f901e1e8c0858bea901f305c61e8c6d17622f62369c97b12b2042c4f546cf8d4e189a0e9c6890d8d05b61aa84292b4e442c8969581045a086caf78455076608ccb15843726ee1e5490586a7119605b45978af90bbe1a14879920d03a61b3c5a38c8c8d9f1b3c36983fb07f22e92369d031205a1da43d18f79182e05745ec46cf97d6307c6388bb11691169e1fb83f917d5074e61e8c2f18862c64585416d86aa10a4ad3910b225a5604116821b2bde4ddc3ca88cb08aa0ecc11981f92c561c8c0e9816d21e618ec3678bf9162a30e46158c27050e169a367c72304fe1a943678c9518f62cc4634806d06ca048420e93c88d9f09fc39186cf18e62c7c63e806d02421bdc87e87348d9f169c5958af10d9b1b4c59945a786ca539c47b810b22522e0a0b6c16d0b4e1a966038b5302162c122d3c27f0e461a642d38c9d18f62cc463488bd06ca048436645a78d32169c63b88bd0df2357a2d3c69906ca1a942d346cd883a4db22d3c27f0e461a645968b1d129a22f420e914f11a2169c429812b16511a961b2827f0e46539c47b88c9225222f4632416d8e462fe458a8c391856309c37e8365050e44a40b644df808644aa0e9c3550852569c885912d2b0208b410d95ef26ee1e5446586a70d3211541d982332c561ca446a84371602137c367868503a648048a793cf1015074eaf793770f2a232c0fc869916021a9416b86850d0e09fc34c802b229e169c42086cd03a51b3e21b83550852569cb15910b225a5604119822d08aa0ecc9bb8795043657bc35386991602137c46586ce8da71e8c201903083a7074c59146cf84fe106434c84cf085211541d981f92c56569c39488d51806463c8e08ca30b4e202c3bf88410d9a074c5908aef164e05741fd86ce83a710641b387230242214c1c988d1114e203c30e81d30da605742878b9e8d9b10641b3872315ea0484429839310322344481880f10b218740e986cd02ba0f8c1fc94e717dd2bd620c83670e462bd4095885307262064468880f10b218740e986cd02ba0f8c1fc8afe95eb2cfc57a871702262cf2420c27f0e4622f446895d1024204ac4208b209197029c344918e908322f446488f71196210412c870706f60fdca738afc89bf2c4c58b8b1b0bbe10641b3872309be2bac5b18121050e318a26fc3f720623ff419786530d7e20e48b48483205a40a489c889309be136c3d1920496272d945898c331696309258bcb19162e2c6e5b8810b16352c5e5858b6b162e30a45a5c28711d92c661fb83f916e643cc5b64b0ba0623ff43d1832f1072)))) (q (q (ReplayFast.packedGroup 6 0x129432386410d21267e1028ddc90ab21544d786871335215610c8105136626bc35f8ba913621e5c3d189b5135210a43ca85a50eb226144cf9103079226741fc885529cd2ea610c83d5172d2e964d783d114252e8e114894097431e943d38a4a973f25743d2894e972f12cc0158b89a78e2e2422a4b8d804a12ac068821b01a92e2621182d697070e648614b7193661e6c4da4b6f846624fa5b6c7290e9a48025b5c3b5191d276e4ed89ce96d32d8c4d94b6786824e6252eca5d14bd2d8e4d087a51361297652e87a514212d7e5038a270f4a28a25aeca6514c21e7c50942198d8a041425884ab04320e741d487270e522994530879d0f3e292450991a7043e115a5acc349127d2d5e25884a50a6614e42c74b55896612c41ea8d3108ad2d4e5318a610f4a284a5a8c0eb127d2d265a48a4884331b1425984a5043258da5a5c943045229325a4ca630f46298210cc46706462cec10c4b4593ce1e844f94b3b83ee34f210cc2190d5f12cc01582dd05a9086636284a508d21d4c88b87b483a329943cd8a62820b08647838467207600f435784b3094a041480895670faa43140e880df08e64fd482c41d188ce40ec0e893aa820b04147e08323168907460828fc1168a0864783846720760414357802b003e507413d848316760b1c0e88fed04da59320e8c1051f82086478384672076074482c81970d5e17a4a09905b168f1b0c4e341d184323c1c233903b007a04147e084ab094a382423584b31c1a2d1c933905529821f4c44687d7215240c40ce875f209e16f40e893d2968f1abc9ad4b45a0221abc082903108b22da25a1c3d102652d06a2a921104024cfa59dc01f004a502a399c16f03690a2e14586268d5f413c08282190d5e1ccc7a784cb08ce40ec78395670fa2420c0e49031033a381c7058b3b2022007c01286fd14f6120c9d582c7011256041a68333142626bca0389d8967f1c5413946af820a3f048278b3f020a40c40ce8b4120221164220896f206211040ce809d0fb245a40828219004a12ac357832a9683119ca0e8b43207602743ea90c5007a4eac23980df16812d0e01284ab066a0d340684b418bbe02743e9888d0fae42a425984a5168216f40e8937520b12d06082807b096611ac2558e0d20b24e4c82a4b3f84323c1a59dd03104320414191844108b203bc4974b3382262822598c71b07092ca6a128a08843308648088b29166212cc01582d10682271a598c21905b64042596c9bd07e226e2594c21916612c9e17794d6843304147e08105064611648188441125e2c9c10c896e964f028c4de47bd8b7a34da399c1051f8108660cc9030820b2c9c3de80d91652041439982191e9d1ef60828f068e674eac0718f068433041478382191652413c0828b2d1fda00dc2e9cde108e6112e2ef92f5294908668278219202204145948043165a0a7c3a443278056007c30393be8433041459380e71e0d04165948b27043202d408280e9275609ea091c01104b5041604b8219016a2c9c0768153020a025c10c80b5164e2ccc07641058432025c05a8b2701da01a48088b29007a007c0128fed25721f643ea8821243e43142e9848302a6022c14c82c9020a06041148215044e048c1c183270a8e1904225846f000a117e08889568897254c4f2898d14120de42254327964e08540c0846708d200a4279850b251e40c49398f8a824712cc25287390a8e13cc38b871328d2416434686bf2bd2416a082c097043202d459380ed209e2ca40a984cb1c1a3824034803d03f2041490086f50e722cec4a3897f078e1ccc48087bd0292048409193f0820b025c10c80b5164e03b482790111652132c7f6801f0ba6120c012815301160b2495c87d5218a487c3e890830fb245a403481f908ce117c23486d907062cec4a3896702220ee408294691b7a25cc1938b170a152cee0d190308ba7413c59485d304332ca401e8b27167608648088fed1e9e4ae406e87d90faa4eac75688210f9a54f414f87c52baa2cf6005811104b5086604b8b29164e119c10c4b3ba09e2ca404b8b2708ce2cec10cc0e901c24eac10c4b3b9652025c59395670fa6223459d8b3d01ba54749d5958320b52cf69c080ec967703247a74b33804a458258bc4b1162d2cc680884a5003e50e2597c1530926549a596c4a508ce3c1c756903b2526478482a8f8b16572c948184b2988ce40ea593c467164e2ca49d5903a965324c4594893b127e19143188649128224f4491965511ee2324ae74b29926218ec49f4b27964e124c4984b27803e00949aa4b25831a01049514b23807a54ac04d4b2192de27d41fd8a168fbb13443ee4b1f873644c258ec1c111851b7636e96d8963707749054b198b76586258bc4bf0eea450a58ad4ab2b050dce1b981010c2127761cc83812bbd25ee4ee819912f52c4eb488576962354249784b0f8aba1842585d07927e514f6393853c961351bc25d847c960b56ac83984f30bbe39fc2bb4b01a92a0bdc00090ba95fb0c648004af98092123cb9d4af7a272477c2dd87691b2e4c62142ce3b01be3a22140c28505021eda57ac74d24d92bc62c5934895df0f24575c33f278d2b3e0fb82cf11e2359a4f5c0072865277669a897b034e3b8a3c0c7530f01276e4ee87a513b525ee4bd819703363bda4bdcd351db503fe02f80fe92d7157c2688ece914f1bec39a48418242) (q (ReplayFast.packedGroup 6 0x267c0fc8389043212c425284030efe44142c887130ef61d043a98557043608b44be89ed13fe264c4ad83f70489155e01484b108060864252877f0b221c4c3bd875302fa0e2423386eb0dc244144cf801f236e42144be89ed13fe0fdc8148e970aae3bca201c389020a12c4252801f16921654b3889cd015a119c4be8a6313da100c81249cd820a0e245a49671133e08b460b49c789621c345f9499f896600ac4cf82d10712116419e893e933f11641c48b58930b00ac00f8711167d1eb62128f1e8be3256c08589ec87130e243408458871317c41c483d506962e5a2f8c4b3005617c41c4802b07aa12cc9e382d087131eb40828985171a0e2421289c913861e744cf86ad139926163d684b3005617c44c2499f8f3a1e8c4e690db139526163d6810517062614b5686ad124e27244e682330f3a270a4c2c7ad096659fa45ac4a5003e30423d6c34b04321b1c3d6877f116a086c00b90f0916b0d2c10c86c70f5a1dfc2e781050056007c0128029236e0bb4a0d89412c5a11543ce93f9101325143a690f28f5b0d2c10c810509661294015801f0d8e1eb41d484292216005c35695a7101202b40d6925e901312cc235802b003e11a4176959705ae182c87147ad88ce40dc11991991285135e233810f89ae173c0874681869612cc01585f1867e0b422f6cbd705a1135e6a1880887530ea426b8a4f0f2e293226bc79d0f4629aa1d4ca6714d21e645254389804a12ac1198cf2843317b410c84b300560e241e48b8887130e2430183a90d0a135c4cf8105096611ac015846905aa438c4e589c90f2e27321c4c3a9043217b45c1899f07120a6426b84b3094a1a545d4845911aa19cc015801f004a0b8c3408b8d05ae108c22a839d10a203b44a0892b1276539c12c88ff116a17c2340c3a90d7e11ac10c85ed1706189c4cf83890532194c241845911aa2fe42338425278e0c841cd839d0d020a7c3d68e3f00763a84672880c8f5b007c01280dd22e51a062338fda89af267c1d486bf11aa17b44c283890532086408284b309621294235846700560094255875f0d0e1a0c45f964f2dba363c7ee8fe10d0211645c18fdf0c4e16ec329848309ae224c44287ad0f0a0b449568425064225ac1199598933f0ea446a84b30056267c3438be305a9267e1d4872711aa267c39c9200933f17b410c8c0c875319cc233899f096612944e3868d0c060ea42f6872704324804606c3d5096612c4b158d0108a92c5e495891d0216247a1d4c4b3094a271c34686030bda08642348c0d18322c5c88b83a908a930663398467133d305e4f6895b021625f2606c5ed04320e741ca9201162f04145a484b1094a007c0148459225e08cc10f8179015a2c5c423897c938f30344e34c118166089c0574c0d8bda0864259802b181a0f545c44c0d843217b45c1838905321a2ca5a86730966129423584ab0c9e30343139489084a4f1cad3839507660f4c93389ed14a6119c23482590e0e17c444388f9182228d460ac7130a153046088873512b930361c482990d1652d42f682190966129423584ab08521d34ad38455072a0f4c9339349181727b44ad81111469301e4c585ab14152f962338c088bdb17b44c289bc917f00ac00f93508bdb302c60682e1079e2f944c28105142e28543d18a0d0dee0e241e2871f180e283c45f8b530ce60b3460789f514222f2c1b3827f0ba216844c585ed1416106445a812b10352f964c28105181a302c17083cf117e2d4c259802b05ae2f9483b4c0f88d61aa48374c0d930a4d8a605c98513c20e2414c8ba9130a0e242338c07141e302612c8fda980f26143428a1297f705747ba4bf988ce0864801463f940e2fac31f8b5297ef2fac5a9863f14492fae31d863916bd2fa65f48a6b0f4229325f4c7a70f36293a5dac7a70f52299a5d0cba114ce1ea452647f9803e00943fc4ba98056007c3038272951b49845d448c18f4226bca6f89b490ab14a451a4389930a0e22316d0e305a90e26316885513422a345d48a150ce6284c3418633141e284437c85d10bda230444388c911f21be439a83892b992a3642a93630c5b215433981050c5a2a345da8b530c7a18cc52e8985142a22fc5078a1717961bfc2e887a3131617b450688c10b4243745058b71825614424d6ca690f36299a4c2c219020a119c80186cf8886408a316c62d10aa19cc082846b134226cc5b48b710f4e41c44d789a9135a18e42d289ab130a168437f85d1134e17b409586cf118118b642a862d134212cc01582d105ae2fa434389ae97d304145b89077135e2f9635f940297c71c9c25984a508d612ac3a99267275918b6259846b005612ac98282d70c5a1c9c3238641176a4e4c3a993ac8c5b12cc01582d705a22154082862d117e41dca0186bf142522fe50a8a1928e6284a316c4b300560b44082862d117e29a4530879b0d0e299a45fc7a50f3e29ac3438a648c5b12cc01582d721b20414235846920ee438ca0186bf0c5a5cb438989ed14c228d43d48a4929ce16942d088f7132628fc86e88be97bb10d486d4bd9820a2e843d2879b0b4a29a25e5c105142e28543cb87a3143216945064bb58966129432386410d192ece5d88ffb088e3ea25d8c443088a3e7a5d6c9430f4a250242ac219096600ac42a83d1171118b625984a509561afc35b862d0d192a3625984a50d2618f45464ba98966) (ReplayFast.packedGroup 6 0x27245c68bb508ce0d1c6048b62868f12cc015834693730dec24385df113e074c1098105068a2e842c1871d048a2d4c10c846b08d21e943cf89f114d6438c50183f113710d1e1a38c1b05ad26e62338fd504b226cc4dc89ca913f0dec1a2821303a604142c2889f134f29244cfc7a914c1227e082834506f6074c10985850b16121c10c8467133e1ea44f789a704b2227c4e489b9868e0bb40d98bb2934f267425284671faa11141f88f951402531c83b499f91aa04144ce87290e9a480437a94df13ce292c4ea899f135209641928a82933f537c4ea88d50e521d3490086f5043218cc52382870c66291c1da873511ee232488d86991822270a4cec99d149e1e7c525499d8f521e84534489f93521ea44d8437b868a084c0e98219020a0dec2c2889f15ea25d432389a90f4226d24bac21915ea074c1098585068a0414488ca650f42292244fc37b0e12074c1098585090e0d1410c81050f861bac3bd47c38e121c9c233920115ea1d4c5a282591faa0fc44fd87a114090dee2438345020a1f0c4f883b50e0e2cfc4d9825914c618bc52f827f0ba217cc46387bf105e0dec22182a48f87121c1a2821303a604143e1889f0432121c0e98be513722e34495489f8dfe1e9c2b289ed1492148412c8583147e2dac51a84e1122221123e1c345020a1e9c10981d30f8627b45248583146a2266088853912b51f0e24386ff068a04143d382130aca074c10c8467206e1d84323899d13520d942c18521134a269c39284e109f6226444f87c30f7e178c5b54487868a084c0e98245043204144ba8487137a267c52b89e90f4e29142c1853908bf117c51849bd96a62da431e8a570f4a29524bac46b08ce161431f84d510fb29143d48a548c7f267c52287a115ea2962243c345042615940e98219020a121c52b89e90f4a1e9c3818a5314aa29142c18521146228f4270893b09f62e3444f96dd0f7e2daa243c1d3048a0864082899f16a6121c4e48b8d1281121e0828219068a267c0e987a51762272a1a2c24504320414235846712ea0d142ef8617133e1c4438c863f142a285c5a989e10f4640dc31e862929ce268450888f711fe09fc464887d0c425d2c243434592ea084c0e98245043204145078b4b068a285c2c28a0d180e26843198647142228543ce8a1929be273c5f1828713c2539c47b88c9223626f434c8c11868e1b1a603c245141e09140e98213068a285c2c58a090e0a161450689750aca2f8c4f08259180e307450a4c0788ce25d41228345142e074c1098585141a2f8c4f082591faa2d2c10c84b300561c243bd875313ea2cb416b8335249a0bb25f1c2450432041438a83cf0ef628543a6879d14310d1610c8467169640dc4ba821303a6091408286ff0ed61d844de8c11142a1c7c3cb87a3143228342c18a09068a26845f183c5139e09f47ea8dbf0bc609644f09603129e1cd447b88f92252327c6034c1b88661ab4865434592ea074c1228219068a24ba608c2450432119c5a59037020a1dac4ba8c110c8e2682608c4671faa0f3c12c89e092eb119c08282451822285c10c897498233044109856503a609142c2858b141a282460d8a12983b226ca734c1b848a283c38282510432041460d8a150f3a286444d874d29ce1dec38a89e0983700ac00f8647183359c41394c118426074c1228219020a30442c287110ef628343a68a190f3a284c31c8a1498230914606ca17043204142338975a33240da109c213048a25d44b18a1696970914509421392ea258c10981d3048a04145a98bf916962dbc2338bb297f30414533879f14d609145a984b300562fce16884b300564ddc3ac82d497c70cd4b034bb5804a12ac2d280ce976304141228b530432250c5c6c0a3069a0bb25a5cbb516952e265da8a4d16a62e345c4822912852e36223844516de3ff25c4c4671f522ec45b7c34d1285084e0e9896316b20f3c5ac8b3f13e208644cf8a5708ce26cc12c8fdf16de04142588467095614e452685270b7e3e5410985ae96df119c2348b6f17071c342854b6f92be044451c499f88d6119c4cf4b59939a00ac00f967104e62cfe3238a62939b18e4531499f8e16185a4b6c5d10be5258e10c877e871311ac23386170c825b1a0e9c245043204144b7838912c625fc0e987a70f4226044c1870929d1074e0e9896712c659c44bf41d392ee258c4bf838908ce11a44b68947133e2604384850b03a5267e1c4897584320414233976a92db258c29c897e92c70e24122896f043204141e087a50f521e7c4c08977130653a42d2871312c625cc2d091d512e90e26122896f020a12c42338025095600a41c4899f12fe1ea43cf8977130625f42c0872929be16943a688d512e603540bc8963240241dc38a896d12ce0fc47ba8f3b022207144a3891f045e3ea24cfc24512de0e2410c8105133e25dc3d08af51305267e122896f0712160429c8973128e59c408889668713041425884a50b2a26042cb87a50a5625fa122c389133e2dbc122455794c229943cb8a62848b0e240828245139a155c5ac8b3f149229942c5879914c52d661c48219020a119c3bf976b14c52cfe4cf8245139a088c1c49671181527361c4899f048a088c10c810516921dfc2c591051815155e4cf821915ea12941228227042e041425884670aae146c2c7976b1285155e25884ab0b5d100e3ce8a60848b))) (q (q (ReplayFast.packedGroup 6 0x27245d1894103ab0d344b2407997b2041421b87a5096600ac1ee874707ea17c45cf8079077a0ed45b489ef2d2e0b5203cc1050ec22e841b38437042618fc4ca841516a601e42d08a410256272419a83e310b220640ea84471ff901e65d08225086e2d4c25580788ec32e841128213086e2d4c25586ad00f325044e4834d014601e22f8c3f50e8e0d9c21b81050f4a2e84109863f17b2265420a8b53077e07fc09085f110320cee0ea86a70d5a297414389da83ab09e40828b5308d6189c52e828704fe276c5b4843306760c8405a81d5252a0f8a31fc7250b4229022f8c1050f4a2f644ca83f5082a216487044d78a72022a200c0ad020a1c74517863904cf11bc522421994a611bc51a41d383a659c408287a5086e02b45d0821904ce28dc0868b9f22921c6452a846f0a6e2d7a133c46708d2091638d850a843304142e48ba083a7060408287a70432074c0bd853913ce044c51742198f4a10dc5d089ef0216044c5cf852d146d05ee0bd89e50216254a0e9c52b138d02b6082824503a602b420084d7043213ec2f8852b04cd17c608282190be2074c26b879b13e218fc085895e8c7f02b408284010432091429c84fa8be3074c05684d7048a27840858113129e14cc50444fb97d2286450b87991419086626b8401015a1c9c0e98181048a086408284b309621294015801f0e12258c3b085910be214cc27d92010ea6210c323863904e60b5c422863f0f862302422c9e10216253a421c911142513ee46a891109f51d862e489628be3258c26b80ad03a6060425884a50b22279c299810b12a9100612285f1080230322f8c0ad03a6060410c84b1094a1c243a68b6d0ef20db446a85c90b2214cc2f84401815a074c0c082190962129423387610a66165c20081d309ae02b43b0853313e21efe0898a388ec31d840e98181015a1efc10c84670803100481b47bf896212942ca852b0b2d10060e9840108ce409a3b0c1d309ae257c08589f08e3b298c3d38a4889af59c4056437b8e2a2db2087c99d24b902b60e98181048a041408780ad142a285c3cb87a314322834134907703a6060412280ad020a043c50b8a150f4628343cb8a1904d2086423390370ed21d843b5837b07e72f2c4c5437b93ea060425884a508ce05741f28f7f10b6165c40281ab03f60d16296894e815b08640828245021e2d4c0e9818109661294015801f1742084c1348345016602b41a686c70d5a497a1a2c1d3030204140878ba10426135c134c4b1005216940bc4213935a1e943cf8a6a821f074c0c08219020a12c4233802904260dec1b68715068a05f45b682690f3e26745028a65021e0db438a8b6d03021294233801f016602b41a683f3176608744cc426986da1c545b681d30302091410c8105094a007c50c879d141a1c74059974513421dfc1c283c50aca160412882691412283c45386fb11351c76122810506da1c545b68a190f3a283401481d3030212c410c834502fa135a381c22f125d121e394874d11aa48021bdc1d3048a119c234837b13c2121c0898c151411121e082824503a613ec2438a190f3a28342c08b3289f7235450944878e9a1ca4900871316650dee082846b08ce11a43d4879f06f61c4c2858581133a2924394874d11aa41e21bdc96303a6060425884a50b22060425884670052099c2d2817920ee0dec1f989df022627e21f9c3f317f50dee4c481131319099e51d811313e5084e0e98245020a285413389630b0228dc109810503a6091450a82670b0228dcb218347821a25721a2c7152299099e4ce8a4b0e521d344cf88d524021c4c38a8a370427044c4f741d3848a086408284b3094a119c01581d304260d141a3837b04ce13ec2c2858b133a1ca43a687031496267c46a94df2402261415d84868e07041410c824503a6084c1a2834706f6099c27d8585133a1d342c582510aca0f043d48a49145e1bec879887d11361cd227dc25108ce00ac00f8b53174240dc2c184fb16d209ccb6383bd17d618a452e827f0e061e9451c89f10df646e422188e88e072d4c4f78a3714ce1c043b5884300d201b45cf8941044a0d3469144fb96a618f43198a5d09f6231c44387bf11f21c0c4f78b6b14cd1c0e3d294e713e113ee27d87a51472295c2e886fb0be513ee52a8a670dfe25b2243cbb3298e497a133c4fb043204141bd81d304260d14243834704ce1c0c5fc44fb843204141bd824503a6084c1a28487068e13ec13489cb0e071e944e444fb96a600ac00f82711742119c2e78bb3069a2eb21bdc3470056007c1bd84fb0c72306227dc3450426074c10c810509f6161457a891089f70dec1a38251068a084c12281050056007cb38827316b218ac5ab8a5b13da256c4d78bf704fe0ed41ff870300da210a1bdc345020a12cc235802b08d2191c4ba81d106f64984387862c86f70414323834512ea19041a38251042615940e98b590f4e27b45248a530e0e2dac2c18521108a28d451f889d09c213ea1a3c347079e0d1c1a2821303a6091410c8105096600ac1bd87a50f3e121c5a98b8917e629aa243c48702090dee1a383450426074c10c810506f6121e2c2871521f626721bdc1050432119c1228b53068a2e840e984b3005625041148b8d17660d041684347868a084c0e98245043204142358469090e177c1bd889f16a62e842c1871d1372299c4f789ad21c6) (ReplayFast.packedGroup 6 0x1bfc1038a190c5e284425884a50b1e06bc299852f20ee253c3238a0713ea0ee44d083f9079908ae03c82ab04560aac03c816d0a561c0c4b78a09075304344a742ab8b9a0aaa19dc33b1296259c08689e4867705ec4b98111128d0aae25884ab055610a421385b285570aac0b683d508a90cc6233846917050aae19d82070d022994227816d07aa007c012802906621e541d482ab21c90ea625884ab068b0784a75433189662d1c198976306770414103868114ca05b405684b10056007c01284ab005241dc21783091f5e077485a9287273205e41a483430446021419d863514490cee8d2902d20521da410fc4851d4d05b6082816d0f4601e410f85cd141908ae114892e835700a4258817f00f2262c4fa8747020a1e8c506896f16420f940ae885910b620140d5856f14120d1420c8367040e01e450c810516a6048419d9550843f04140b687a3040e00ac00f80250052087c1d48b492c5a005c4e1421f820a1e8c115818103f212c4014821f046608c40bc8921128a24741fd907712590fee090874707f508ae209822b0466247a209c02b003e00940148977044e58b2152c4232b4d05b61038079142a29a4214816d0792115403c8a15020a104c28b8b4882db01e450a816d09f6104c4bf89ef00f228540828b490462117a0b6c079142a27bc152816d12b913ee1138940854b01e450a820714d210a4917416d9282089c0b6420780f204143c282070752155c1528797142a13ec28bc233128113ee08287970826116222fc10b12b9104e1aa894088030f24211845687f70fec35243e3821a2602154c981147204344af42a5840e01e450b81050f0a0ea44e586d312850896119845a840f59c40828207044a14ac51a889913d9089653187991491081e3228639040e295c3c280ad096212ac514846f1472089415242078c7204143cc8207148a59c429c863913d214ac22f42078c8a04143cc8785096212ac1038213044a28bc152c51b0b590896b3885390a5627941128259054908962958639044a0a9632389a4844b254c015801f004a0a64036827301163a0a109ca1f0a56286a103c20707aa02b4237862f0c8e288c4d1967113c609641db827f020a1e64056846f143e084c4178111054a254419195f48427234494c8aeb13a1081e3c28079015a041427d852b1426282431c8535141e07462378a0680f302b4082843700f21e143cd84fb0426074429a852b0c7228a40eaca3908de295a03cc07914d604140ea843714ce0f041038a570df20aa46af8224855301e4535810503aa2e8421b8a670782081c52b82a916be147c52186f90e3e16942178997140610541b3812b109204145a983930c922da2154ca67015a11bc51c962911ee43742d2899716e2145c521422596a61a6435686a713b62974143911a840f081c082843703aa01e45358b531742299c1e0822516d20e4c9bb85a50eb216844cb8a03148610541b3812b0d55081e082843703aa01e45a9862914ba299c1e08207044a2da41c98b5f015a276c19289cb08020aa4209869907c5104e4178903104a232430e86c90e6910062428943069a40221f1c68516de1b1a1c9cb5304fe09f452e8c0f13b50896082863d16a5081e0ea8105086e18ec5a941d580f2273403c80ad020a295c0ea82070e39075603c8a57015a075452682078a6a28a4237852b1471075603c8a6b0c5e297c52b80ad08d611a43238645136628a42378a390a661c344af90e3040e280c13f872308220d9c299895f077e01b428d8a43024a439c62741d38e1a4e9a03cc10508d61e9c0e9807903aa08945f4871d20e24ddc31c8a470db21d64522864713f626a41fa83bd04fe191450f84010a6625540368129274e279a112c1d503a601e4056852b0726089429a8c0f089214849bb85a50e821d6429c864708260f8c20a863f134a28cc4a98a2d0c5627e231fc46f135629444ab8a3d13fa18ae1de827f0a1f04941b386aa8827268c50d8a2112a228744fb8a23077a09fc38081250e4a13841b384112b2108961c980ad043208921c9c10508d611a4320870b0c5614e431c81d1146a26bc4ad8a5b0a42438c1de872304fe28fc4ff84e1024a0d9c2088393114a143a0eac1d300f2041405681d5082614ac2d281d10a6a18e422444d79b16288a224ca2b14b211bc51d4413820a1e9c38e89d50c8e041438e89a9077a09f4192862f0c7219145238a45143e100429995cd12aa2344417965283ab074c03c81050f4e075438e89d5131e191c4d48325020a1c745f4846b08d218bc3228a47143e1c8c20085330e1a2554871812100da27ec1b3940683ab074c0ea8079020a11ac23481d113b2264c2958521082628d451f872509ae294c320870b135e14e487183bd04fa0c944ad89ff03fe0d9c1fa88410891135e056846f044b14d451241d583a601e4056802b003e0094014853503aa25c431c886908de14ac4b941d583a601e429a80250956035411281d50c8e135a0eac9bf03aa24c226bc52b015a135c49a846f0c7224ea26bc535015a135c1a685f18c7214ac4e2846f1381135e00f802509ae03c21f1c99108de2632112c229125208a449081d300f214d4112822903f224c448e81210c8e248c036827d064a1fda0a4c7f502910cd65118633134501e608287a5086e0094255897f16a62e841098bd900f228043ac937701aa)) (q (ReplayFast.packedGroup 6 0x2b4082893b089211bc3cf8a268d5b168411846ab890e0414547893f101204ca34bc37b09e624fc11886a50a851a064a8846f12ad0dee11885350a6e04cc1bd86810e2224ea340c487127e0414340879f0c762952340c93f11aa04cc5b6863b14b118a6388871513d10dee49f823102660dec0898111128e232c4a4437b8bbe24fc11881330056007c1bd89ef12ba1c54086897f1196358c1c283cb04e10dee24381050f3e0dec08284870f3e18a21bdc93f11aa04cc4a5837b12c118a61188133021a251448f892b0e9a1614875436d86da1c54379445f8e9a4eb220bc7a9020908c611881048823105c2088a0486a3256416a42318462117c49783511271145e4d38a1288bf04cc384845f1271121e118892e88bf08c449781330f4224fc243894486a31ea44a0434b81923bea118c133046224d4389834b003e00ac012802906a21604b16845f072e2e5a22fc133046224d4389834b020a11541ca83d516da25043ce894486a3119c234850a86970c8c09980ad059e145c3898b6d128a18a449f8351069604cc28b8105003e117c015879d128214cc34b964f162d18a631489388807100c524463f8e122db2314c231126a04cc310c46708d215be2c08c148a2f08c449a445f846204cc49a84258e260f121e9c71316d90f1623384690b16142a118c63f026608c4209893f0d3204cc3a6872908d611a446a86a70de624f438887090e2a24ec4a0892b117a3694a734231928a24fc2798681127218fc099846b08ce1a944a083c5084a1c4434186170c7618a41288931127a117c13f88f711fe232441582a700da188448e869b07a608c45e88928884b13cc3408939015a24ec11584251252145c94c86311279145e27986a51282232447b8517124e24741a595f4884b0cfc2128aef0ade24ac088891c8d4b02b431c853504551a0605681050f3a250449f86390c8a08aa31fc4f3124624fc31e80ad0c9208aa31ac56709410f1e064903e851711ac14543bf878e0efc50a462b885648d230ec5e9201901e603c8081142d081e040820714d50f962aa83e48bb700fc83d43898e160e222d3c2df1a390ef61de921a8b070f14b28456f87a6243a2abc7291015154601c92f88a471e643984517878e229a286c2172c7913ee1ea88ea88bf1bec5e74427897652c218ec31d21a510661678b3a882710a486d40818ebe0202200c01d270d0fee018890487e7000468b43e58dd245421d4c03926250e4e01c8550868757ac2ed42ab83362a52133c0332d3907ee26496e0835700ec477405583f201520b6c2d9224505760d08dba8267250c040c1ab020a02040998b4905560d54015801f004a00a44a087a32c5904ce1338133035605b41038a6508520d0c4f6840129c627fc4be82690a6e256c0ae85a5132505760fd815d1ec50d0e09983430a6e256a1a1c13302222152198c4b300560f32099c2ab0102099c19881ab02da129400f802509560e4c4d883d1069e04cc1a180d1015e0b1c5a843938102099c198820714ca06ac259802b05320e4c1d483cd86920b421d4c08112810e4e2358c80866306ac103826714ca10a40b680790dee2894155832308ae11ac1e98ba512b653d413e827f13b241c452d426784ce0aae0d5816d08b1099e34081aa8103020429581ab07aa1c9c0b68207015a2d5422b839f08524804385853508910916b6e899a845724ec498846f1269074e1338a2e810306ac1ea816d040e02041158a64810306ac0b6820703a6091415580810a7614bc4b0811114750aae1ea88eb06aa1914498424583560f5412286450c72235439381ab02da081c05684b3096211244f9870d08022f9a122c1ab02da08aa0e9c48303560f540b68639040e02b40e98533089208ae214845683a706ac0b688d50e4e074c24188d50e4e11ac36c870d1bed074e5aa920083a309f413f89d68357081c03c80ad08d611a450c81ab13c2074450986390c5e104c5078a11129e0ee40e9846f14121c34871864713ea26841fc827f0b4d074e03c81d103a612c42528a070a5e163c19841d383a201e40d589e100f214ac50485390222253a0e8c079020a28543d18a0d035627841038a190b421694505898b00f228545b888a51202539a0d5c20700f22864394810508d611a41b681d1142a1bdc3d18a0d03a625bc115920121c61d044fa8b21048a282c2d2898b03560f9409581fb10b2253c451852d0a1a2822122c46908d6081c03c8a190456438c0e88a150dee04143d18a0d03a625bc2d58523131606ac0fd894e845701e40e88a150dee04143d18a0d03a625bc056871b0e322824507846f16be14dc1d441d380f204141038a19045628240e98b5f0a3e282c2d2898b025601e450a810516a61924ad48b6883a701e411581d3141108ae23384690b0609120e9c079040e2864056846b08d211bc507871921c627d40e99149129d074e0828b530c7a2da41c98079142a0f1438f8dd107e5074603c8a13015a18e432281d303a2283a0b6c079096212940b682ab045628345098413129e0f344b785950ada191c32287f91342281c0368ea6879b01e4155816d142618e450780ad079a074c1fd41d183a228221e6c07902da0aac4f083cd0661104e31c8a0f015a14cc504846f0a76281a198ca130c72283c056833107f728242378645140d0f3603c82ab02da08ac5098639141e) (ReplayFast.packedGroup 6 0x1c9c3be877f0dd60c9c0dc81eb03e20ec413c8335129e282408889e0866b10444d789ff147e256c1e1850e8457041408581332b020cd4115868b0c721dfc57a858510850cd6082852b15e2162c3a69101108508ae099958102161c240828213165208ac5b6834f11960ff2115cd1b059d075608582130a66075411583350d161a1c10c43358266081c03c834909f508ae0ea810b0966129411587090e161a52115c37b03aa042c25984a50a72149c19a822b096212ac5b685ac86f707540858533020a01e4384853915222db41a7863910850756085853300520e9422481d508ae0dea0eac10b0a660204393821308d611a41158b850de60e2438481d488af042c393821300f20d9c1b6838904311126393813308d611a40518b9306460d2416780790e121bca1d2c10b0a66020410981330dd61b641bd8b6d00f2075427d8b8506920e221bdc10b0a7214cc0828133040e590c1a7863907125604421434f820a084c099844903a61e8410c9595165100a6082802911aa0b3c1158d73088e284a0bec843025714ac1fe402982160dec3848b6d0b0204ac09984b308d612ac01483d508b22f5c1aa834f2b02115c35c8389074a5a2a014c37b02161c245b68105025613841bd8581005212c408587270e1211ac23486f30ea605f40958133096600ac00f80250c8e18e42d094e5069a352c363808b222a0b5c18c942c8b4300ac00f82731fae3eac7bb818302ed1606085837b0e1204ac393846b0056007c234816b0de6100c2c087530c8e1a0c343827316ee09147eb416b8ce6041425882cf045608146b9816b1a9e111c4b7818720511606082810b06f61c240958b6d0806138642185390a5605ec4be44038e4e1c2423584690de61d4c357845886f7042c103807908520f5422b4327826612cc25283cf151a0c9c9a780f2867b1e8422443358d2a18e4349412bace2042a089d2712051042e0858133020a04ac5ae828b0466044c1a784588227042c0958113020a0a2c0998b5d046612cc2558459067a5004adc834284570e541cf83348257044c08582070d061dfc2e4812a844b260c4bf879f12dd04ae08581050456043a089c10b022604ac1124113821604cc25984ab080608cc1bd865702262d0c35c44d782660414aca828a8807042c115c10504560a2e2018a64845704cc25884ab06aa116410d85b2844b043c082412b825618841124129876e04a2112c10b040d04ae10983fd02161124115813302562ca41aa81050f3a08c40e9412b8f3e0412089c65705161932085c4e10226042c0958657026601e426b8429069e08922b7d7331bd11386085812b06a5135e03c83d10cad105e75484852095103e93a86568257119c234812b0ade044c08583fd8432084a095c12b086e042c1ddc517020904ae394874d06da042c1dd812b13d90db6235846906d90eee0858a608257044c085821302560f4c10c412b87760b3c19186df073e0e54085810508aa04aa089c10b0226121c1ca839f059e0c8c1fe845514250ff6089810b086e121c16781050a2e111c2e68d728257119c23485170b4a16844c58a0b0256228450485810a1501fe03f9604878341c416843ab86720b421a9cb490209044e0408a630217044c040813306aa10a4035835312be0eac4f8810b225a26021d5c133002e0d54259802b054a0b521a9c1330226005c143c4b30056537c168411391aa084c099840f00f2537c5b683d3090e1bd41158b290782044c51889d313820d3434386c70d321a9c51982871abe446a089c21307fa1c54099846f0c5223a408882510d0208bc0898417119609141a983aa87fb1c54270846f13ca0ff426b89c089c318a41fe89c509af232c20b441ba8d2431c8bb441792e611bc4bc440f91aa103c2438078881f103c10988d5141e11bc20b8a08881f2354109840f083604145d084878e222db220dc8d5148a11bc517841787a601e2207c8d5020a2e843d48b6d0e261c44115436791aa106a109ca2511aa0d9c109840f082e106e31f8078882f084c1b38a07143e105c513440f940e287c51587a102090d9e109813306ce0cc4207842900d6289446a8b6d0e261c242a3440f86620d9c1098a1f08d611a45158a2511aa04143ce8a270e4e191c1ea86390e1218bc3798753220a27dc51089a30056007c4f1827304b2288c51581330056007c0128029225a4f1c20d89d1081e0fdc34d8fd888b702cc5c94331866204ca1e6c33d07990cc619e83310265084e1098a2486cf02045144335859e0c8c22d4213866a084c5138133020a0204514848706ce26fc34386c70ca61a9c515879f0da6281a1b3c4d70265084e4d181330b7218e429082131442287438284e106ce135e1a689be86cf020451483670d0e26fa1b3c08114521c9c46a846b08d21c24379875313ee0d9c3a0863914421b1c34c862f09ad0dee1bd8132866b0cd43238a26866b04cc1a980811452121c51083350462281a19ac6f9010228a40828299066a04cc1a983c10f3e1cd451588f729be23244e8828722361a644df86870d8d121e09988d50e2204145b68a2b0f3e281c1bdc355046308cc22c422b86f628da099c93f04621a5c1158935127e2354099871316da121c55e81048d2f14ac352437b944e11bc52a422b89e602b41bd82310d2e14e4355822a8d2f0dec11886970a421ab435584f3090e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56f47d8422b899229ea112c0310bbe181477e8fb084333eec109caa11f81081e0758a7883ab133c76041d18cce0b5a0c2c36906d61eca0bec71b07960e0a0bdd21f2d6d05ae38b84e68283153c47a413385a604ae1f69328824b576424b9524823f13ccaeb4119a01212147474003823e000c08c410fa94607ea085c0172b9210ba082c017051e0a5401640ad802e10cc14640838072062c04f40818122340ca97407980f206147b940799db23d8a035c061052d00aea0e90028053196c67e8678803f1cb429e4017815a007c00b8078804b00dc87b40178102005c00f802514ce14bc00f817c804b007c00b872f0216009432485311366257c31d8a57066e23dc46486312b9e297a012c72f004a005c29585290215005e09983310462005a012c01f06a5005e012801f002e0d4a012c025003e04cc259802b079a020451c8429026613ec035822707c6257a00bc0250266005c040801f13950096103801f80520094041801f024a041200fc01f0266089c1988458803f043c0958083004a00a409984b1094a007c082828b1086560429780b30b2225ec4be410f805219140a0812b0106009409984a5003e0414087958106aa116a0a0c1410256020c012810509ae043a0a0c0290c8a04ac0418025028204140b5840310850506041802505160412095c083004a00a425884ab0b660414099821b024b210c322810e810704ac6b18105025600a429a80830e2a009409984a507922d74465834d0d0e0e148c88212810700a4012812b0282049429b8529220a14d40828225010605ec3cf834682f704344b04125825600a429b8529220a253c5048535077e147c5058125220a228450a4141804a04140148585026608a429a812b0e2a0f1425884ab0a3e16dc286808316ba1dfc29b84930c9218c436288bf01e2442406183b3136e3ff40bd81d11f42111450a894f14161bec87c8141114105ee4da89b10f3e2682095c029004a04cc25884ab0256147c0bd85b7096600ac1a8417b8b0a30d2095c0290a6e14a419d4083947628dc3cf8a08804b05ec012812b0e521d341b680290266129400f81d50106086419180c922de03c4059822108ba302a10cc01f004a1ca43a6836d005600a40ea864304ea04cc041812b094a08ac0648ffd22de03c4b3680b3035a22d4a418218845704cc259802b0755086659689ba8427124c8b741d5804a1ca43a6836d02565b1c0ea817b096611ac0158af50782193a0eac46b08ce13520bdc025050d05de1aa912c804b04ac394874d06da00a409984b309621294015802511aa192431d94df069a0f4c0bd877f02ee16420bdc133003e028cacb402582562bd40958029026600940bd80830e521d341b68133096611ac015801f0ef61dfc38987110c9e565c83880a305ae5dc4134907682f704ac01280c90266352c07680a302f6086c2098ca30efd05ee01481330256352c08287290e9a0db428b897d0a5208bc0bd4025825600a4249877f020a04cc1a4851709560ccc01285a501aa173c16d80ea82ef09a492f412b894a04ac19186c5059e121c3da412b805204ac324864b03aa084c29b817684271ca43a6836d18150756014812b0c9212cc25286430d2204cc0418673090613cc1e9953d072a0e841028d0d05d60b2a095c12b0ce60f4c0e9c2051bd104ae01484b1095604ac29d85250a6e05dc35f8bdd0b5d05de09981050a2e10a4035412b896611ac01584690256180c345862c825704ac394874d06da19cc25984a508d612ac12281d3040a499c0bb41d38e521d341b6812b048a1a1c259846b0956074c9c98395073e0b3c082902908aa0de422189e083a71ca43a6836d048a05de0e9817b02ed074e3438133014630d40df822708be0eea095c7290e9a0db45d486730052120c3af81330966129423584ab0256499c08281d31fde3f3c81484f7034e110c4b9912d1411074e7f384f7268a16ec2b8412b840a3662014c1d50052173408587090e4e0864900821302564eac014810b042604cc25884ab191216cc28d821b108618e40e9412b8216007c012822b0116191c32082790256042a13cc10b003e0094115808b0c8e12cc25586370d6604cc01480e901ba1c24393821924021d4c0158469056a041442196ad1ac108ae0a98028843300a4085821302660b3c2b780dd02a60c8c46a83a1073e12cc00f80250956022c31b86b30fb507560ea810b02fa1c24014872704261d345b6836d0ade054c46a8c1683ab042c0be87090052084c099801f004a089c1108229020a075432086390116210c2b78b6c83ab00a40998229042a0884085817d0e12084c258801f004a12ac0ea808b0ade2db42d941d383a60cf459441d58216084c25884ab0c8e16bc28d821882fb01e425880290266089c25282330b2a08b4085846708d202040be870f0a160204154417d9302042c4f889c70f7d00a60858133010200a4103807909f60d5453140298052042c09984b3005608ac0be83d50bd905f6014822b02161c2425984a503aa05f43a683670d22115c2c5877882fb042c08281d502fa191c317827882fb05f4085427983aa00a411582130216194413c85f1069d09e6212802883ab00a411581d5020a042c00f80250c8218e40458327108614ac13c43278e122db45488af484f31cfc08288430a4212c42558105108616142db89590e12) (q (ReplayFast.packedGroup 6 0x198425f82c3064e1b2c36d86232aaa17721d5d4211c490d9e3c986bc852f199c9b2417782ee0a5c2608063287639ca14bc177052e44941b34297802e05dc26083c1079a0d9c7d88fa107763efa0bbc177077e4c241df836707560dac14b43ab9f420f341d543d5a0ee1b0c76041f183e233b21e9d71d2b050efe1e683bf06cd0f361b38045270e05de031817701ca39ca1e2c5df19b10d565508e7c82ef05dc7d042cb85ee535a0bbc2cb06aa03c4892801705960f147d882cb06aa03c40228fbf07760b8cb0a817687770d547908d691f7a33f432d802922ee177c1dd8f9682ef0d5407882cb1e423efc17b804505c64f5c2d38fab1f2e0de41e684830b920f4c62881771f82110c62643d3870a0f3cb0185050a8d0f36ac1889322d24f947e043cba4ea55aa1e2c4c1078319b499343bb8582462200ac015093a4caa1cac48f1611084e4468212867b13dc23091df10de12842bb92f10cb25212165cfa105960d54078833d07560efc1b5c017097a4f8a19ec2cb06d60cf21bdc379070a314219ec35501e24dfc1aa80f1008a0cf47dd8fbf1f623eac9eb938103023e5c27b804106f2084c446888b00ee420c08e800921310cf61aa8f2085970d5407883bb072a0a5e1bd82971ec60cf40ca854f00f61244165876f16090a5e6bd8296872b0d540788395077f3eec7d88fbd06aa3c8426583c11f2e17a41df43c186aa3c8426582c12312177c1dfd3351f810eee1ca8fa107570d546b48fbf1f563eec7de8f21074b33f4a31439586aa0dec078438f8a9e0e26808838395421db42dd95f686f701140dc93d686db5d6c16a43558c2a0d521b5c01709864faa1aac36706d644941aa836b06ce3e94b40436b86d619cc0648fb086d70d54031836b009a42fc9c382df1cf23e7402e902d009a12f42489127010e022431e8563066d0dae1b38cff19ee3ed21b3c0631ce50d5603180d71ce50d4e2ef92ba8183005c02590d9246a09246c680c701823704016875b09de18421a8c31109a6034c8ce80230d8607bc1f7434f915a487c001434d880234521a3c6671ba50cf603d8d652e990cee3958e34866b136c039c035111a222c447886f0f9a11cc0398470859735f4ba642a3a84217ba10cc4c305d24d3c15d838f0c0e199410c42698c0a4aea10cd0eb04dd06ae27b912a80c7005c0d5826904323e5c6b7806900f61b0c0318edf05963ec41518fbd25721f648aa83351f7612e4ade85df0c1217e493d86790cb212dc26980eb1f560e1419bc37915710cd60318edf04323e5c1518fbd25721f4c44682a91f810cc60d4928285531da42dd91cd09b90a8e1658fb100c63b7c0d582a9054622ca165c0631dbe06ac13486c304323e5c6b7807b090a237c13d8fbd2e4e188c19382cb1f750c9e00b866109a612fcab093928597018cac58ede851f005c026866b097a0c44269828e80c7018c7d881ab1ade0a5e03d974c850f014c265803519e9018e0318fbd03561a64134832304323e5c6b68d69090a17a4853886d2106185479084cb00a6346480380bb017a0a6c1508cda80c706ac13486c304323e5c01a8d6f00f6130c33082e90d22018c21385df1e423ec42658225890a515a0d5c2191f2e3efc1438edf035612147d892b9044a1f4c44682132b7a3eea143cfbf050e120c2428fb120e65974a4085df1f763ef4117974a850f3efc10c8f97052e3ef4b598fb128fe0a1a14bc26909861b14a408fb104d21dc410c8f97006a0a56afe945684d308647cb80351ade01ec13484851f620a5476f92b90fb21f5c8aa90a9052e3efc1548fbd048a3eec25c95bd0a06177c30485f92b6e19fc93d94bf26010aa635f86050cc24ff461195bd09e61d7c7dd81a50aee1524bab4297852a3b7c7d082191f2e4ae43e8908100d203cc13484851f620a7cb468225217a3c84ade82ef1f76134406981c103de4cfc7b1429584d212147d88d6f00f60a54ba68fbe852b01ec13484851f6212f46b7804d265208647cb8fa1053e19c49918f2104f31344a35426984323e5c7d0829f006a01a41348fbd0f9e3ec4a528f21052a3b7c079939d217a09e44064295802e3ef46b7807b097a51fc14384d3063619b4147c4b7051b12f4026848d265241cc3ab9400850f1dc47df96b509b509a610c8f971f420a7c0348269050e3b7c079939d00a2014c9e18f20850f09a41438fa08517005cae4428784323e5c14f8035294a3c84171801709860b0c2698d6f00f64d847d6874f0ab6445a134c2191f2e3e8401a8771101a3b7c7df82191f2e1dc414f94811f62560c26f888d111e01dc40e87cd2baa01d47d58379021a0fca10cc28b04d23ec424282871dbe037c7de82e705762a7430386c504f6421c10c8fbf062252241ac842921610a2e1438edf04d23ec4242803705160324146428b84d23ec424282871dbe559c3e9888d2b063efc01b8d6f00f60a2c9d2828da38a3c82145c2691f6212141438edf2ace1f4c4468fbb05ea3f020b5c54702d61512143c2691f6200dc242828705160aec025828d0ee24924a2b428d850e3d84145406381b6018a145c2691f62121401b80c90ba63c82143c6071b1909e617784c71b6d09a66778fbd27ee3b7c018970d1f7609168468fc0845f16ec7e042198c2a3b7c8d787d3111a08941178218844b46bc3ea90c50fb245542ef822504634fbc7de422f8456) (ReplayFast.packedGroup 6 0x108cab541db81c20e34b4c83070046034406684d903b64f2a44ec50d2df9226e09d889986f2068c00141f78d860c8c0fb82c7009257ac716487da7ca0bbcb0f8785291121c697484df8fa6223426f486982aa05348764861833e5b2a42fc0392601216e3b7885f230915562aa858e90ab44e48ef876f24aa069c42f4509809212445dc84b909a611ec23e85090bf25412429c1972d950e562698394909303748e582c92c41210604692f302ae053c57e8840908b41e46fb4843804600740454841aaba4a94925483d835e08e2415c5c12a89202eb438062901300ec402c5bb2a891fe601d95448aaf16bc2a287390aad1fce2dd84dd111a4cd457b811f8bbe047a3f4c2ed15511f76253855b257a449a3e1c48d0f851f6e25d8605184646b423c47c38d7e198425d8605184611e423e8713003a13ec21247bf82a24ff23cdd4b90f1705446fb47798ede4d023b8d281287d1d8612482df008a0b0413891c90c160e044ee83970642545492291fa8eb7066481646818d023d62030c24921b248d40b883e9005a01841904101820205fa3acc2db2ded1d3e3c986b88e9b0de431e8ab88e8f1dfc5454731835a039c866472b87da2c6a392c03703551c766f09344890f06cc2608e15099e121c906471780e6560a388cb8b1e6d1c3e06c95708e1b133c22b866d06d90a5ea25801d05d20a5a384c6151c9d1c167ba876f06f22a8cb778aaa8e0716f40314701807e069c1bc812306f24c7237dc3850a0e1c64ace46f781c648ea37ac04501ae130c41e46df81c64322369c249068d1b2e171866708025432364c2e30cce10046e946bd835a21c235ac309246641dc35a46b3848a1df2357c76f1b2e4952356c55d07e51aaeb598f308d4b11642778ac28d371344b8946978bbe0dd4acd462189a21882325c60d0922575c160804700ba192a345c0470c1a0b04248864e8d07124cb9d468181924112338c6490e8a369a325c64b2315193eaeb808b0c97595c90c46498ede4afc28b464589a6115a321c4b90a061234ade847b0c12006c31fd3f32e9118c6269862f89721772161c4d30cc21afca9b82c28c5b0a2c67b462988ce33da310c5c90aa646842f8c4bf07e60f9625f853b07c917b626085dd8aa6115a2e9c4c10b4319b4209459d890651f22c8c38506f206645ba4581853e570a277c4ef202211147fe457b8982154c26883f28ae32e44229456f88822b0a29ed5892ba914ee3bb974087cb0f949de4539898a112229bc5df185914d61e4837e8a63223444a91df00ee205c2bc800307fe0842295c1c5291d13a62678457082213a2294d5290b65149e00895c08a4b1dfc630451f8cda0b6c1848132825304a408e428d8cda12f4269828c8a2f1dbc652428d86362ee414684568a1f133ca9c91a08a1b006ca4644e195423a8a212c4cf084a1382285c1a10fe514062618667214113ee3118da089df1104a8544e1899e54dc84d83f289bf2a8480844d786f21db4206449d9e763c642a783831e89105602280d702610fbe0d081891cbd0fae17796ae86f707ec8084177812a524a031c0631ce60fac24e821307de3d841bd8fbd1f2e17a40bb8edf06f63ef4ab387d922aa135a1f7c3eb02ee3b7c0318e731f7e0fbc7d8937f09224a2448d84df1f790fbe7df81771dbe018c739821306f63ef4ba18f97228e177c99e437b8426018c73983eb0d8a12fc9b38f9705ba1ed4301837b1f550fae7dd80631ce605dc76f8213283a3c842658039034a12cc7e0422f9ec23e5a109c22f04263c840bb80ef1dbe018c7398d6f00f6124c8928fb1007a0fbc7df9545082a13842dc92d70582011cb54973b063219b486b922b07d60fa40da886120f24cc4543859321e6565a270cf9702ee3b7c11780631ce644947d895670fb2455420a8fbd0bd2135e33f8fc10ed63eaa20ac28b045d0fbe0bb8edf1f4208bc0318e73224a3ec4ab387d3111a1f4484187d911ca45a41098f21099635b46b482f721325104ae596170656016402b841510a62344b4a8fc0848b133c208422f9f76084c0bb80ef1dbe018c739822f1f624dfc7de83ef1f2e00ec122422f9f7605dc1178ede893b44947d8421380c639cc6b7807b042633dc7d880490922135c26984e11f7612e448d847b0c1217e42808ca90af61272273d523013913861098fbd02ee3b7c01c824489af018c739821319ee3ec42488fbd02ee3b7c7df84d71f764a2448d84df9f2e177cb4144d79f7e084c7de83e31f81084e6b7807b04260b0c7dd80631ce605dc76f937f1f6208be27b822f0249084e10984671f75084e0318e7326fe3ec47df81771dbe559c3e9821289ab03e40e09120896f124416380490c1a575cb2b8272896716ecb6544b1899e115a255c72b0e4e194a1cad27b08ad03fe0248394802f005c07f44a5802e1f72250c0171959127600b8de4890f005c8e7412d802e04b2235c0171b8111a600b93ea88cf005cb82445d802e1672132c01704c9116e00b942888af005c8e94449802e4f8a213c01722f5109600b874e8827005c9934411802e511a201c017212d0ff600b90a487e7005c25b402d802e00b21f7c4910c1a0b041f796a92bae595ca0443ef89223fda1f1c78b0fd22a821e6c65525fa1ada1e0c443154909b615c804702c20eec011826d23e50efe00e956a87770b1ca334327abc259f2161c0170d7e))) (q (ReplayFast.packedGroup 6 0x121404d87d3111a1f5c8548ead034a4f4cb1a8e9885875a2475342138cc2084c45290028427232c01d93471e823a7c265809b0fb21f443eb87d310c6420c854888d255e0bbc81d85bb2afe120c33084cf0d821ae43c787930d6e188c3128ddb0ce6081481d902303521db458c84f300fe018c22282dd2bfe48ca03fc5cd0f3501ce7618eed1e0239049a38ef900a6132c049848508c23c1c2dd80732b0d01e603f8cff00f201fc6f482c300f201fc77f8de920924dfc207903280f301fc67f807f00f219cc102941d1b2a3b9c9bf8fdb05863f9c1c68f6b0a9e2124346821280f301fc67f807881ff170448d4079871a01fca0e859b042601e407f862d0d664ae43ec9169123a37d4339820512520fae1f59054923b01e407f807f071a166c31686b325721f5c854941d0426017426985bd0e7251547c547398b7a2472359d41d04263dbc805854f0d1b16f495940ff80fe19cc1028d0b125501e603f859b071a19cc102828b00f240d46fa80fe80f35074109868d007601e495c87d7102a067c9bf831b18260704106903a80f30a2c1098673040a400c6d9900b00f20124584946f0b7a247c2418a89116213cc8b1468da6fe3be22cdd3c500fd0e36b74807e84af0de45db407f84ae01fc7f2838d0807130c330868c871b0a2c9bf90331dfe3ee4824819f2a321f644318de9205224ec48784d7209d01fe1c682570ce60814249944d09861afc33084cf0516100c122953707e6156c88b91f10b361acc39c81b92c5e195c03f929091d306645cc438d84ae19cc102838d127603bc474438d84ae018c1c68ee726fe3f6c01e882b1fd90e363398205071a24ec0778673040a24ec01d8063051611642778957033e06fc540438d8ce60814685838d01de24ba4adc7bd1da524be35f80631dda24bc77a48e99e66018c35f8f4f088e23a24abc82b20a9255666996a492a707fc57643339dea3c1c2228f01034219841998349099e11a435c81bb08ba2ef24a8c5bd038a3f4a4a7c4411b95252e6fa87bd1a9925162ef947a9197232c81a4257a712095a450d2f1115e097a440c4f71621210e0d496ca8b5f48cc83b8ec084af0a2c9bf806910863f946f58f471dfe41246f48ded2066559c3e887d52102487c2d78f8303261184049803b271a13dc99f80f925ca045c24581cd04ae04741dc888100b25742421c94510863cb47f384cb1142584c7eb48a18fa62234b528fec90874dfc45088429293551c92c832a9087054c2498945129219cc10286bf0cc2559c3ec9169129637d4815900b20aa110c9f2832f05de0a6426785af0d7241dc42191c282470de40d18122929725144a495670fa622343ec888522d21afc4a58f331e7a3d3c2dd96a5098e21f24a5d5670faa487c01e8673040a20247069031035216bc7c5975109ee58e24a4cf411fb640d4404903a928f5a9478349459dea3c046858673040a1afc0d385af0b9a06f478385bb17b5228607488a09287064c7b7444f8092123c27f954286bb0c3c227835c9283110c26b417b86f2567c2ed817b0fa924fe27b83790247048c08e425789ee010c9e9809f0fa2095c3ea46c989860b8c36481ad01611b2626186c88b5f124c2d74257a43e095a49ec1ef05ba3a3249dc6c1058e124caf5838c92731d4c2b046db89a654dc9cb46b58d820c2416e86b5246641dc7608b950db6421a20cc8f108311b6ebae96c08d1b133c1f9855b0db5166e33084c3099e0fcc35f9537048a124c88b868d23e2166c35993490e72150a36dc6bf0cc2133ca9b84c315260b8c122911726c11a3635f8661048a445c36d868c8b2f12fc1c2871b0eee165a49ac0392ae9176625f868d0bb2163a498d671281124be22088e8925b06a4af341e783ce230a495c31b12530174b55849309a61afc33086b72912035431285a5284216aca168e80924f13d427c889690a301741608047063a2142491d27510a124860df90ae90d7308c9d7875f0a925bec2bb440f8d7e1984269953727a6177c9c6848310d60c6c15e87930d6e07cc20745af88d217340ee85ae881f18947b2840e8efb00749eb420d888e16fc10646db8efa4d2436d8df68b5f133c35f84a7298a230c2d794eb0f1e144c93a91170ca2195c3128f64923f351ca608f62852f130c9ea80e7035a0a5a11bc3c9046d24760cf961d0fb21f5c8b488151237111c8c0491186ea1032380c077103a1c023ffc7ff267d243e81484ef1f923e8a482d0ab10b523fe25f966e91f352e4422411f9b9a1f4c44687d7215216f4a538483023d23de25c8448896f02743eb90a90fb2455425b885a91df041431348458b9e4b5c878878f108923ae3b5923891d3116456448d18d064bcc21688c29197157cbab48c9ace2554a463c76d20592306a8f82f48a6f17343c7935e896f14dc93c437d8a9e0df2047d0910922008c25b808e917f12342e694f308f91ab633286ac917b198cb7148b58976449a453d14b279e0542452c4bb080513ee21a9736884b03e40c6811c829b181425d848d08fa00749fe85070cc213ec2128c22827305340f0813883b71b1416e81da91430c249c1489fa72250c208fc19f0ede369c08f8df88f3752e46fb45d78cda556c361848d064623c42eb85cd099e075435b878f0f2618943cd42b389a20acc16282a289b32ee49cb438d858e1b1416e8309273248cc1ac8023003a) (q (ReplayFast.packedGroup 6 0x324c0fd4929807a043a12fc18904be509c9c2492789ee142a48fc4c92bb1247617188cb8362156425f8b870162457c0788783018a11aa462c44523fd15862b080270b3522f60cb810e900f132440341df81ba173cb1081530592077c11d8b9108a9229601b8485035521f63e3804306f203e4493811c90d7567c85b93e4843b0874947484989860b8c33385010d26098c3a990fe8fef4944ab340fd86f2068cacf87d5243e1f4484090830fb2208402180f9022a047407e846f000a176c12087f690871e843cc840c852b121414a47c38eda1f0a403c5bb10850fde5be8c5107ee315a199c333100e1ea43d08cc6900f0ccc659879d195d1fc6ad7849709651f7655f8ae107f22ae23a7d0d90c56432a218c4a329fd0c7e5bc895316990b0e269831f0e9d074e289879a80e710c403982c303a6181c91a82e121b21f6e152921504dd1f16269936a845b1594116470d8aba1f72369c2e10da51bc6224870c81832a4c06046618de219822cdc6e90b351e6e268879a8a6f157429b41f7892207da1b6c4b506d91e7e2428d188a7712fc29d46e58bfe22f2344c72d0d111afe2a08df68d6301045a046618dca2c2a31bc047169d166e37090d088bf012c6a9436f81260dba145c1a92ebd074e0398cef00e64e0414586bf0cc2133ca9b8073253e0b0c07686070ce6074c35882af0f8a166c3c9845f04ee13a412482e10f3e4ab400d87db0fe1166e35f8dfb0c6e166a358c0730c0e201c22f86b121b1201e039929f058603b430386bf08be195c2cd848320aa3c1c9c6903a88bf01cc17080730c0e1afcad8936126de12fc22f8dfb0c6e4d4a3f8c1eb12411f6e2e694b903c208ea3e2d04f20aa3c1c81d958b1d59087e824821f20690ac615880628f8706a4ad747a58b9e054c83c85468f2f054c3cb479fa46a355c13a479b83ca4bfa3cbc5cd2eb208ea389ceff0b763c02377c0631f711b6e82a8f0727a640ea360c55b161d1ad65638ad70f3e2b6a2cdc59b15911ace91890288b372b7c3cf8ae289d32b8456f87a5159111c65e38bc50f2e2f0a234ca81064a29da11ec2352ea608f2218d39500e5103e59c83ffaeca2d845f743f5930e2b041fa83ff155909d612482e104e9100e21a84310d710d8610a821706c10cce65f8cbb0f3e329a161cf6100e508b62de880680e7100c0394079a17e454c0d680f080e701e40398fe480f30a2c03980791d4a08b4804829f1dfe46bc3ea87cd006a0b0c7a3953309061afc6f68de90cc20ccc81984bb18461814aad84790e2613a2199c07300f23a9477f9049045a402414f9029035246bc3ea8035243e1f64410893e8587134c03980791d4a3bfc1169049235e1f5c85486bf0cc240a40d482c310d640ca161ceff03523a9480491af0faa487c3ec8821053e0cca116c07300f20b0c7528eff20921afc81481a92b3e1f643ea8821243e0b741849347206609ec199829900da52641ac80eb044e08b45764333806a24fa161c073209237b46f48eff00f23a949cb8fb9033e530c3e8908105ba48cc74683dd03824bdc49e8f82842749a404f414d8eda057422281c12dfa1022039c28b00f201cc74180731fce01cc77380732b16084c7ed407380f201cc0a6803b05863a9c199900b053e4ae43ec87d5104243141099035090a11c43e28b3d27390cce49e86b4858701e40a6840f2b160b0a083ce93020d0b0e03c8073029a0b0c3398205066616ec2cd43338076134c33086bf06664ae43ec87d722d22214854846909061a3481d887d20451a369d785490fb511a6ac992b886671afc330900309760ccc23489428c5b5a9481d440f881e16a62dd8eac881f4ae43e9888d081e3ab4b528497256514f6b528eac881f1afc207438d89064dec7ff42c3807619cc10286610d820b0c1c684850db6018c2de94c1033e1f5c3e993e72152223416e8944871b198426986c10ce6081436d80630b7a53040cf87d721520ccc81d9023127a1db46a48f7c86674ebc61185490ddd0b0e33084d30d820c4435c833b2e4e00ec339820525a21e4c0318ead0c4a0a8c1cd840f0e7e0b0c241976f0bbe4f4a161d4c10fae42a4a6788c51d31053603980791e0239040a682131df23a5472084851dda134c29e8051063659cc068414d9e0219cc10292d100c616f40a687f11df10536968866109a61b0418886b91a1612ec9d7946f26d216a419980d280e719cc102807900e60b0c95c87d50f9a0e347538f492a6a121435f814d20690e3695c87d3111a1f543e68079071a18b4242953505ea3d3a316c673040a18b43e18f408c5b19cc10288090b371f0c81d438d9ca2202475642c39d86390414f803504261d2477c42138d7e19cc102814c80e701e403982131d4e402c9a396892069084e03c807304260b0c1c6827b090a39842a78ead0b764aca161c07900e6084c3398205058618b433982050d82103c346859b099e38bc3eb90a90fa2420c2a781930d82120c01d8673040a1984265805327e20714957806305de0cec35b86b90f261e3c359903b0c4a188c2dd92e700fd1ace33086c1099e1ae43c784bb18461814b32468d829a3df2207c673040a053474f42c38ce60814161840f0c5b1f0c801440f8ce60814360840f0b3705347a0440f881e527c717440fa68e3df2161ce9f268e3a3a109c2130586402c1c6c11927190b0e161803b04f6) (ReplayFast.packedGroup 6 0xf40a98f4b1bfa132c484848322c2008402895450b7641447d78f87031655ec9f887d10382420c422909920ad089e050903701423c0c0508cf701ba05f42498f4b1fd22024828902d05da1fa43fa84431f0e31740c8912d16f9085e26493c082bf124c2dc849b098a3f9c6f89053048a51a4279853f0d7e093c57e40a181423be4050902301ba02840be806908861dac0af8251016e1d2404e86fd0fb212241d4915510c621ec32e867f081a221c38385f282bf05f422180a105da1fa462e912d0e922df2050c0dd0142057c10b8cf71d85085e77a817d0ed6110c24981530fea085c02391610582014411385df0cae59c490c42279a0e341426585cf093600a433f8f0511a6443c422421785da1fa46308c5d2c9e5d7489683f682bf124c67b817d02be3cf4ab387d9110a45a48aa803d08861dac8cb832f065632ac8c3829904fa177c32f86570e5e1eac20f8301106a1e320afd5670fa2420c3ec9169007a124c0be806908424714aa2815f0fea154c2e781530926126c6e2902f099e2b9c33683f3119e14fc17785891291057eab387d9110a218c8b487d7007a110c3b587f7065e32ac8c3827d05e60a642ef85e10bd2179c237849f0cbe195c39787ab0e421e34489891510ae20a445182a7070e0e2c1db88970a22536c42184e502be0f9a050c0dd02fa1dfc10b8f010efe33dc01e95670fb245a481584430ed632c4197832b18c22b84655918705320bbc17680a10bbe19648c682a52431085e0a985bb0ed2073465e8c6105da591477a8233088632c20e6c03d2119058eada92f0829306943b492e907261f5c24f923c81bb402406e9293029241740be90290eda4a4c3bf80e315c1052606e80e302fa4a4c814877f216503760a480dd078e3d4a06ec14901ba0d2c76240dd82fa40a43b584430292058c2e2818b039a3d0c06e805d0aa2239a0e6ccf7007a027c3ec915510c619fc20685df0bd20dd49358f2e82c705f4814876b0efe318417686b30ed6054c19b96448293412c0be85cd0126054c0349029016e110c3b586f70f5e34346878efb08c2124c3fa8ed5031a052404681cd044e085c1e8921515c21154bae8ae71e1a0bdca658c0502c6319a113cc5d0f2e0bb20e6cbc107a208f20a4c18d0aca173419b8149044e162c59a8ca10a8e0444b388c82829306340fc8bc115f62f6c10d91050b862d6c5d388b9039a0ddc0a447f58b9a054c0ee81af048208d23d7c17d2052110c3b586f70aca07e403487f5031602743ec915522d2218c44291970cf619fc197832b081a197c12c827d05e60edc1538825105a20bc89988bb12061e342e194e70f5d1fd60be90290ed6110c37b85c58b9a054c0ee81af0b8a08d237bc77f0d660cdc57045c58926090219bcda917d905f62e2833701c64a4c37b931f25c205f49bf90310efe41547f6972f20b11a269ed8ae0866f1714827906b1e9e132c81d929320aa13dc071953f090659241939031066e3fb22e2d04f0d1201cc808843f009241ac0a99263091e3c1c7a7905b0fea3fb221fd06b202201cc0fc8f072076381c7058f4f20b600f417b86db0aca40c43fb95672a8a10fc21c87d10b8a420c45c963f21311b6e039905b20223c1c81d8f4f007a41549c08fed25725a343e887d52106487c36d909909ee069412c941e8c5718acb1146a189e61a823fac2f7257242f43e882992106022c3a8c05121310fe608e83f90ea11a2680890591e0e1fd434448599be625823fad12520aa12dc81847518a9e03e499f92e50aee045c08e9721077221643fa875092c713cc2b5929b22951a2682c904f12c641ac0a985cd20aa3c1c7048f4f1c1a40ec01c91eb099647143ea8483218a108482d8ae70a7e13cca348fed22c2211402881c1164514fe2a3853f0e7e1454344955d254a0ec493a801d2425258e82c856502a61b6c783903b0bbe17a49c68fed0906458416094092ce2195a4b0c27f20a5257e27b931725e1229e95e88a692bb17340a9855f03ba05e40f3911123a21432467c66d2ada463a40dc0e30d911a862ef817a8bab1a8c350881b0baa233c30f474f8e9e4e8a08dc0110235254e579956690fb3f6c7a08e1b2071101e1ee84068e93068c81143e1a2d22394841827e87bf00dc3a442439ca22efc796424182a6173c0d7928f024e44448f6850c827b03e40c185e906f25704b6a84050482090c0a2813d07c20f7c43e43a38cb6106a1d0c3a30742019c2134945a60e52acae548ed9c66408a225c037044a121422548e7a786410233ac1a527a613dc33a4745ab3a4a742c946afa4f21d1435748e187320c82433d1251e01216e033802c8fcb06a43f2484d8032493a411c3791fdd0cc60d495db066100565c888ec801f0a7c01a801527de213400788d682f7068c0bd44038d6e100c43347e5a4f2216c2ef8d20896f06a425b47bfa8460892275c4eb2145194693c882300091086580829905ee387c2ef86510c321b4447088e70fa61f948c943699126108444543658bd2010c34f943506ca0da4b8c47438a4e5b5234fc5e9005110864f5916911ca1d0a13fc65b05ee133470f8b0121324084a2096170d3e09fcae7805708424db2332c11d284e15da331c6630cca1efa2fecfeb06f240ba227c44f0bfa22d24a1ceed2dbe3f3249ec03b26ad24ee0ce8928925f1334a214225806e0892495c5c1038a)))) (q (q (ReplayFast.packedGroup 6 0x4a4c05088d502fa342c7738ef5092617a4783876b0cfe235c57390c522ca14fa0bec17d00be173c0a9929300e6028405b82ed0cda235401e880d0906126c0e68ae70826162429f41cd82a6173c01e880d0906126c33688d512a62b9c20985e90a7e3fb47eb81a30b0e2dfa0bec05f00e6412c2e781532526028446a849309362b9c29f84f31dfe05f4ab34129835e124c4ae405f8252038c02293870142017c02e812901c64f0c363405f8252038c022938700be028409480e3044e3f6c81b80e3204607342498326839b0de481a972f22022a8a02fc12901c601149c3805f025207347a480e3008a028446a84cb1bea414459796492c42124c010802300a23f9c36390550532191c31e814b0bd24c94177866d085a506c16b91e720ee1ad2113c2c12312472431d85632d5107360949649039a089c7a541cd80be132cb3c80a10252038c24183b7064e1a643bf81cd27b640b43b69058839b2aec0a9962114ea18cc323863d07722b745728ad90ba21be439a8da50c3504a68358129206a04a477c81291e82017c09484cb02bf583481d412982523c040948f49078e4e041e3815f025207348298fe705ee0e4a1e3c15f076d0e1e04d87d121061f6447291691bde2164828415f807a017c09480a111aa1a6403984c51e9237d482884cb01364c040a984930faa16e4862866d099e0914224815f08ae011c96b82c10492156c35f86f31b024cdc38d95968253017c1c3812900be3b0c78184f709963c1cb528af7111904a6094805f039a16ec092c4f70249073621f805e825304a402f8f4b039a3d3a094c05f099657642dd9059025240c21dbc6c701410e1e03986db06ee15cc1db8ec286ef16ec01e95451e7a201c7a64129835204a21b3c37720b104a63b79613120a00f465591a908de1bf202fc12901c601149c380a102521b1c05088d501c658843198b2f00be0b240a98493008a19b426785cd093657ecaae8366825340cc8358eff078e4e04824904f02523cbc1c395668253413c1e395670faa487c3e890830fb2218c039803d00d23f9427b81a527a6250482690992d1a002402c8128878f4124827904b007a1da4ab391870fae127c854867484831f641f087d0842f01cc832417d8faa4314b5f410b88861fda050c0a126fe042c050817d0482085c36f906b1b6236cc7998eed0996583480584bf0b96107a120c0a102fa41ac085807303f201a410b90031e66403c7e684cb04824a4c7768ffd1286120c152c7f501fa3dba120d00b0b9a16ec5508ad1111a038c3e995671dd9085e804810b81424dfc050807302fa085c15285530b964a4c835810b1d863d0479e84432ace1f6433388632702176479681a30ebe47ba085c5cb097e0f1c02b86d303ba531c093834b0216090428c85b0883f1b4c17081af271e50c21fbc44307cf5274195405785ee132c94980571dea3be4773804327ca20e441b916900ee207484188932132136c005800909061fd476983792b820634688405785ee132c67884dd0072026c3ec87d122d22394841832b2c2e4264221843d0f42016402b8dc31b8e17521e3c673040a154c2e592931e0a38148179039007a110c04d87d910c64e041f285fd0bb2068ca48438b89e65a4a1a5c5cb03ba049c1f4883c854b05f405082172052110c2a985cb252641ac1528ec51e86559c3ec866722d2218c2ec832b0ebe0bbc86c8f2f034647ba152c17d0142085c814844325260a9417b90330fee3bfa10bc0a110364e041a5817d014241ac039838b1d863cb47a48f4d0b76085a1c5c34b02fa028403984cb07163c041dbcf052d4a0bdc449916927ca3bd21c5c38b05ee583c7f3839390d640aa1c5cfeb1012414a1a5c34b270202821a5c34b103602821a5ceff02fa41ac1a58f2f1ea24ae41c3c7d910c606944a09028869702841528fe505ee05f44359028854b01cc826422387ba24b2050c0a1224a05f411182a502fa0d2c11180a122263c0c7a5960f20a10dde7818f4b1fd22024828434b8446412a15fceed2016583c799423d89321372111c22301420b0430688c9057d088e0be80a1047a038c949877f1bc6123c97090730c82088c89784e88447123c83980e325c219040a9849b0a8a088c66485ab0475088e6f1822301c642fc98f848f25c2141c27f9277242a25341cf84231ac108f6050912504790bce3b4803b257246a4a81423d85e63f341798eed0142444c0be823d05e600ec799880520150cde0248f011a0e342c1f1833722ea3c12179c17d05e602842479113047a219c19bc7f30603132c76142f3814244942479113047a05f41798fe71e5a132c3f942f38076423495c87d121061f644729169224a123c88981531bea37bc6f88f4910b2132c2e684cf0cda556c3c5870d0f1e16cca7686b8847b05f4050912520521dac11e42a78fb2127c8aa8963215908f61768524814308f40be80a125260a960719051205a1dfc3b68ae0847b0284949817d01c61dfc3448ae10ed640aa113cf2d1e923cf406ec5e912bd0286050900d0142400c05082271dda037411e8cf71e6508f601e817d09260b04af595450467054c8b080510042124c2658db10b76402c7d78f6f2af6062c3ec93f122aa07044228ffd232e403a113c0a120060284776817d01423f342f48cab0ed63ff2050c0a1206e028478180a119ee089c2bf80dd02fa) (q (ReplayFast.packedGroup 6 0x205cab282ef0b7a15941c586c510910e2e816875b02860844222904685173cec1458143034216f444a8817042211147a2437783824222152c4c9054a582c446913928c6408a1aed03900e640dc119837701ce1b0c1b390230ede0b6c919835d29062aaa1bbc38b06ee40e21c5c063046618541c3cf41099623b21bbc073206d0dce7b08fda86cf06b499942339df208cc74f433785ba098a15fc80520610a2e5508f44846708cc0188f41100a40ea119c23305160afc01885bd0516132443042bf857e076c03142bfa06e0a9e1f1903a854b0f8c7db428b854e40dc20c82a529861f4c446828a854b0a94153c07320710a961528f951f6a4ae43e9888d05523eda152cddb272e40e2145c2a9207508ce77c82330516069496f87d3111a2a8481d428ba5d21f4c44684e084673d8481c4227a86a44eca20421b81f201042a7818911424bc4912820121a9085e22c877f23750216261866705c6140434985df0ebe427423a401580ba15c400a8084842b518c17b88dd107e48fa0c9cb79014a2a920c6c5e928d205ec43a849f2b6505eea849468829707bc8ac82cd1c49005e1249235008e0fb400b8373055a4e8a030d3d9008e01840dc40e3870e3d22050c0a12226015a050c0e300ae02849bf86c681c7015c89280a100ae038c0a5807320220afc7fe819300ae404c80a8eef075224d4153814882a7461424f83308297028402b937f0d8e052c050805701c64dfc892848f02a63c1c19b8f0282a7015c892937f01421dfc071848f02a6012446a90291a1e3c247858f0f0d661dbc221817b05824584306941925ae008c1c982730ca6141c0a896330d522f142cd81bc82f740a41768ee918be0de41938c5281c7123c07190730c7a4b820a5c05726fe0284363817b00ae4dfc05b9125091e052c81590310fe640b20a5c057224a4dfc050877f0d3205ec04b80b7091e054c024846d11aa01a40a582c122c21834a0c92d700460e4c96982730956141c0a88653094e12a41ba83810e821a9c35483b30eba166c1ee8847037a027437e87d90912218c43c887f080a44cc480843908861e1c39b8bf08297015c892937f01421dfc0bd809705da0d9c25b90550346052c5bf417b80ae4dfc04b80a1224a123c0a9804902f60b048b0860d2832008c96982730956129c25486b307260dd404e86530fb2218c36380970d6640a446a92d70d4e1dfc0a8875d07ba1014221904e82f7015c9bf80a10d8e025c02b937f05da40a489280a10efe1acc0a58b8102f641743b590608297012446a848f02a6173424d870d03ce052c2679125037a0854a8885b30a261a9c3c788a682f70a2c5c0876d042d017e01c817a80af41ac02f80572005017e02f80e3008a4e1c050805f01c6588431e80572022124cb2492931ffa0c9c3bf81931f9a0de40c641938ed61db480d418d8c3a322a0bec54f03265484a7d405f80ae3bb40c6821b00ae017c039803d02f9086e02b8eed031a015c02f821b2702120c7fe81f900d23f341528f328437404403983772015017e113818d00ae086c02f8eec83bf132cb3d405f8142077c01e8057238a017a113c0571dda086c0c68057007a120c0a985cf0936089c8068f332a8a08cc80842279ffa559c3ec9155202240349678fcc8437063402b8eed007a402c79988052021077e16081530b9e124c8b0953d072649920c6c057201105f68e2880d0253132479c405f9e56237c388405782fa017c94981291df2028402b93810d8e04a40c68f410072089a0c6d0330253077c02b805f02520e2c050412981424b5c160929311aa342c77a8f070886054c2e784932c4245841c985470f4a04a442282450f1e3b4c10d82150b0e063423843938c7224c20efc1df00ae4e0406441df80ae02840ef838ba7021b1a0efc05703be017c1c5866d00e600f405088d501361f648aa916905823d2c05b8d2b1e7a3d3c980880d08861dac2dc8483065619fc0a9964505de177c57381290a7e21142099161042a48aca0496711e36161c83b8191081d0e2e0ef803d044f017c04d87d121060284aa285b900ae471424184cb11aa054c8b0849b00a202ec0e0884483bf015c05093810d8e559c3ec91692052077c17793e5209d077e02b93812096015c336918d07ba40a402f95670fb2218c0948f83209e0644475405780ae05f602f80a111aa054c2e781df0926126a02bc17d00ae017c949822685af0de40d18114844f3be47a090391fb64ae417b87d922d20cac0e6c6cf2075015e02f817d039a089c9498ec325263c1402b8f06844f089c0e6817d007a0b5c7968fed1fae3fac17b83f685af026c3ea921f0fb2218c02f84bf09260b5c7a78f3d08860de40d1840d0ebe1fd4b49963b1e350b5e02f84bf25260b5c02b843e85af026c3ea921f0fb2218c817905b0bfa110c0d1840d0ebe1fd4b49963b1f11089e0be83b6839b40cc02f81cd25263bfa0e6c05f092605f41db84bf007a40a4ab38fe50fb21f540d1837910c6487c82787f508863e0c20680f90ebe0e2c08e417d80be4a4c05088d500e619b40be81cd1df23d047ed8ddb1a661fe424185b902a62b9c209853f0b1214147ed8ef905da408c1c287492b410736819817d80be4a4c03982ed014219b446a817d1e0640b47f48dfd2ace1f6482c9169088621ac19782ef15ce0a641688023077d05f602f85cf02a6) (ReplayFast.packedGroup 6 0x6547a6428f9d860246048828f0062014c26585530b9246c40c092df27e21f440e090832542335c207c2ef0753140c25c96932b7a12341d440918122065470284b9235e1f448418cd705de56f424685032d260ea6304847b003600749f98d610ea6543a048cf050cb6342c02984cb097256f424685030bbe1824b49847b003600749f980912a1d0e26780905307124d1c82843898cb641541d4902a85174b2427892cc824f07740934195adfe4072048c75f0ea619dc6b08d8311a501e60488e8f012201e48018389032909f60278c550c02146423e4233891a4af423c419585163bb203cc0912006024403c8195201e09f47b7854f0aca1b34119427d8e96018c3819481201a572c44691df227219c47fe41959dda403c0188195201e3bb4268855f2e124034b5c8ffc80f3024413e900300f20e2620c8db32e9901e613e80910aca403c03c8f6f2902403424693f720e656ac7e686cd0bbe13cc07c94511ff901e66d9804d097a106403c82e3201a123499490730bbe0bcc1bec7032e950bce0d6872a84fb0244776827d051700c4039900d211a404213eceed10e2403a0cac1951edd08ce1c48ffc832b137c6a34153834206547b14129899604a2048c2330122054c30a81530832390420784d90e0601cc7548f611d060bcc7564169a68e3aa20a9c15304fa39441b58e611d32153c0398ea905b648cc54f83dd00c61c0c0b495070a2d09f61458ce502a63aac730930901ce1c0c13e8ea92b9622348ef837d1d3109f69be827c8517054c398870300c633947558e99083e3aa414595ca883f1cc413e41538b52103c72080731d52054c74c440f9c823aac9a384039d525ae474c43e18e1239c43de8e5e877f069c0cd8e70877b07140a043b58ede1d1a17fc3831c9505363339636812308cc048814c838f16f40a190ee821f572c46d8da681231064048810f0c2a10640e3410f821e1854147d3471e05043e04b810f038f0154099c30d00c5043e186934700c600c40cf810f20b1024620c81c70122132414780632c16223489c91df0e0604cc76186711e7904ce264828f00c6582c4459083111a44e48ef870300a62ba4ab282ef056212f402686711eee372416d8ecb02650ac6a318ef4851f4c44140c3e31e0d02460e3809107c63d3a048d2c5006202440f0c1a5077e3fb2048c0310122196c26491af07c65514a4d91870fb21f443ea86ff0bc61d8c2b3856b0ada2394841952f243e35d4957801308c6381c44b82f905f6045c09f81470f8d071e20c81c703c109f630286c5009a4f7417491d72b3a120c347818109e61d7c15841e183c2018c9a3848d1e9637f47818053097a01349fb95ab26523fa427981430336373c7c3902d06f2000c3f382db1d960fb48418d2705a507869a393111e05071e48f85bb03874d1c82c414d829a0784b75814d046607846ac80630e0610640e190570062067c1df905a8387381426894c30fae42a4362848d0cc61a320a6c23303c209f46ac814d00c610641de819b0e060c4405a85650d860cec1478d051a123b4c04a8f072dea22a445688b32152420490f881711225b8424a81b70066050c07c933f022a2e3c10882810386071c1da82fe877b0c4426986c3067607bc14180d500320aa4335850709fe1ae497686b684fb08cc0f08d59029a018c3818031033e0efc13e94c30fae42a440a831109a610643618f8b28ea13cc154837720e90aa619d848d004200649f9866b08fe1ae43c792bc84fb07bc188809709a6159406a8021124105366ac807300c61c0c0a686151e0505360398031029a3e1c2a7902d0f8641620a6d4c30fae20543ec8863033e0c44269807303de157c06a802120b2053481641e1846609f415481e11e0a00c4402905a83c30ef424686c30832133c2e683090cda553c2eb8ec103c2100c2d581551d010f1e17781c10bad0aa6119827d05520d721dfc5bb0ed21fc21dec27d077a0d7403183c72da601cc78143bd84fa0ef41df83c71dca00c426581a509663f2a1e3d6d31e090efe1de827d01d6132c01980630e065b4c0a1819b0d865184029888b111e225484187cd102e5594037821105de513a1dec27d05533b0c97487d3111a0aa47a7427da62209f21dccd2b2e9909f620c827d07660edea409056876701cc6fe974c86bb3d340398f4a869f3c9c0398f2884fb09f402684bd0aca06e4a1f427d84fa018a0b9c2db24661dc40b9845684fb00cc25e84190b7a066c0a1835d0ede0ecc02994bd090656ac2798da72d9a0d3c45488ad08760de484187cd2aca01bc13e859907790ece02684bd1e9a34ac28f435d889240ba1a7c19b069e369a145c88d23be44e433842339d3e0d74119828b0c2a039c1d983b707720efc0c0819527aa40b21dfc0e707660ee42a795c5205a0e0c82343b9ab8a3e021dbc3b301ce0ee40c0934305b60edc0c7870487730ecc24e83bf05b6039c1e387050772153c04985cd206216ec49b973e878f3f5c7b4854f07063f8a1dfc0530126196c07384c90aca012c1728917095209249668d8105de1ba436c95652146117c3ef90830bbe44e444586772b9618d42b589328773518c4929182876f063c7b443b3835a039c1c9c2db29a602ac253801b03ba05e21c5c2e9098606e4058428b84660d7430a828b00c50a962af846a85170a2c02982a50992582c44588952106))) (q (ReplayFast.packedGroup 6 0x1e203fc07f00ea402a03fc07500f200dc242807f019254ec0d5407f80ea01cc03c848500fe03040948724818301cc3a58f6f1ffa403c366838e80ff01d477680752016562c03c40758242185409080c108ce048403c813300ea01fc78184850f7101feab98055030901d60998079090a01fc7818fe927c202640a1819700121f549f387cd243e099c12c807480ff1214ab9807f28a6076a099c121083204ca10cd0d906821b4a090c0c102424aa410c826f00e6018c7a68f3d028606647a785c1118a07ea14ac66707e509be09082db043201e406081210aa61304137828708ae3d32143c4cf1e9909be95484c1090a13240318f4b2b065acc0a18225111a223c79682bb0bbe01dc3e68d4104de55a40c083750012099a10cc0790182048495481df866a018a090c079090a09ec7618121018201e478186c5097e132c01b8294824301e4ab98ec300f2077cab98121030b3d84782412180a6132c0499573006e12142308ee70bd2429c3cf900710da0a6c1509083030a4b6cab28121083a0bf44198d091031077e03c95731d8605a632d84c9090a560c44988e51aea222c84196b300a60f7c01287bb29ae4b6c09083c305f60be484540ad8e5202b2060c0c10c2a077c10c8169018201e42428195090a0d9c7a790691e35077e10c8169018201e424281df032a01cc242836705ea3e1a0efc079043205a41b980790182039c0298485050e12141b381df1ed60bd680f85bb165508660b4807904323d22143c2e50d860aec593835a843301cc82881df083d05a60b48079043205e42429345218a223c17a8f5e848b13240d5421980f2525c0b441df890a077a0b4c079018205a4143824504324142122cf49048a3e6c19ac143004909161228053012612142308334850f091414382bb0f7d0a1e24282870d563d6a143c389090a5acc6ff8e29050d05a60b480e729a241420b4c169071309147a4844b1fcd091626584c91eb505a624296b3214e53f47ad40c1818201e40b4958b2ae601cc82841db806e12147b08ee70bd245020b4cf0100f200dc2428f070b7658c2060c169018201e420c82452b16076c82842b3a43e099a0edc1db09a21b146fa8485060e5a6416e92ab0046093c06a862703de07d4a108bcd05661cfca4393e6848b01e4780824506e712140ca424582d203040ed8f0282d301e4242827b02d201e4789857311490656155806282d301e4242827b00f203040b48179899222920b4cec71e2205a402984c9090a4d3458a80bc82d33b1c02980931dd612142308716818301e406081692ae63c1402a88e300c505a6ab98f01025715cc01b848508c23c147619583012644ac4468dab227215a2060c0792ae6121403fcf052d663b9a03cc07f00f23a3a048c0c1219101e603f900302d204ac048863100f104ae03c807f02563bb40ca900e812302440b4d43700f1024603f8f3300fe024403c412bacc24032048ceed083246bc3e8908319ae0bbc6d983a880f301fc03c900a80ff01fc74f807f00f23a9ca1b807900fe3a9cbaa807900fe3a9c0b48eab258a390466a8e8280ff01e403f80910256174c81a41658982104c12285c90cd241e4abe412b82565d540b2412b883250dc6fa804d097a0b6c9198a9f00c6373c0958f8482cb18547a4409180fe185403f807901223d04265903509824aa403185c902ca3df40d8957d1a8214147ed82db0b22408a0b2c143038a510c0c180f90fbe1f8403b87fd102a099c0b2820907e2408a048d4371e92414c048948120a1024698880630066050ca6c8483205641ccad581990bbe13cc59b8fe706f24fbc985800280ff02441c4817900fe4b440318073206e00c481d85c1032e5b2c92d902282f3106403c8091071201fc0bc84b906221b0cade833b07290c2628184b926525c1ca8742a99fce0f1c95c41798552136418881ef0abe41d401081bf02f10aa626c806300622f347c292df0faa1f5c90f8815028603e408b84f30622134c36182a920aa41d42e0860e80ff0e24048807908320c2403f8f4100c60dcc265884e80ff40d47a083730fa2420c6ed83cd090601fa1e6cf41099655641b9d2b906e501fe5738553099e1b0c26585cf19ae4b6c17781c1252e43c4a7585130f1e41b41e68ae70c46189483c807e86130e24048807908320c242108d2b0c85108628184b90d8656f4246860908f646bc00d87d12106335c177833b0a0618fa184c3091e92018c04c84cb078f1f4c44696e120a90c261e383090b9e140c25c80730d8656f4246833b0bf2182423d927b003a163c36e877b241e480a1e3cf49099646bc3e8908319ae0f1c96d441f9ec23f9a1c4c07901220e2477c43958bf218241ca4389aeaa3c02048c41900f2024481c90350712107c36284bf1fb60aec9a78607296a0f9220fc2510d8a14ec1c282dd2cee408a1c4cef9206e0a3e81180e18aa240ea048c07901220a3c1c480e12cc200c403195bd0bbe107c82b905b032e170447984992d95107e02a88bd20b10386b3185030b9e12e424680e108f50e2614796610712018c78180551e09038618380e10032007468f9095095a12bcab1858e87130a3c20c80e109720c1c2e785032b7a12342fc8609003e11ec93d8019003a4b0c2c79095019a2564a08428fa68e414482980551ab23eea048c07908320e24048828f268e3d2a147c091051e) (q (ReplayFast.packedGroup 6 0x132411285df08ce03c4116412180ea064412280731e0a344c2338ec281fb03f403981b327b204847f5829f0ce60f7c8d5835c824300dc24284c92b0644ac44684f310de048207ec0731e0a132411285df1a263b0c6858ef504de3b9c333821f05c212b4b61945f035e39bc0ec801b01f909be24280731e0a560c4499169053e35fc197424580ea0914137848500e609d40ca905284eb132411285df1b1a1214ac1888f0f9a018c1b995ad1fcd09be122826f04ea12140398f4d0e3a414a13ac075048a09bc01b84850992344c89584f71e9109be24280730e9603641379053205e2c947c4426f899208942ef826789861b2a122c191006e12140398f05048a3c02116c4bf0cce0b8c200822b11964ab2115c6672b8d04860d984bf0cce0b8c9eb95710242209a10fd23521b20ff421593a0832301cc0c8822b1e9a076e2658a7a8323119c242807304564e348294187851217ba07ec2e1246a43649d18275255610acb9240c18e421c8c35140858aae16c203ec08501fa030403a807900fa15640c381b100c613046a08e831d3206640ed8ea90bd206420edce991d060de42cb86c5174d061e07e80c100ea01e40c38e9900c601cc7548f611d0617a47b08e8300e63aa40c8d6bd1d59061e07e807503b601e203ec187010a174c03e418780ea030407e807d0c2a018c7308e511d563a640c2cead021f061c0c2407d81fa043c03a80631cc239047288e990322132c0e2807d2d9d076e75581bb80c6390474c812792763ab2087c0fd00ea01e4087807300c639847208e991d52563c01e87d3111a3ab43b591a92dc1043e04280fd018201d4233816900c5021603a8ea700ea030407e8127010a018c30a810f1d3239440d5c4cb1c65043e0398ea8810b01d4755808500f201d407e8063077e3a6427b81291d7e16f4087408580f201d406080fd024e018c1df808482532a8446d8b18810b16f4362804109ee0212093c0751d4e049c07e80c100ea01e474c846d025201cc29c4129835606ec0d08eab0252390449493aa837738e473d81a929f21f4c4468354835711b403185bd035601cc26984c508ae3a642a48e4106623aa20d5c06302a605a675580551d51054e183969900461a6a093c07501fa030403c812703b605a40d5861502a506ae16d821e82a7054c0dd8267035639a472c87bd1cf506ae11681ab0cb622341f091df22721dbc14b857884cf40b47338e791d7a395c0c28ebe82d3185416d8169043f133c1ea923282d3054c0dd88c102d1054e0a98e9b1cee061c732415382a60fbc73841db8182049c16d861501fa01d403c807309860e2c103801d23ae06040ed8e731d3239449d58eab030a39820edc2db09860e2c103801d23ae0604039861503b5081e9cc8341068d076e0dd816903b6081c72c8e692cb639ea103c38307c1076e2a78e6083773a6c73b8e651d72395475d8185888a24aa0b4ce7d1cb6596c735412781fa030403a80791d9a049c0b48184835708b4ae5418580ea390403c807529f21f5c85484171d4e39cc9d596f51cc105a67668073030a391471e8e3702d239220c2c2dd1d9a06ec10381271d9a11b426883072d32008c06a81c129f21f5c40a8e73043e4eac0ae8e98824f049c0c28e451c7a391c71c826f1c76076c02a8f611c91061601e80df1d6e40b47338e790a9e16f414241279d9a390403988fd29f21f4c44695831ae103f60c280c100ea01e420c81ab01fa34fc6ac8267024e0fa47d780270b96077495081af0aa607649cc830329720ec42289640835701d474c40fd830a03049548079018203f403a81aa84df429c43a9155259e392a07ec18501824aa403a8ea9030a030425f8667269e01d4741807900ea03040c2846703f204a403a80791c82394407e8e60830b01d414d80c104de039c0c282a11cbd0616060807504de0a6c74d8185205a01e42a7870901ce11840c784f7054a3f5c54b8f6107ba3a74971880306dd0a962a793db02f50a6e060826f01ce0a6c150c1ad07250a6e060826f030a01d403c846d0536087c03a818500f20304137829b1d6e0a8475c8f611d763a1c3b5922c854301d40c28079018209bc14d8eb705421dac75d42a18082196cb738b07078a3a1a14dc61505360a843b780e7034e0a9473084f705b6153c0bd85771152420497283dd24662a5c74542a59cc2196c230854f261a234c45496db0ced0a8615084cb2ba62c9473542a1964a393214dc417164a399a137c185018201d41378078852f11bc33b42858f863afa137cd5904cf390410ec0b9082e09ea0edc27b1c8e38dc3b781db1c923d84916828483b709ec723846107a506ae05c8e40830b030414b807900ea390475380731d565964a7c87d3111a2a8475641698a9e0bfa094c27b1c81030603a8e8e80ff1344152407580ea01e4060807f0aa605a426084b1025105a603c80c100ea032401b84851dda47147994129819240347998169201d04868af801d255a0874a6340c180fe01d403c8485024204a406080f121923ff429d80631e663f341c2944503320de47b781b114f904a60398037090a38548d584f3025244aa090c07300ea403c090807500f203040c24133832e04ca0c2c4851dda018c79993e906f504ce4949010824301cc03a900f00fe172c2a984bf00ea01e42428eed21825d1a060c46700ff01d4805807f06e6) (ReplayFast.packedGroup 6 0x2234672853c812b009404a9037020e50dc0604107820e025401280c12e1a40da083c095004a01e47818fe9018240dc6fe8205081e4dca060c025012a40dc09080c120ae08141d940b7816e5c2a060c02500f2025481b80c1020d04be3c7853700c6071c0e0971481833c0c82880c10906506427992e9034a40b43eb90a916324162060cf030062414405b80c1227d041e04a802500f23c0c8d787d7102a3fa4090905720a240dc1918107090604bc1ae831b0272018c3818377182504e618d955b1bfa081419185cd1ffe14dc01180650f162bf4a5c412f9e06202482c4107812a009403c8f03235e1f543e68fe90242415c191939f2a6a0144083835c8243009404a903702424fdc0128079012a40dc090804d097a3fa46fe82051d960a7c99182791e9504868288f0309925764060c5bb20b1025601280730182048404a82692071025609080c104d2009403c8ddb025e3f6c0488094825f199c14f857b26463d02090c0c100e600940909661207104860609661004a01e40608ef902423f6c2338607004a01e419180ed05c248d486c902320761f6c1e04121853e5a342338f408183009403981210182520481c4121804a01e4060820529020482094c0d9295d048626490350252134409041299bb6130c23584110a92157c2ad903b1efa445cb5285bb045622343af91df031e15d2060c0c119de0304039802500f204a478280731fd64ae43ea921f0fb2208414f803500e64ff42798123205d04a60128079025204ac9839083111613244a38f0082574c1c3ef87d3235d04a60608605004a01e426484bb02523b0c7968031053e4ae43ec87d52e16208490f848308f213cc0918f3c82530304302802500f212ec19184d12e12157c246884708fa0064094806301e606dc067859f150a1c0caa041298182181425d802500f2123423e801927fa141c26897090abe211c10281e50b9a04e47ff92a11dae05540948ee7053e3b9c4238ef5037a0e141bc955f025e2d92094c6050976123423e802f09925b2c0948fe70b763fb2094c4c926e60bbc1c6970a82433d04085d16b128903060128ef900e640e4264815f206902ce2af83f2812b009403c83232e3501f60eb858e80eb23849db40258242009426085a10129009604a80b300fa0c8c06080750996009474c8e41007a559c40687d910c64eac3b584430216068c20482ef23c504860128ea70242009403a80c1099613dc9d596a5111a215474c41219b5a01d2060c0250251025601280951d5501d60598025024201f2012c0c103be01d406081db1bc2545c2798053099602cc1918485012a17340958e1522de06145df94d7004a136c177813b1116420c96d81c1046a3c1477381af0cda441c8c641859bc2545c2798e1503b63c0a095c5cd00ea03046f09517006e121402984cb01660c8c0648095030a2efc40694d7004a136c177813b1116420c96d81c10256133c0dd84f703b347e47f341bb816601d4191846d22de1314773823b046a19b422b8ccd231904ae24284cb006e20345df8feb20a6112c09541859bc2545c27b90508183025403a80b301820c8c0648037090a0a1c7a685ed064603249978ec2824f130422b40c180ea02cc19180c91e9202cc03a8323019200dc24284f72da216ec7a74095824e02cc03e8323012a03040ec8d4b037613040c281e303625174667801b0f0607041138e8283c701f40c282f703b202540318e61038a51043f18d391d31076606081bb1c2a13cc093865b083606cc260809523223a0a0ddc12700fa02540c28ea719ba0e9474c4185816601f419180c9012a39420bcc02100a24ffc8574127825202560608075064602cc04a8d4b0192049c0bc84c12af201d419180b30192049c689824282f32efc2428037099244acac1888f0f9a08942ef8d1309ee3c9490e8f30824f0c8c0648d131e9502562428037099244ac27983230192344c0938bbf02f206cc26094ef0a9215642308dab012a464478a41799a2605e479f84852b0622346899139232e3d72093c4f3064611b427b8e150d0103f617b809309921184ac182cb1b56437c449800100b22394a2b912b2042179c2f095cd09c6456a060c0fd018206ea07ec0b3090a01d468995830646223406487d32ace3b0a060c0b300fa030407e8e410aca07e4264803d024e04a432d809b2602461c3ec87d111ca420c81081e32881049e05981218646032472840c1816601f407e8e41016601f407e80b309920c8c064803d1ca20bdc23081212a8a1f643e8915522d2239484180c102520204093412981663aa2093cceb04fd03f619180c9090a344cb8f8ec2816701cc07e8eab025212fc03980fd19ca01f474c83230166156409381b127b23a0c2cb83791d5a110c0c2806308b223a20c2c1b10ab21d2c2e78e510b2a0bdca47875f0656070441c934b10ba101a093c0b301fa3a640948e41030a049c031418580fa0c8c339820500e61884076834a816703f474c8129097e398410f8e4108ce394433382e30aa602cc0c28062816706cc059801d03b1087e07e807d1d3204a40d18ead0886119c5fa82f71ca104a607e8e991d4e13dc0d381291d590766956914283231d7c1154121acb253e207ec1d9024201d40c8824501fa018c191848500e640bc23380f121923fac2fe829f1076570a0ecc12100ea064412280fd0646))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2d4800719ca034474c40c18aba09f205bc503097213442a985c92d2646c4a78875f030219648bc406586f21942007ce3303424762003c065004a01e404a80c1021a001c05b8ec31e0a014c98389450cb60b2c3ef84832272488c3898f06800f0434060802500f2001c7a0903910fa009403c8dd5012a012c014932305be09249604007a86e0434060802500f2001c7a09035021640e2003c10d0182009403c809527ee001c097848d20e656ac2ef85f90c1213fc0078def00523d22007c4c9004a01e404a8139053e003c991854f28f20bcc78d4139804a01e404a8f2d1b220e947eb412fa7ee009403c80951e9a414c7f58035053e529424190730bfa177c328902e800f009403c80950dde04bc32d848d20e6177cba586790e0617046f780071e9104be37780951e9a414c090c4cb1c6640ba086c06509a2043405b8d0b1a0e048478084b908220c22090c0650182043478282810129043626880c1004a01e404a810d0aa613048d586ef00f6048481c8ddb22fa3f6c90b841120f25a4c811875f0b024ea4a194121a86e04360608025012a043481a82a720710436268804d097a12349fb90730bbe04340f285cd01b24a84b6490bf277210441668969265223543ee8dc4821b030404a807b08224ca4702837d1be903060608553099e043439d80b6821b174c060c065004a01e419180950ce603040868f0101da04842e68f070e261da43bf8ad282433b0c26580951dbe38cc77a410d8182009403c809502423d0481a8053099604bc17791f91fb60a7c81d87690b765a94446888f23be44e457b87cd2632097424f810d0ae904be26580252aca420c445862c82430254026848d074241ccba685df1a5637d426593351c19034604a84dd111a477c89c86ae818301940128079012a0c8c33980c1016e342c6838f0101a214dc08385cd03ca1234267955b249e1e2c0118afd10d1041e6c992d702a1034604a802500f2019405b8edf0e063c1c3b4844701a23b9c14f832f107245a489c8893047a4c62068cd9309e6066c0a196cc818340640128079012a1bbc03d828d206a1c0c3d88fdb02420a7c197883922d244e444984dd09324c6481d4065812a00c404d87d922aa025c05b80c100ca12e4ade85030bbe4fb4b494065804a01e403280950062026c3e890830ce6038c846905b260e3d3a060c0950062026c3ec9155012e02dc246916d0062019406086ef01a2255c7a440d1812a16f471895451e9d03062e68097016e1234267802500f20c8c03280ed012a00c404d87d50f9a1f4484187d922d2076c0688df51e92556c33680532aca20c406082ef03823f9c0278d93245651ac27f850721c65312068c097004a01e419180ed012a00c404d87d721521f543e687d121061f648b49155211a3d3c0608fed0fca40c2032c02500f20254018809b0fb223948aa8097016e0c8c246806504a2013c30685b5251211f425380d1025e03cc2e6935f0f0a057c32d93ef2866041c264869d0dfe0bc409c415f812e02dc032848d2512034404a8031030a414a097c4f3004a01e4018809b0fb245a409796c903ca17343cd82ef0a3a4de4195412f89a2009403c80950062026c3e9888d0faa487c377812f2b96041c38182ef01a6050c0f792111f0904beba7905281a3025c05b8065009e1234306847d094e16d428384ff251200c401280790646025496b80d101e634ec29b81db0de5034603292d7012e02dc027848d0c1a11f425484a7251216d40128079012a00c404d87d922d2076c097908d1bea054429b86ef01a25aba097c0950062076c2688e0d20aa04bc0a840d19aba0c74268809706460bbc60980d12a9e07bc0fa9421004606dc135827727f211a2032c097016e009403c80950062026c3ec916902be019437781bb1fd65844223905a8377025c01280790646025405b815f00ca1bbc246803101361f648b4915522da07341778c130382071c82a8fe7088e5842032c48d235e1f648aa81bb22da14dc0f285cd254200c40e682ef1ffe006403281db2652075c25381e72971076e6f8908d1c11075e0118019091a19ac3c585f925a90736018937303c23f9a0ddc48d1fd64dcc1778fff003206ec82984b9267106ee0188185a11a416a0afc4d1012a009403c91af0fa622343ea87cd0fb223948aa80b70ce60c8c264865b2e3e4074ae584830bbe16e4911810705de057c07980630e0603447f3805123ed057e34c84d103ca3ffc00c847d08fe22fca62851b0f0a1a7430c86c70c99041e9b9815e81830a7cb088437018102de0128079012a041c6ec8dd51df246bc3ec87d110c6420c05b8f410482335c81c82ef0492470c81183dd20761d2447540b7812a009403c8ef9235e1f5c40a87d922d200c40838251064613440c29039016e120c0dd80f300c640ec2e084472d5e0cbc177806d041e034a0ddc31d1bb6375c0f2903b211a40d457388f8816f19cc05b4185a35e1f4c44687d911ca4554264865b203a057ca1995cb05e21bfc09c869d0f3240ea0afd01d235e1f648aa94330dfe23948b486d106520a7409cd4652b99041e01280791df2041c7ed4121888e40ea083d1af0fb245a40e69610818300d4265805325b63804aa24095812a3aa404a80251d3e520404a80251d3e03046778e82818302540128e9f0182598475340c1812a390403992b90fa6) (q (ReplayFast.packedGroup 6 0x17a481796bd20b504f60009038827304f409c816d8192001c0afc04505be58543b0413d8272032432d855300c617240af816d1e7a3cb46928d29088245dc1d188d711b213cc90f881f236a55f409e8f1a82db0d9417b84c909823f5c6c8844119fa523ca1981c50ebe3dac0b5c1b10b29057e32d84c91ffa3f3479985e922ee5d2c46988d72106487c40f95c10e86002c10080ba8273001c03d80012046400c6ed8dd5092653747a08cfd232e40ea07ec0070272021c012800100c63c147768ef91a0a34240648b931d8603f417b84831fee0144ab290831116553209cc08701a300047828eed1dce3be468280c90d3e3b0a043c007010e0344090c0e501d3130448b40d1810e009406880071a1601ec2e484930572011c8a382d9049247d4014860b0bf659c40b589dd2a2a0d041a140d1800e0ae48a382d9005205b496e96a8810f00940318007010e03940408ee72b763c12043c025000e29b4043408f8002408a043c007058e018c77a80811dce17a478296e727de120c46b808d243e207c09d87428103000477c4025800e000402b80e9004900a615c8047228e0b64b624025800e000494680568003001c00080730052023c04080251e96017480680a1010e018c267873920b1021e0908025800e023c050807b0002018c040802501a201742848df5010e3f9c097d6ab10a1021e00380d1011e028403d80010102018c04380250a12134c02e92b90fb21f5c8b48815032e550448d905481a30204003808f0142018c0128029224a3d22043c08f0102001c0508063004a023c09780068103001c000808129ee001c04780a1010200a403d83b900010206003808f0142018c8928f010b7a00a4761807b00020174b5584911a160af4b7481c103e63b4c93a81890a9e462c09d820b262a204a014c007011e02040008073224a414409c8f03099600a2040c08101a2132c01280872a82057a060d4c50181057e81595031b990206040813981a200042678007011e12f4050807b0cda112422b8d6b12961c32097d12520150206265808f000201cc003808110cd043612482df0de10346003808f016f0284031408f800e0004039808f283a04347a5408f80023d840008073016e04347f484cb01a2023c031803b033e1c0cb654121800e0004039912520a1047e33c84cb11ba455445888932a0202740fe84dc821b034405b8007283a00047b0810d1e7a3cb40d496e503ee1f5c031870321524a1408f410d816e00047b080d1021a3f5c01d82be821b02dc2658001000e047c0fb806281a302dc003941d000201247b080d11e7a3d2479684b9092200ec89386a108f5034605b808f00c600047b080070996449415440b7811e021c003941d000201cca1e80631e023bd478181ab1d85023e00081f7000d021e89280068003001c892808720a6021c00080b71bea12ec003972309a2023a05bc087000202dc0038df52e461244a6e40b7800e0004a0e808700ba402c8288f01000e0284031902b0d1611042fa819d1fce0bb45fa94130076096417785df1996449c1ee8d84811f1ab42274087800e4dfc047800700025074050870300c6415c01280871e09023e05b80070002507426480a100c6023cb438080811f0004003941d01421c0c043c0d7097a01740248491224e022404395ab0a5a18f45684081800e02840318ef51c663c0a014c0070142202a000c00120a600047a48001000e00a4040902b019e001c05080d1011e3f9a068c65b0076461c3b59054810300040148007014250f478040298002001c031902b00523c0404080cfa6fe4142040cdcd0fb245548cb905480530004031902b000e0204805844126fe020480582f71bde4144014859d198502de9bf80068003001c9bf8001012b001c0318079a5620282000c0011e9a048482b400180f216f40038095201a3d2cae582f7111a224c44587d300ee45a4841944121320144000800929823c0c0cd848f263e13cc08b813b03fe462c14c832c812b02542de84bd000e449c2ef974a812b132404a96871d85025603c85bd2b961324b438eed1a0a0f8c1b4407980f2001c7a696d3287a3c1203cc079010350f40034079a58a13242de80792bb23b9a03cc4c90b7a1374446913900f20ac4781407980762042012d61d0fa622342de84dd092e126400380492c3a067ca914007804a001c74f8007016e020403c8ea70972131c2ee4079800e16a400380d1016e132c728808100f207940d2884d012901e6003802500f2034405b84cb1ca2131c24b8097064603cc739961d033e1f4404a90810032566406795bf1cc1025605b8499092e03442738094816f020400380b72eaa3a9a05bc0070b52576406840818102009403c80d1012a001c66e8ce11d56394412091ea81030204264812e810304340688007025e02dc0408181034a56947534081812a034401294130cb602743ec91550cf61bfc3e886fd0906001c6708cdd24463a9c040876308ca118c44b887b091102de08685b901a2025400387031d4e12e42a98503016e46c4017818108f6120c37e412f800e3aaa086c00719ca217c06840c18b6616c42ad80c081a3001c72080d1000e042e6718cdf2e9903460038cdd012a009403c8eab01a23a9c08585b9021a018c86781b31ca233f42818744821b042c00396b08217001c755809501a23a9c1a9974a81a3) (ReplayFast.packedGroup 6 0x34401580950996045401e88111fcd0456003800f289a3b9a068c0d101ff00ac01e80950996214c00784bf05ba001ca2681f90ce608142dc85c11c1a14ec22d86c5210e05342fb93910eea1bcc28982b70369038e0c6809481a3003c25f82dd000e513404a8673040a342c78386c52862053430185f71dea1dd4379810f0a260adc769402b812a05ac015408180023f6a015c007001e5134040402583460042007c007001e00ac67b8f4b01a200ac012803d001e20ac82c4025801e001c0158cf71e96047c06880e3004a003c81680070582132c01590510b7a06843de960b09ee01047c3888d111614c44379083027611d4b2291610bbe46cc0bc4025804a003c003802b19ee0c8c1028dfd01fe3e1c0b2815e81ff003c81680250aa6130407f84410229047e08f8007005633dc0078f4a823f03440078f03001e001c01283230142047c828819b205a11048168127a0b21db410b411f801e40b40cc80251fd20de422084c10aa6172407f81151f0e04e43af840d23ba0caa08ac4cb0a56009207fc2f70962415a068c007038e0096012800f20190096003802b19ee003c0128f4a80f707149f84025801e00ac012807b032e132c01e90590b825b2a012c007004a124c06880e2804b003c806802500f6001c0158cf7001e3d2c0cb8097000203fc262905112a23e1c82c89290892415a07fc0070056003c0cb820520b224a407e9056804b003c806807b004a00ac27b800f205a16f400382ab0906038c0728327001e001c7f483bb06f22ad42968ab2804b003c071802520a1038e0078f0280f701ec031401186f200f4001811508de00442ed407b800e4ac4007800701423e9a015c001206e003e09380ff001e00acab387d7102a01ec04b83231726001c67b80e3023e3cb4b22813b032e3d3c22385c10421049e00780ff0056001c67b80e3024e3ccc09781cd9ec23d32097c19712523d3a093c00f01fe00ac0038cf701c63cb408fc5e91e9e4ae43e9888d0fb24554adb96e081ff003c015806300f7000400380b900ad00ae071800f0056047c09380ff000e0c8c05080011bb6017403d81ab025e40e20d5c1ab013103fe0938001001e00ac071811f000e01747ed92b90fb21f5c8b4881509a2065c07f903a83571f4c446800103f640ea093c1cd0055047e0008f408057038c000800700563d02071c00f0996047c0d58127007a559c980880d0fb21f448b49083039a5a1c4158195090616e40038047016a025c19180a101de01ec26580e305823fdc02880bb2aca52a40e082ef24564a8434183e91f15038e241803d000e011c05a809706460284077807b0996038c702855305823fdc9ac868300a202eca5481c1281a3e220e6c007038f0c8c05b41ab801e047c2658127007a4c0400383230142018c4158703016a025c07795670faa43143ec91550646025c7f68e071c1617a48bb94691956197432f84f509f21dcc22082ed1c4d065617b944104060caa093c00f0072047c0078007064602840008063105640ea08fc00f032a047c00382c1016a025c05080ef0002400c7d08db3008e0d8c26595670fa2420c24981610d064d6402894a901763dbc0e0968e823f065400784cb023e02e403195670fb21f4c8aa888d2dc2001c7b091470bbe4fbc82d411f801e00040038f61228e40e42ef865b024e047c0314195800e003c265819501423e847e68789257106560038363001e049c031816b007a132c4088957024e018c0b5803d032a5d0caa285c120b603f40034195800e03f47f5818d832e24a47f6416b899600047ed884f257104e6260855902d5034607282e50c6d00965368006801f001c012813901420634064806301a206540d581c71e7a16f400741c7800e028403184cb2c16223443782c106e246220d5c0c903563cb42f481c709324c3a0e3d3351e9d06ae00380a100c6132c719960b111a21bcb508fd6832b001c0508063032a03247a484cb035609440e384dd112645a40e6905307d607620e6c2f70351071e00380a12aad06ae2658fe720aa5b844469139259e40aa0cac0c9000e54ec80581950142018c2de960b111a477c89c8ffd1b4e11bc3244195800e02840ca40d1800e04e40508063004a06340648001098a2e4c7808eed0602582c761888b12b6420c22480d11e0a1d440b041a9a47e40aa0c6c007014201ec000806303523be46ed8acd00020e1a0c2c001200504e6003813901ca06ac0c2800702720394022832306c650740128001058e4ac42498063212602249b893592e7601440e38703039a17a40c681f103ae3c6c0cd854f1141075e0288b031eed06363b781a109ee06320e6c007283a3cb458181f11ed5071e815800701ca3f9c1dd813b06f21d620ddc4f7043506ae172826c830b001ca0e818503564ac40318e33011d06ae01281a9800240d20c2c00109963d0209cc025024e0204780806309ee066c09c888d23be05b6a2d8f068273001ca0e830128c2018a093d2b1000d021e36b86e30c2e52d2012c553010e133c093816d004a04e40408b93010e01ec6858007008e154c2e482c1092623420b6c025027202045c982ed1dce3bd42f48379154e4ee45514139810e0094003807b01fb124c36184cf0aa617248d0966903aa1894311878f0f2641e4a16853e810f009404380fd030a04e40b6813c830b04e409e80631fd6))) (q (ReplayFast.packedGroup 6 0x1b0c16384930776021cb9d830f06be10a435d84cf0f5a12d4294416d865a04f413c85e925e221cc85484f725620bc40cd816c80d7189403540fd8646106407e4213842609721eac0b507a9103e3808342880f1dac48c43f18ed60d0a1f7c55907e50fae90f921087c74f6c463418983125bd4455820c87c3111c3b496cc8397196c17b84cd088248fca478839106e072c89c9083110619ec8cb93ef2132505c81085e100b2592c466861e87bf082cb7282ca87ab013c309874e87a707041ee9158879b22bc23a417782ee1f7ca5440758cce0b8491a90d904924f7c2158074878f154480843c58bd256d4a34438d871a0bca1e1c66705c610046c040b38cce104405983c284fb1cb413e43b3834e0eca103c2dd040d097e2a7825e874b110c1d243c385c21f021e0c6e90cc10efe375859a877309349e6422b898608aa0e9c55b03a50ece020893e875312343c541238072048a1d2c1a709ad0a8e26882a2872b13dc3584393830a4c1c0b5438fab3e1f643ea8821243e0e2e44c8e2107150e3615380b904d50e2e29382d6871303d407c8faf03f50e1e0d1827b2b3e4f4400842d780760b5a1c1c143006b00d4029829f22890df626083850e2a1c6c9d942958abe0a52130c29f02c9046e1bc811b04c10006000882286f7000435943778002243a089c00102250dce000906686e300042e143698002339a1b2c0011c2d0d8e000906286bb00046744355800235421a9c0011c310d3e0008e1086870004814433580023432198c0011e190cb60008f0a865700046f5431d800237a2180c0011f8d0bfe0008e1285fb00046f342f58002388a179c0011c850bc60008ee08597000476a42bf80023c3a15bc0011c390ac60008d768557000469742a98002171a153c0011d610a960008ff085430004825429d8002419214dc0011f890a5e0009014851b0004245428980024012143c001202d0a160009012850300046dc427f800236d213cc0011e1109d6000905c84df0004707426d80024182135c0011d4109a6000903e84b300048194245800240f2121c001208509060008fb2847b00047a1423b8002377a116c0012081089e0008eb2844b000482f421f80023e8a10dc0011f85085e0008f1c842300047c7420f80023e42105c0011ed908160008f8c840700047c941fd8002398a0fdc0011f0507de0008f7083e7000482641f180023a920f1c0011fc907860008efe83bf000482441db800240220ecc0011bd9075e000904e838f000475741ab80023ad20cac0011ce906460008e90831b00047ee418580023f3a0bcc0011fe905ae0008e8482cb00047cc415f80023fba09ec0011dd104ce0008ff2825f00046cc41258002367208fc0011df504560008eee821f000468740ff80023d52071c0011e4503460008f2e816f00047a84095800234b2047c0011e8d02060008e5280c70004762405780023d4a015c0011ead003e0008f34800f00040508fa28003000404a80d1000e16f40924007816e018c007807320a50006000808101a2001c047941d092607e4031800f00e63c1402284c32c02035c2d196a7002a0c9c2fe902f08822aba000c0630056003c03986730002001c0718ec9069e513402b40d180c6003c039813c816f003c339820500e61884047c0630056003c339835c8103018c0078073000e0204a0e80d08103018c015800f00e6001c764944d1e71018e03180b7007a13240408811000e023c0079381055102de04081ab00c502060038081283a02da047c08108ce003a040c00f000e4e0404a8063099200ac79691bd2781018e003800f010203fc67f802b1e921324003800f289a0284031960b111a21bc8ef8703000200ac7a084c30336023a07fc007001e020467f802b000e003c040944d0142018c79e81990056001c0078081289a02840318f331e7a11042e48f4f08b217045628bbd0146316a040c0070056020419180a100c63b0c02e80011df2043c78087032b96224c8b4888d23be5154769869b05de48fc77a4081800e03fc040410f801e19cc10280730c42020207fd41d1dd9038e003941d0142003c0398cff1dc9034667f8ef081033b0c015c00f000e4e040158081012a132c00780730002414c81c960b111a477c817892720b500ae040802b012a07e4007807301a2172429d902f0bfa0e14220905b08b20452068c00f00e6403a047d2f109ee177c0c885788103023c17b80950102132c06884dd112645a491f902b12aa40c2068c5bd2a81023e04a802b0102023c265900b2c1622347fe91df124e4042047c081005602540c282f70996000481a960b112645a491f808e810300ac04a80ff0102038c068813281c703fc071808181fe00ac04a80010102034480140ff812a043c07f82f7023e40c466981fa823f0bdc2658441247e523c41c883722d201dc84188932132137400482012da9043e007802b1dce02540fc8fd7021e24747b5410f812a043c7f640ff8056025407f800f1ffa07e42e4853b070a0de4808845909de04562e08c7e81ff00ac7e640d18ff24ae43ec87d122d2420c0ca402b812a132c00780730056034408a803d1022414c07f811581a2001c007944d00e63c12068c02b012a132c06881150086047c4089055127640aa08fc0d1000e003ca268f0109960254b05888d23be001c007944d00563c1c4938ef4822b) (q (ReplayFast.packedGroup 6 0x552497740a5834e096405280b500f201a410e8223099a0a5c20b82f71b35029605a807900d20874111805300723514052811904fe0a0412883fb2acd069e11184cd00f208bc0d292e90fb21f444319083260e4abc17781a705124d34362939905ba0cdc0c6823f07ba0d0c1bc96bb0bb5069e117807927a6177c97487d508c2088c26687d121064abc177930721020694a9681c1006e014c01c809303b6173436283370cce069c3da81fb28065312117c25908c2088c266807900a600e404981df07120d0cb5187d121061ecc98392af047e4e6c0ed4223806e07ca008c01104590826b9e81d083cf1b6437383ed0ac1075636c83be834f03e49728e030f6d064e0d28b1280f301e40f84169a83a05a20c4d41d03e1041e10d827904ea47ac3ea921f044a196c0cb88f30bbe032412280490072081490884f325d503f617181b90efa0db2053c26928c608b2041d1b51222472201bc073054200dc053801101fa073c1a180830fae42a40c98097037a211c2e68073016a12340838223034e1dbc2a7857709e6007c0c491db03a90626076818883ab556c2e684cf0d8659a40ea86250f261e3c1044107891a0d0c0e785cd099e01cc0278d930c1a11f425391a307420d140f3810704ee1e3c2d6877f080e147428d8bc915fe2f7c5b983ff00da06aa111c03703f50826a5c83a8839f028455b909e814f029c0f08011009a03f405080b50742062e0ec974c83130bb453c40a78022200407e85cd0d86143cba681e0806f01cc07e80112cc6082401b84cf0b9a2c340ee855f254216cc3c780a704ea0a5c14e92e90fb2218c0838343074a0a92053c18b099e03f40ee85cd0abe16cc3c792a1161a02d41048097006e028407680112cc601cc08380a7068500de00880fd099e17340ee855f2a2200dc0e791a70b66144c0b9c78f02bb0c8c478848d0d86556c95e8e6d2edd05265d5837f2c0608da07ec6ef00e60a840a480fd034d05260088173002205240ec831d2e990526104814900e605741968115059607140c482be841300441b581e0839f157c43b4173856235cc0b9415d8022064c13c834f04de5d320a4c6ef029205740d383bd03f5069e00884cf0c5e077a0aec3430292062c0cf8565012e01cc150961d0fb21f5c431881503ae4b1c1e9815c8317077c47b80108293004419188f102920ac40b9d74d05e105260c58173029200442b28cf9064623c400881f11b9e0d54ba641738292004425e84cf02e505260d380b501d601cc196818b0aca066c0a441a7802250f40f0418b80220c8c478818b0327133c3178010831709e41a7974c82f71d5c994416d8686140c25c928908f205949dc85df071e0de4002816780da2ac20a4c1bf076a0d0a09acc5315762b545d540b984460d0a053c2ed0ef1029608c88df0309021622c8377154901ae31e9536802301cc12c8011054100de0f594ea802301ac042809700d2004405c916f03f200dc03482fd0656026c3eb90a9014a077c27b93d3271a069417281490bce178410440a5806e02e40ed809b0fa2420484187d922d21f5419582fd08c2014c04983890f6e075c1a580a5031607ec48387cf265a48a40b385e1027e051c0e79156814b120c1c480b901361f5490f87d12102420c1a5818b03f6059c0e080a508de0fc465540a587120c740ec911d022e078c09d8844802301ac042803700a6004437781db27c2050c0cb80990fb21f548b488630f9a01bc14f81e3014a0bbc915834307ba4b1c0eb40a580d25abc9d54011816a09ec3778143032e02643ea921f1ec2078c0088342810b05b403580a5006e014c03485cd03c2064c04280a703f62c941a140a7a7b6029a042c31d09ee17342678461012602d424182e5014e07ec07c854f031e15dc440817b0cca22a445685df03c60dd484190810f66487c02592d702ce08fc08b81c104e604ec04282af0a2a04d442d40a783b615942af81dd035a079c0eb844906861dfc11c80a7034e110c62f4193890e077a052c06903c2064c27b86ef03b6050c965819b014a4eaa0c9c4cf0bda077a0b6c16d00d6064c0f08323059e0d9c27b86c30b9a143c11781fb03ae078c2a7818f0ed205ea0c9c1e100a61bbc0a182df03250b963b493aa85bf066c27b86c305ca0aec0eb85bf28b60b7c4568497243e228434b800285bf1da42df945b2d9a22a421b908326420d620b6c16d03bd08be2e680e70d86133c17282bb122e4d0c486835b06c2129ca75830a841315e42bb82a90a9a152c36a40a58b7e0f82035c1f100d60962043c4590efe2f12035c08700d60a8405280a10dde077c07ece3103ad029615080b9014a086c0d284f7294208ba052c0990fae42a40cb81df03ae13dca2d406b810e03f405086ef012e02845c98099032e1f643eb9169102a076c18e81d90aa617240eb8493088e5abc19782ef05320234979813b00d6082458e942c810f021c0f0816d014a0a82093c29705360d0c220812704e90ab6220876f0811029605281df0327078c06e8342821b0d0c3bf8459080e46ea052c0a103260ac46b9821b06861dbc0d3866d23f248dc0868319062a50b416f82c12c8a47248c480a50e321e045c0425d8bbe058a0c9c0450142076c0ef831d03b2066c1a1844105be47e4086819306320c5458f9471055a47d20b6c5d303c1021e07e8f6102da039402283230832) (ReplayFast.packedGroup 6 0xb8c261915d170e02c400e809280f301ec0f8807903c50266285817880f301ec038944d00a20ddc038805100f2520412c407986860de4a2682e309ee01e2049c20701e101ee0388051006e1594030c0b527b206e417590c90096199c8fe92350492018403a8303067205c49db802d0736019a030d44d00c101e622c8c4d16623162036c5bf275501960f392bc80b30f3428540518016078401ac05103b6019401b85cd006a039c02c95c5042101662e680e7006e00d4032805900a20b3c111834301ba082c48b84a3094e0d14254804b0ede196c1aa825d051501962a78223099a016402882cf0126063c1a18b25090604dc27b846127561db42bb88811152177c42586590cb6105c26186c505d21a4201ac0e703ba06b458d8035085e5312028c3230142016401b81f103e6024c05a84cd260e1f7c89c886f268a4bc42ef806503c650d415084c305c601440fd854f031e0cf2032d13900ca105c32d92550685019602583230e9d016612c800b00b2078498893f700da01940f18e1b03b5019601b828727ee12340999073053e177c032834280db00dc005806d076e0cc2036c07129024fdc152806d009a12f4983829f081e1f7a038c00b03c101b6988829680b309640e781f080a306b48af86bc806b06b4a8986bc8053027483f9432803f48248cd8002802f13f4b8840118a764ef2005c00b04460bdc1a183f703ad002e01b81f30016007c377400b8052106400581db01321f4484184cd0022078c86c923504920bbc18283dd017a586c02881f103b207ec02380170059002e0ed803504a202643ec88630052065c00f8097016a0d0c1bc806d070e002c16e866700e1002e05a8035013200a41a18387028a0de426687d1210607243ec882100b6004401c80bb017e0cac005805905f643a4a02825a80e307040ff922705aa009c6bc406d832e007c04b80b5036a0b745ba837f2c0644d41e4831e806b00d412c4029806a0964008801f012e02d404c87d922aa01b4150943500e215440ed827b02f206ac2418051016a00a2038c01101321f648aa87d500da0a84a1a8009243e065c01c80b500e2179c03c827b03b501e6237828d022e047443d81452c8d01c604c87d922aa4fbc150402980524fea036c4cd01321f4484180bd05de00e40cb93f103821f5490f87d910c6106400880b500da157c0388297054e09ec24982c7068601e4152802506f204ec0ff889d080901e6163849306a6451c01492cd0bbe17ec305850d23d24f4c1e0827480e302643ec9155286a0d0c00883c70686154432d81ab02f2451c2ef917e80db133403c8211068615440eb401180da00dc00f91af0fa2420c008814306024c1c10f4011806a01b48d787d1210600443ea87cd00a601a401c80710232014c8d787d1210600dc84c81f280230044983828880db01b401a8011003e09040a184cd012e02d403480eb007201ec13486c505ba026c02987d10faa420c3e692af28ee01ba03dc06d006a0a3c008406d803e025c05a806901d601ec052829b1b0e059416e827b06860e1c1bc806d2bc5029603d80b504f6007c04b806901d600dc0a180990fa21f54841921f0686009405284cd255e0bbc0f190d9082d02961b18d87026501ee2308053003e00e4049807b235e44742f487d90fa21f5441087cd243e02940cb814300de042412940a5806e4074180407b803e1bbc01b81f30286014c01c80990faa1f3403782990fa2420c05a801f012e01a407584cd255e0bbc0f182d914de44641ab4035806a02949bf81f080f3065c01c807a806b00dc00f803900a604fc0a3812b032e050c01a8133050e0a7c1094035803e029409f812b0286051c02984bb006a06149f0848300f100d600f80a5027e04ac0a1814700a6426401a87df0fa64ba4b30815e825700dc180812b043d051e09f80a5006e0f5209fd347014b0a8405282228247123425784a9265211ec3aa9714814b029401c911f0685029605281df006e007c89295bd0bbe048c11394150329048e25c848d0a0611ec00d95bd0c1217e400f970d006e00e40298123026605940978125099a065c9f881c1038a0c24b4989390415048e00f8097016a449407591af0fb21f54410921f09720d0c0b68143071503de27f9710814b007c14d8275224a0a9c0a184b9091a070c03cc38f0685007e1a1801f014a123403c8069012e02d40d3821d0fb21f54410921f027e03b414b80f727fa33bc25d837909e6141c1c58123070a059a09fc223099a01e4052801f034e08743e8908325b6070495782f905de1f5490f87d910c6208409f81f9159e1234117825106f24d1c1b282ff029209d425c85cf2b7a0e2c2ef93b9028e44a400288b700da0dc4642414986a60de412881a3091a025c2b2876d0efe102c1ee85cd180605240de81e70abe054435f817f027603d416b422fa68e4b14152421d891a4ba4acf80f7268e070e152928904e9069e111812b00f104fe00f80a50386404207bc29719de061200fc0a50072088c03c80531a8a007c1a18551027e404200fc0a50446196c0fc803900f2014c6a28acf23d61f648aa8343003e13343e89083255e154417c886304da5a6c17a80f6803f123425c85cf2b7a140c2ef85f90c12007ca66867c827f4b140bc40f7a5d21f5490f87cd0fb2218c0d280390ede0de420681a701ee04fc16b41a7889a)))) (q (q (ReplayFast.packedGroup 6 0x19c07e846a80cf03e40ca819b008213dc17992e902fa05043ea82010fd501860018081031213440f7855f00c20084857846b037d018600180810abe1344acc846b01e5016601193b08087010c11381c700b20bcc2018003010201641798039038e06942688cef2e1205ac2a4855f2dca07f43e887d50fae03e46259081243e42a49fe84f30aee0fe4a5b40598006013425e808109a20d741b496ec8087042c021800305e601cc0c88081038e06ac97487d910c60c6c05c918e8087000c08582f300e60a9c04081c725a20c440ca819f00860a0c0d583dd2c3a1f6443192c70685010e00181c702160bcc04092d1032a067c03982a703fa3d840d5816b127a5bd201bc00309ee08f2012c19b03060812005c00b050a000c0e3941d016d002e19181c7004a19cc32d8037008e002c02e8cf70142091410d848f2cea09e4124802d01ea065c02188f323d600e417785df0fb21f543eb92d308fe45a490f8815094613cc1a180d5022e11040e091711b95010e24783230142086c023819711e642e42ef82990c9d00de33983230d3200dc005826f069e02840af827904364ae43ec87d522aa487c9f785df032e010c14c82b5059242e417783aa808709e4050821b19ee09140cb8049092611fc27992d3094600ec1a7826f00ba022c09d814f02ae14cc08b8ed70ca6041c07a80d5020a49f201bc0030ce602dc06b805d008a33dc0af8245092641cc04486fb0e9a0d0a012c003016e071c0678275048a010c06b82792ace1f648b4803701ae09e419180a10436559c3ea921f0fb245a402c81a92702057c13c83230142086c02e8197007a124c1778325037e0d0c0008ccb07ba074400e808b0276580c0128b9a80b317d41a140378646028410d8299006e0cba021c49300ba05840af80430532017467f8279217a0bbcaf6404380860c8c050821b069e09bc903808d04f204ec0a781570136065c3eb88151dae0f5c0e0913d0685014601181d0806f111c136400b816e000e00181df00e2002c013d43704b1002e11184c10016014494981b31c2a4834279875f0746009c191803680a3088c3778343004e072c005402783ae076c0388027286e09642e492a914da1bbc0f883430286009c03884c10016088c32d8445033201640fd81b100a235040f14059838a4904497403388b200ca028d57d027213cc3af83c4806f4644005803702660e4c89d9432806706641bc8b9901463132009c0511841002e038800b0542004c013c00303bd004e2618037016a009c01982e30cce4f5c058915f170e007407882d1254e0c841d68faf0b9e199c17193d7003a2a4c2618013255a38aa029c459173100ce0d881fb06860de4128803505c600cc0d881b3004e02d40e281db08822ffc8868c4c806b4ee4b77822a806706cc3774027a97600cc01a81b105620ba401b83230832130c36283e50d221a4c2fb8027068d00d601994bb05d20c8c20c82b1006a172444f403585d2130c05891d7003a2d9a013c027006900ce05a803304a252040d884c32b8a081c013824f006a08ac0a6853b17c100d61918419297651343bb87750b0a162c1e086f3075e0e740ac854080670d0c0cc837905d252ec261825123ae02c400e809306fa4e641a08ba68017078c15080370006002c05a803504f20cd408784bf0cce0b84019805900a6181c34a40598b9e436491a842b04920b8437686e50bfe004c9dd862b052606bc1a0833f244100ce001800b006a09e401b90d9016a00cc37288ff0c5500ce01a800b000609e4087833500a61724019405385c2199c3bb877528be1bcc83c9710806748d417084bf1c5600cc1f681b4809703bc05080ec806b00d4864804b006e02d402980e700e9014e01b8060806b012c01b80b5006a048403a403585d6012cb0a93d90366432426180b5043203c2019d0790aaa41e4308807c80271b9c3378d80801b15743aa83f28007000c03840098ffe1092001c0350dde088c001800900f5000e0fd807705b60d0c377800300f60034009826b008213dc06e816b0096092415d82710bbe01640d5401380ee0114072803304450036377800300f601a4111865b00ee0b6c1a180b500de012c12482bb00ce09c2001c07b06861dbc03b943d0dde068419184190446159424681f100a6000a004c009001a133400980098a9e196c266817706de002440194c880ef01e41a1803503b60a8411182150ddd0146b7793b90d29004e009933a80670144038807b006619cc2b282db068602ac3b780770576019203bc07106864c24037c07b04b203740f14065952e46248e4816f0e32158c87a878114ea2b2c0ff8a988067196c984834304821dbc06e816505760292001d30905b656ac28384f301ee41cc0268343099a4b1437d800305320ce4019835d257a47a4a2440338bbe00cc0a1806f0f961f2403b881d2106046c96d812503820192001c5f9258a03dc1a1855f006e02ec0198143017a045c00180f506f223bc09292bd23d20fb41dc82d302fe0c141a081eb1fa2439205ec5df0cb656cc3f740bba58a0d0c339816b06f21dfc09a40678bbe0d0c0d0876f0576182c8e4837507020e6c1cc806704ca058c33b80f504d60acc46b40a584ba462203dc2a100f30144111807b00f2029437781e30706076a052c0510dde01c4a4086c50a02177c1a181a103c609640a182568127) (q (ReplayFast.packedGroup 6 0x8ac064403d89ee0962016c4eb0059000e001808e8067000c040402b806600ac002800700e633dc08f941d014209040cb8343000a001c15e81c1063600cc015807319ee047ca0e828904d20284120809d0fae20543ec88630882253c8c785b907ba0ab420482450ebe1ccc2c940078066001c002941d014200f40df40458eda0afa01ec045006600f4002404586860014015804519ee09a4070822c808b119c00240378c520962003c033006e0014a0e80a105e200ac08f800700d20d0c0cc84410096002c27b8bbb008a04f41bc8535173901160028033006e00ac022811e809700140198037007b00ac314811e806f012c1288007068600dc01e800506e6027c3ea90c5243e1f64431882119ee016c034805700160de41d283b309ee4bc408e8b9d0bd6179407d96ef079e2f545e987670e3e3d9c2c14057800a18a401b404b806e00f4002941d01420dcc04f87d721521f5490f87d1210233dc019806900960594233800b09ee0e545bd814b0415012e0028037008b4e0467b4037800e0d0c002941d01420dcc0158069048208b42208039013e1f648aa9169008a0634023804b001600dc1ba83e7065e0bbc14c90d9243259ac134404ba702029a022c373000e0d0c0158039013e1f64431806906f200dc00583a5048500de1a1800700560014a0e80a1048211041b98039013e1f64431840d0ebe0e42003c005283a00ac1448cf700d2119c005800727020612003c02b000a507414484f70066028467b8467037e04540038343033a01ec5bd87d10faa1f5c0a59081243e42a41ca81f6806700140198cff19ed00ce0158005047601740228427159900ae12a931f006600ac002972300925074050937f092211ec23f84a30952177c02b8165027a067c04e87d922aa012c01b4057800a0124b9185df26fe017402f810f065a018c198805727de035446988dd210222c40fa81c1000a043c02b941d01420bc402e8923049a589c0cd802d02ea4cfc1ef4063800a5c8c024810f00ba018a02fd37f000a5c8c024805e80c70c6ca0084fb0795017e2ef8005283a028495c87d922aa012c02f82310601017e2ef800500ba017c9f782b700ae03540e0806512460934b13802d02ea018a032c1c1000a07b4031c141041d017e002805d06a6015c06a81c100c607b402f4063838200141a9805700ba248c1269627005a05d402fc1410421015e02e83170626248a025c00500ba0c6c15e8bb900965002019c02b224a0014b91804900ba01a4005834f09a60af4336849108fe00cc025c435079500de15293ef026500ceb91804900ba5004061813100d60222015c00500ba452c0a7880f0c82123c0a785150a85007e00a83f4801f52cc08a4005800600ac001803300ae007c002806309260d0c001805f0142038c00780d100e25af2007c00300be028407181990ed6003c22391890bbe19fc04188d8803f000c0028063092600cc02b805f0142038c16080d100e200acb5e8342800b000c002823d0066015c02f80a101c6449405b8e3100550016001805f012e012c019805705560254ab387d922aa208400f80d10bd24474a1a80ff006e0a6415a907d000a08fc57e942d022229c431e8a72806f124c420401f8006017c00780a101c600cc02b95670faa487c3ec9155012e012c24982ab012a011c12482c12d525cec09d8157029e065c00f803727de03fc336955d283646341a183e9088206d454040378492177c2379219068604b42b7403380060d0c02f800f0066018c050804b01c6110401b80b7224a08f4ab387d5243e021417080d1092611643528ac90bea1a1414c8ac7011a11bc44d40378006017c05080330686018c071961d0fae42a4015937f006e142a019c003008a4e1c02f800f0142038c1a1844100e601d406880350065017e001806500c601dc02b806f009212ec45a848f24c6177c23d80d109e6017c1a1406f80060194031823d04f601dc02b86c500f2034401e806f00fa177c237802b0686000c0cb807305560254b728379088a1f643ea87d710c6487c854840d084a142c3af8217016e10c42ac85f080fb000c03b805700f203440328063047a00f40378197013e48249e987d909e602dc43184bf00565a4c3af8291068501ee0ce96e480f3000c11e800300ee015c1738047057201cc03280630d8a181c13d964d048e120c125968a80ef000c03b80d11ff2000c03b80d100f601e403288f300c501ee001865b039901e6001806500c6065c037407780ee000c03280630fb24ae203bc8630686000c032806300de065c1bc942f005501c600185df0bd241cc11e406580060194068944d00ae0d0c072807114da02da038c00301ba4c2411e40658006048405b944d00ae0d0c3b7948b01ca0ae403781f900ca06e2037c0032562038a005c00b0449019e0a9861500ce07840a081fa80cf5a6401183072df1018602a81f28087000c0e38081008609ac03080c9054e185417984c5071a00f40ca8169033e191404f85490fae42a472e81aa80c3000c040807306d2018418681910b9a071c03381fd0e9625ac17992e90fb2218c1a181ab085e0e9491a816a80cf000c030808109a2056c03384c301b21ab41e14067808609ac0e382f301f2153c0c7804109ee4ba40be81930fa21f543eb9081243e42a41fc92e280c3000c04084d1038e010c135806103fa) (ReplayFast.packedGroup 6 0x6fc432401d898a191200dc00303de4bea008c1ef02010026001831d00360794268801d085e173400880d902523574b6480090042006401180ad001a1d5416a8155015208d2008c1e11ab2076c00f80110aca41ac02191af0fb245a400d8d59004e41ac00885650086006c00e842f246a00a417780511ffd00a60148328804f03241348243045a047c3b4865b1b3d007e00d8d590b9a0074394831d03ca134400f86e70aba00343aa8791275e53ac363886921da0e643139194803f006c00e842f0e520c740134011803a1ca400d84d1003e077c2a994f10eaa1e548cf80190972154c26894f1063a074c281969300224a2c24040278f2a467c21980190046546c994401f804e077c1918467003d00766c481df0036356400e86c7000a07842e6896b03f641ac6c480430062351c3ec9169003636240f285cd03ae009c6ac801d0d8e5314835804309a20d0c05984432c22078a013cd5903b500766ac81db003607cc6c4906b008600740138029853e078a00ec1e50b9a5314014801d025100a60158d890b9a4d7c2ae81e50b62074ca62831d04fa356401485cd26be0794a62831d096a4a84360938a80530324122811f048609a43b48028805736242e681e5298a25ac0c0884701b2333a013cd8903ca17342d8851526be15749508d5920d60c7426881f9005659b401383d907a20ccc0eb402b97fa30fc624802b188e43ac618802f055222e447d9459005900be3ce802da75a3112015c7990a46552c1544027830e0ec200ec01901b255da00dd01906365b24749802319f62ee40138021003a157c0ea9167044208a400d401d803a33ec0f2890b1772009c26890770b9a030200ec0730039009e03992d1003f032412c401da5a21d9200dd55b0751004e92b842f12d500263ca81f50011003e22c8cb0800f13440014005800e169c00281f90cce000c26184d108b603f41f9400585c6000c95586150cce2a4c67f80072902130c00780d90e1e1b2405780b108020d3413383c3008600bc0c082d5062e177c31e86e10dd252e41ee93370c7218ec2a385b90036004c144800509ee0a1200dc18d04161fec0af4013853e2a6a007c343006a000c30a82e30cce33fc261819502ca006c1bc801324de0ddc6264007801e5204001874b000d006e130821e802b1854001400f80061854001874b1239002621980d2800f130c0ef80070ddd00160fb811919a20a12000c343000a00cc021800102d6003c0c8800909822222004c005002a003c0c8800904b200040b580332a3a05a200ac005001e0644000816b26ba00ca007c00904b20004002816b06ba00cc19184410192024486c82f305de3002004c005000205ac02184b9295a00142818042800b0024002802b0a0600da004c00500020024023805d0056003c12c8cf704920b84016400f8c960012004c02b09e600140af800901ae04f497487d721520262004c005283a0614220815f033604bc09281f9003606fc09e8a8114f20014a0e8b91211e114c57c808d04b2120c9c640018012005400780330002119c01980c9004d003e007801580120624019400f80120de40cc800104a207e40c880f30882003c0da8a7d0a6a2a02004c0050002449412c8cf719fe066400281f90002449412c8cf7001206d4007866706f200240fc81b5000a449412c8cf7097e0fbc06280c7000a07e4892825919ee00240da802b0afa08241ee8015080a218c3ec94f903c1005600281f9283a0dda004c00503f209440158b31283a0de401e400184a207e4021800500565074004826f00160d3c0398cf704b2123c5988001082a06640df82ed16e900260d0804300560014a0e825103f2002406b81bf1662005412c937f05da568200ac015005613cc9da87d72152142c3ea921f0fa242040fc81bf000a068400e83950296080a00ec25100562cc4ad0401583f206fc002941d034200ac08a844106f200fc00a8b752c662de200ac02b09e600140a582cb0a9e03e402286648013010c0fc801b002a002200dc00503f23e9400286f5037233dcb878258801300ac279800500ba3e9495b8379007e0b2c0e08008802b010c002805d002a4f0c0054015805613cc9da87d5243e005412881bf0036096447e8483064e561200dc02b09e6001402e889b263500560ce81a104f1003e0cc8015000a449412c8cf700e6003a00ac03303120bcc01d80330322027c22087d910c60de420283dd24ad003e8928259001e0de4128802b0a0a0e14a0e803d003a00ac2ac803d0b1601740668aa3059a05fc1fa801b00290076015858b0ab20ff4065816f04c6074400e801e807b0ddc029400f82d20322003c00304b2001c007807f238d003e12c8007007a003c0648055054100f6003825903e6000c039856519ee032402182a1007a07840f792d8807b050c27b819b29424f4c53f81e30bbe0dd415d959b2812356a007c4d10529001e12c800703f600f4002800e807b07ec00784f703f615940128cf700e61bd40208330801f15940218c3700da097a003c1fb0aca00f40218259004a1a6400384f3001e0106020854f29f223d4a9287d504020faa007c2590aca00f4021800519ee1bd40db8699000e507401284d10aca199c1f9855b182a003c15f8459248e0d0a01ec54f0aca009412c803d03764e142ef87ed243e1f5c45694c30aee1d7c00181e10c2a))) (q (q (ReplayFast.packedGroup 5 0x4e03c81810012000c0028012801f000c0198031008a001402583430efe00f400584430eda0024007404580f2000c0008031001201140298069043613547b14079800600240df4027800609e43b4832c800701f42e48553001201ec03c8027008601dc00181b5236101f6013943700ed01ee013804f2eaa096203cc027009e096425c80490a0601c423d4077809e096203ac04300d30004178404380d2010a00ac01503e101c624781f080df053c0f84049809207c2010c02103e100c601881f08027017400940178e52005a036c007094101ae00385b68023157c008400d800e0032033c0070821018e00391a680c300240158f62802b00c4045401380c2018a001c0130005003e00a800e80b3016400140118022000a032c015010d018e00a812680c30054086405f8f8a000a02ec01506ed016e4b5800280af43b40014055975e000a029d2b70005014667d8002809f000c00a80c880974f0c0014047a33e000a022c8650005010e00a80f280830354001403f89a6000a01ec0150d8d00ee18d8002806f005422c4035802a0bb2019c01503b500c602e8002805f0364001402d81a6000a015c1ef0005008606b80028037013c9fc4019a486000a00ac0090029005e001817b0c8900561918419002e1bbc00a8097006a000c310802a802f1b0c00181d90646106418880170cda0b0c95a86250545005e0ec832308320e6c1cb873f058a006400b848d0caa5dbc311801a802f0064279801504b2577400b401983b20c8c20c8073002a008412c80170906037c15040178006006400a82592ace1f5c85487d5218a1cfc1cb839b064610640ec8073283a07c401880172ede177c2398417275607ec37796f503be1724199801d0f1e4a2a010c0030e7e0e5c1cd84d1091a5dbc3048021260619acb83920e8043000c246873f072e0e6c18880170f1e05749f980210206169483a401b8006054423b84a48033000c26880370692005c2d74015802a078200bc009002e006419184190036000c00b82a103ae1bbc00c803501b603a4a1b81e3068609642f496bc80371884001401780060c44361833b0032134c2ac8323083207bc00d85c9237e005c34d88c30f1e00cc01085ef0e7a075c3c184491d1a16341a4801da9aa00743d387a3195d007665887a91989006600181ef0abe00b403992d9003a000c0f7831120ea006419184190abe13448d3802f0d8603dc09186b9058605ca016c003005a185401a86ee805b00b4001403786a2000a01ac00300c20a82019c0030de6483c31192b4805f000c1cd83a703d217ba016c6ef0057019c0ef4029ab3a14bc839402788ce000a00fc0030012) (ReplayFast.packedGroup 4 0x6001800f0062008403480330002001c10d804125d20bbc92840118086001425e80768017002c008401380060704000802104360184af280688023004401580248017000c00881c1001e01cc0028009008601a40158001001657947b140118066003c0038009003e006c3938077002a013401484bd0e16008c2178013004a00441cf855f00d9008e0288016802b002403b80070e4e003c0218031009201c40238427002a01bc1ed80568037008c00d80258006002403b80330e4e003c3778001004a111c021804d097a019c013802d800606e41f18064804f000c1379328804700240038033001e007e002804300d200c402082ef07ee0d0a00dc55f00b614840354019802619b422e4013801a1e52007c009002600140078003003e211ca154013801e2aa401e80190046012a007c013001e00148668076801f01e40098a87001e01e400d92df0fae20543e8908100b2014c019803d007e00ec022802d07ba070497b820d00c1006e001807900b2013c0098033021e0cd4013811f06861dfc01a844317da09240328bc5007a017c306801a80f3000c1bd405980060dec029801306861db45458687150d014e00180130066014c002834306f6110c5408009006d014e001801304ea013c12290cd04f20d0c00181a3080e1d1a022c0590095)) (q (ReplayFast.packedGroup 3 0x110c1a140018006025c007800900860002001c003000e1dfc0078005001500060098000800f002401b80068017002403a40078006001c005829900660d0c221800d06f606f45e2876d04f2081401c925309d9003600180330686110c007802f000a044c0dc8065005a1dac13a4007801200ac006855f00c60154003800f00ba0004021800500ce485c03b815101ee08ca006c00f00ba0044000400b8012002c007801300ba0002005c00b006e0054007800d003a2354021800500ee00f402684bd002d00360058037002a1ca40078043000a01dc02684bd001a00641cf9328802b003c66488d50086001403b818b0079) (ReplayFast.packedGroup 0 0xeb80010066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42753 : (runProg 6 (evenMask 217) (s42753,get4 s42753 0) p42753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4141 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h22 h35 h38 h47 h56 h74 h85 h94 h99 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R Z7641 u94 94),(R u1 Z3 1)⟩,⟨Z784,Z4504,Z784,Z784⟩,⟨Z1516,(R Z5216 u22 22),Z1516,Z1516⟩,⟨Z2577,(R (R Z6594 u35 35) u99 99),Z2577,Z2577⟩⟩,⟨⟨Z185,Z3660,Z185,Z185⟩,⟨(R u27 Z947 27),(R Z4757 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1763,Z5602,Z1763,Z1763⟩,⟨Z2781,(R Z6795 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1174 u21 21),Z4921,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2148,(R Z6058 u94 94),Z2148,Z2148⟩,⟨(R u57 Z2952 57),(R (R Z7003 u35 35) u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5100 u22 22),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2367,(R Z6345 u128 128),Z2367,Z2367⟩,⟨(R Z3209 u94 94),Z7359,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7687 u128 128),(R u65 Z25 65)⟩,⟨Z814,Z4568,Z814,Z814⟩,⟨(R u27 Z1572 27),(R Z5314 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R Z6626 u104 104) u128 128),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩⟩,⟨⟨Z285,Z3716,Z285,Z285⟩,⟨Z1003,(R (R Z4795 u8 8) u56 56),Z1003,Z1003⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5721 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2830 u56 56),(R Z6840 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3984 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1199,Z4983,Z1199,Z1199⟩,⟨(R u108 Z2255 108),(R Z6126 u94 94),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7073 u35 35) u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z687,Z4272,Z687,Z687⟩,⟨(R u91 Z1384 91),Z5120,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2414 111),Z6390,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨Z3274,(R (R Z7425 u35 35) u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3564,(R Z7746 u104 104),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u1 Z833 1),Z4640,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1620,Z5406,Z1620,Z1620⟩,⟨(R u116 Z2688 116),(R (R Z6722 u35 35) u99 99),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z332,Z3775,Z332,Z332⟩,⟨(R u116 Z1031 116),(R Z4847 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1940 101),Z5854,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2889,(R Z6883 u128 128),Z2889,Z2889⟩⟩,⟨⟨Z570,(R Z4040 u8 8),Z570,Z570⟩,⟨Z1237,Z5037,Z1237,Z1237⟩,⟨(R u108 Z2272 108),(R Z6249 u94 94),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3105,(R (R Z7128 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨Z724,(R Z4336 u22 22),Z724,Z724⟩,⟨(R u27 Z1401 27),(R Z5144 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2455,(R Z6494 u94 94),Z2455,Z2455⟩,⟨Z3340,(R (R (R Z7460 u35 35) u99 99) u128 128),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,(R (R Z7807 u104 104) u128 128),(R u65 Z117 65)⟩,⟨(R Z908 u22 22),(R Z4712 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5504 u22 22) u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2729 101),(R (R Z6770 u35 35) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z387,Z3820,Z387,Z387⟩,⟨(R u85 Z1128 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u57 Z2067 57),(R (R Z5995 u35 35) u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),(R Z6938 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z630,Z4120,Z630,Z630⟩,⟨Z1253,(R Z5073 u22 22),Z1253,Z1253⟩,⟨(R u101 Z2320 101),(R Z6305 u94 94),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3160,(R Z7296 u94 94),Z3160,Z3160⟩⟩,⟨⟨(R u111 Z757 111),Z4428,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1457,Z5177,Z1457,Z1457⟩,⟨Z2547,Z6546,Z2547,Z2547⟩,⟨Z3386,Z7529,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R (R (R Z7652 u35 35) u99 99) u104 104),(R u1 Z9 1)⟩,⟨(R Z798 u8 8),Z4520,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1524 u22 22),Z5240,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u116 Z2581 116),(R (R (R Z6598 u35 35) u99 99) u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z190,Z3670,Z190,Z190⟩,⟨(R u91 Z967 91),(R Z4765 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),(R Z5639 u56 56),(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨Z2795,Z6803,Z2795,Z2795⟩⟩,⟨⟨(R u10 Z469 10),Z3873,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u85 Z1178 85),Z4930,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2160,(R (R Z6067 u35 35) u99 99),Z2160,Z2160⟩,⟨(R u121 Z2973 121),(R Z7010 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z675,Z4204,Z675,Z675⟩,⟨(R u27 Z1364 27),Z5108,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2373,(R Z6358 u94 94),Z2373,Z2373⟩,⟨(R Z3234 u47 47),(R (R Z7368 u35 35) u99 99),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R (R (R (R Z7697 u35 35) u94 94) u99 99) u104 104),(R u65 Z32 65)⟩,⟨Z818,Z4584,Z818,Z818⟩,⟨(R u91 Z1586 91),Z5333,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2674 116),Z6667,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z293,Z3742,Z293,Z293⟩,⟨(R Z1014 u52 52),(R (R (R Z4809 u8 8) u22 22) u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1892 101),Z5735,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,(R (R Z6853 u35 35) u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z529 27),(R Z3996 u8 8),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z4994,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2260 108),(R (R Z6135 u35 35) u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7080,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z691,Z4288,Z691,Z691⟩,⟨(R u91 Z1389 91),Z5124,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 Z2424 111),(R Z6398 u128 128),(R u111 Z2424 111),(R u111 Z2424 111)⟩,⟨Z3283,(R Z7434 u94 94),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R (R (R Z7770 u35 35) u99 99) u104 104),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4660 u56 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1627,(R Z5414 u56 56),Z1627,Z1627⟩,⟨(R u116 Z2692 116),Z6729,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z343,Z3784,Z343,Z343⟩,⟨(R u116 Z1035 116),(R (R Z4855 u8 8) u56 56),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1961 37),(R Z5871 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2916 57),Z6899,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4064 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1241,Z5049,Z1241,Z1241⟩,⟨Z2276,(R (R Z6257 u35 35) u99 99),Z2276,Z2276⟩,⟨(R u57 Z3117 57),(R (R Z7139 u35 35) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z729,(R Z4360 u22 22),Z729,Z729⟩,⟨(R u91 Z1421 91),Z5155,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u111 (R u108 Z2462 108) 111),(R (R (R Z6500 u35 35) u94 94) u99 99),(R u111 (R u108 Z2462 108) 111),(R u111 (R u108 Z2462 108) 111)⟩,⟨Z3351,(R (R Z7467 u104 104) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R Z7842 u128 128),Z141⟩,⟨Z927,Z4728,Z927,Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5529,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),Z6777,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z396,Z3830,Z396,Z396⟩,⟨Z1137,Z4904,Z1137,Z1137⟩,⟨(R u121 Z2096 121),(R Z6000 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R Z6951 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z642,Z4141,Z642,Z642⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5077,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2335,(R (R Z6313 u35 35) u99 99),Z2335,Z2335⟩,⟨Z3172,Z7310,Z3172,Z3172⟩⟩,⟨⟨Z761,Z4448,Z761,Z761⟩,⟨(R u85 Z1487 85),Z5184,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2560,(R (R (R Z6570 u35 35) u99 99) u104 104),Z2560,Z2560⟩,⟨Z3413,(R (R Z7536 u35 35) u99 99),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R (R (R Z7659 u35 35) u99 99) u128 128),(R u1 Z15 1)⟩,⟨(R Z803 u8 8),Z4536,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),Z5245,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,(R Z6608 u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3692,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z979 91),(R (R Z4769 u8 8) u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1860 116),Z5650,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2802,(R Z6821 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u10 Z475 10),Z3881,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1184,Z4935,Z1184,Z1184⟩,⟨(R (R (R Z2195 u35 35) u44 44) u47 47),Z6078,(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,⟨(R u121 Z2977 121),Z7024,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z679,Z4232,Z679,Z679⟩,⟨(R u27 Z1369 27),Z5112,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2377,(R (R Z6365 u35 35) u99 99),Z2377,Z2377⟩,⟨(R u111 Z3253 111),(R Z7375 u104 104),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R (R (R (R Z7704 u35 35) u94 94) u99 99) u128 128),(R u1 Z36 1)⟩,⟨Z822,Z4600,Z822,Z822⟩,⟨(R u91 Z1596 91),(R Z5348 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2679 116),Z6704,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3747,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1021,(R Z4828 u8 8),Z1021,Z1021⟩,⟨(R u101 Z1898 101),(R Z5748 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,(R Z6860 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z546 91),(R Z4012 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,Z4999,Z1229,Z1229⟩,⟨(R u108 Z2264 108),Z6158,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7089,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z706,Z4304,Z706,Z706⟩,⟨(R u91 Z1393 91),Z5133,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2431 111),(R (R Z6458 u35 35) u99 99),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨(R Z3290 u56 56),(R (R Z7444 u35 35) u99 99),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨Z88,Z3578,(R (R Z7784 u35 35) u99 99),Z88⟩,⟨Z883,Z4676,Z883,Z883⟩,⟨Z1649,(R (R Z5439 u22 22) u56 56),Z1649,Z1649⟩,⟨(R u116 Z2696 116),(R (R Z6739 u35 35) u99 99),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3792,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4885 u8 8) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z5958,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u57 Z2925 57),Z6922,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z608,Z4084,Z608,Z608⟩,⟨Z1245,Z5060,Z1245,Z1245⟩,⟨(R u37 Z2294 37),(R Z6264 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3137 121),(R Z7146 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z745,Z4384,Z745,Z745⟩,⟨(R u91 Z1425 91),(R Z5161 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R Z6522 u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3372,Z7506,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3635,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z932,(R Z4745 u8 8),Z932,Z932⟩,⟨(R Z1734 u38 38),Z5579,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6782 u94 94),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z404 u104 104),Z3839,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1155,Z4909,Z1155,Z1155⟩,⟨Z2112,Z6022,Z2112,Z2112⟩,⟨(R u121 Z2944 121),Z6980,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z650,Z4152,Z650,Z650⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5085,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2350 u38 38),(R Z6317 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3179,(R Z7335 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u111 Z766 111),Z4464,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1501,Z5191,Z1501,Z1501⟩,⟨(R Z2564 u52 52),(R (R Z6578 u35 35) u99 99),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3420,(R Z7543 u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3479,(R (R Z7666 u104 104) u128 128),(R u65 Z19 65)⟩,⟨Z809,Z4552,Z809,Z809⟩,⟨(R u27 Z1565 27),Z5295,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,(R Z6620 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3707,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z989,(R Z4782 u8 8),Z989,Z989⟩,⟨(R u37 Z1880 37),Z5690,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,(R (R (R Z6830 u35 35) u94 94) u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z482 10),Z3888,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1189 85),Z4947,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2251 108),Z6106,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2981 121),Z7058,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4252,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1380 91),Z5116,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2381,(R Z6370 u104 104),Z2381,Z2381⟩,⟨Z3267,(R Z7403 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3546,(R (R Z7739 u35 35) u99 99),(R u10 (R u1 Z40 1) 10)⟩,⟨Z827,Z4616,Z827,Z827⟩,⟨Z1608,Z5360,Z1608,Z1608⟩,⟨(R u116 Z2684 116),Z6716,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3760,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1027,(R (R Z4834 u8 8) u56 56),Z1027,Z1027⟩,⟨(R u101 Z1936 101),(R Z5785 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2856,Z6872,Z2856,Z2856⟩⟩,⟨⟨Z560,(R Z4024 u8 8),Z560,Z560⟩,⟨Z1233,Z5014,Z1233,Z1233⟩,⟨(R u108 Z2268 108),Z6234,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7116,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4320 u22 22),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u27 Z1397 27),Z5138,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,(R Z6463 u104 104),Z2435,Z2435⟩,⟨Z3322,(R (R (R Z7453 u35 35) u99 99) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,(R (R (R Z7795 u35 35) u99 99) u128 128),(R u1 Z100 1)⟩,⟨Z898,Z4692,Z898,Z898⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5455 u22 22),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2700,Z6746,Z2700,Z2700⟩⟩,⟨⟨Z381,Z3814,Z381,Z381⟩,⟨(R u85 Z1122 85),(R Z4892 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5986 u94 94),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),Z6934,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4104,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1249,Z5068,Z1249,Z1249⟩,⟨(R u101 Z2311 101),Z6288,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),Z7160,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z751,(R Z4408 u56 56),Z751,Z751⟩,⟨(R u91 Z1429 91),Z5173,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2511,(R (R Z6535 u35 35) u99 99),Z2511,Z2511⟩,⟨Z3378,(R Z7520 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z172,Z3652,Z172,Z172⟩,⟨Z936,(R (R Z4753 u8 8) u22 22),Z936,Z936⟩,⟨Z1759,Z5593,Z1759,Z1759⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6790,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3859,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1167,Z4916,Z1167,Z1167⟩,⟨(R u10 Z2137 10),Z6040,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u57 Z2948 57),(R (R Z6992 u35 35) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4168,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u10 Z1324 10),(R Z5091 u22 22),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2355 u38 38),Z6326,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3205 u128 128),(R Z7347 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z777,Z4480,Z777,Z777⟩,⟨Z1507,Z5196,Z1507,Z1507⟩,⟨(R u116 Z2570 116),(R (R Z6590 u35 35) u99 99),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3437,(R Z7566 u128 128),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R (R Z7643 u35 35) u99 99),(R u1 Z5 1)⟩,⟨Z787,Z4508,Z787,Z787⟩,⟨Z1519,(R Z5220 u22 22),Z1519,Z1519⟩,⟨(R u116 Z2578 116),(R (R Z6595 u35 35) u99 99),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z186,Z3661,Z186,Z186⟩,⟨(R u27 Z951 27),(R Z4759 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1818,(R Z5604 u56 56),Z1818,Z1818⟩,⟨Z2790,(R (R Z6797 u35 35) u99 99),Z2790,Z2790⟩⟩,⟨⟨(R Z455 u74 74),Z3864,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1175 85),(R Z4922 u22 22),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2154 108),Z6062,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2953 57),(R (R Z7006 u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z672 10),Z4188,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1357 u74 74),Z5103,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2368,(R Z6346 u128 128),Z2368,Z2368⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R (R Z7362 u35 35) u99 99) u104 104),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,(R (R (R Z7688 u35 35) u94 94) u99 99),(R u65 Z26 65)⟩,⟨Z815,Z4572,Z815,Z815⟩,⟨(R u91 Z1580 91),(R Z5316 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2621 116),(R (R Z6627 u104 104) u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z287,Z3719,Z287,Z287⟩,⟨Z1006,(R (R Z4800 u8 8) u22 22),Z1006,Z1006⟩,⟨(R u101 Z1889 101),Z5723,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2831 u56 56),(R Z6847 u128 128),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z520 27),(R Z3988 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1201,Z4985,Z1201,Z1201⟩,⟨(R u108 Z2256 108),Z6130,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7074 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4276,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1385 91),Z5121,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 Z2416 111),Z6394,(R u111 Z2416 111),(R u111 Z2416 111)⟩,⟨Z3276,(R Z7426 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,(R (R Z7747 u104 104) u128 128),(R u1 Z45 1)⟩,⟨(R u1 Z840 1),Z4644,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1621,Z5409,Z1621,Z1621⟩,⟨(R u116 Z2689 116),(R Z6723 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z334,Z3776,Z334,Z334⟩,⟨Z1032,(R Z4849 u8 8),Z1032,Z1032⟩,⟨(R u101 Z1941 101),(R Z5858 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u116 Z2892 116),(R (R Z6892 u35 35) u99 99),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4044 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1238,Z5039,Z1238,Z1238⟩,⟨(R u108 Z2273 108),(R Z6250 u94 94),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3106 57),(R Z7129 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z725,(R Z4344 u22 22),Z725,Z725⟩,⟨(R u27 Z1402 27),Z5145,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2457 u44 44) u47 47),(R (R (R Z6497 u35 35) u94 94) u99 99),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3341,(R Z7462 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3603,(R Z7815 u104 104),(R u65 Z125 65)⟩,⟨(R Z909 u22 22),(R Z4716 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5516,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2732 101),(R Z6771 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z390,Z3823,Z390,Z390⟩,⟨(R u85 Z1131 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u57 Z2070 57),(R (R Z5996 u35 35) u99 99),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2936 121),Z6940,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z634,Z4124,Z634,Z634⟩,⟨Z1254,Z5074,Z1254,Z1254⟩,⟨(R u101 Z2322 101),(R Z6306 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3166,(R (R Z7298 u35 35) u99 99),Z3166,Z3166⟩⟩,⟨⟨Z758,Z4432,Z758,Z758⟩,⟨(R Z1469 u21 21),Z5178,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2548,Z6562,Z2548,Z2548⟩,⟨Z3388,(R Z7530 u128 128),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3463,(R (R Z7654 u35 35) u99 99),(R u1 Z10 1)⟩,⟨(R Z799 u8 8),Z4524,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1525 u22 22),Z5241,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 Z2582 116),(R (R (R Z6599 u35 35) u99 99) u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z191,Z3689,Z191,Z191⟩,⟨(R u91 Z971 91),(R Z4766 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),Z5641,(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨Z2797,Z6804,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z471 10),Z3875,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1181,Z4931,Z1181,Z1181⟩,⟨(R Z2168 u74 74),(R (R Z6068 u35 35) u99 99),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2974 121),(R Z7013 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4212,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1365 27),Z5109,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2374,(R Z6360 u94 94),Z2374,Z2374⟩,⟨(R Z3236 u47 47),(R (R (R Z7369 u35 35) u99 99) u128 128),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,(R (R (R Z7699 u35 35) u94 94) u99 99),(R u65 Z33 65)⟩,⟨Z819,Z4588,Z819,Z819⟩,⟨(R u91 Z1590 91),Z5340,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2675 116),(R Z6669 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3743,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1016,(R (R Z4811 u8 8) u22 22),Z1016,Z1016⟩,⟨(R u101 Z1894 101),Z5736,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2840,(R (R Z6854 u35 35) u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u27 Z531 27),(R Z4000 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z4995,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2261 108),(R (R Z6136 u35 35) u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7083,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z695,Z4292,Z695,Z695⟩,⟨(R u91 Z1390 91),Z5125,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 Z2427 111),(R Z6399 u128 128),(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨(R Z3286 u56 56),(R (R (R Z7435 u35 35) u94 94) u99 99),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R (R (R Z7773 u35 35) u99 99) u104 104),(R u65 Z67 65)⟩,⟨(R u65 Z866 65),Z4664,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1629,(R Z5431 u22 22),Z1629,Z1629⟩,⟨(R u116 Z2693 116),(R Z6730 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z346,Z3786,Z346,Z346⟩,⟨Z1036,(R Z4857 u8 8),Z1036,Z1036⟩,⟨(R u37 Z1962 37),(R Z5910 u94 94),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2918 57),(R Z6900 u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z596,Z4072,Z596,Z596⟩,⟨Z1242,Z5057,Z1242,Z1242⟩,⟨(R u37 Z2281 37),(R (R Z6258 u35 35) u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3118 57),(R (R Z7142 u35 35) u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z732,(R Z4364 u22 22),Z732,Z732⟩,⟨(R u91 Z1422 91),Z5156,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 Z2465 111),(R Z6509 u94 94),(R u111 Z2465 111),(R u111 Z2465 111)⟩,⟨Z3352,(R Z7488 u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z149,Z3620,Z149,Z149⟩,⟨Z929,Z4732,Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5550,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),(R Z6778 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z401 u104 104),Z3833,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1140,Z4905,Z1140,Z1140⟩,⟨(R u121 Z2100 121),Z6005,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),Z6953,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z643,Z4143,Z643,Z643⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5081,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2341,(R (R Z6314 u35 35) u99 99),Z2341,Z2341⟩,⟨Z3173,(R (R Z7311 u35 35) u99 99),Z3173,Z3173⟩⟩,⟨⟨(R u111 Z763 111),Z4452,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u85 Z1488 85),Z5185,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2561,(R (R (R Z6571 u35 35) u99 99) u104 104),Z2561,Z2561⟩,⟨Z3415,(R (R Z7537 u35 35) u99 99),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R Z7661 u104 104),(R u1 Z16 1)⟩,⟨Z804,(R Z4540 u56 56),Z804,Z804⟩,⟨(R u27 Z1558 27),Z5266,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2586,(R Z6617 u104 104),Z2586,Z2586⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3694,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z980 91),(R Z4771 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5657,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2803,Z6823,Z2803,Z2803⟩⟩,⟨⟨(R u10 Z478 10),Z3882,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1186 85),Z4939,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6090,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨(R u121 Z2978 121),Z7025,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z680,(R Z4240 u56 56),Z680,Z680⟩,⟨(R u27 Z1377 27),Z5113,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2378,(R (R Z6366 u35 35) u99 99),Z2378,Z2378⟩,⟨(R u111 Z3257 111),(R (R Z7376 u104 104) u128 128),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3539,(R (R (R Z7733 u35 35) u99 99) u104 104),(R u10 (R u1 Z37 1) 10)⟩,⟨Z823,Z4604,Z823,Z823⟩,⟨(R u91 Z1597 91),Z5349,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2680 116),(R Z6706 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3749,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u116 Z1022 116),(R Z4829 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1899 101),(R Z5749 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2853,(R Z6861 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z548 91),(R Z4015 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1230,Z5000,Z1230,Z1230⟩,⟨(R u108 Z2265 108),Z6162,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3074 u52 52),(R (R Z7109 u35 35) u99 99),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z712,Z4308,Z712,Z712⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨(R u111 Z2432 111),(R (R Z6460 u35 35) u99 99),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3317,(R Z7445 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R (R Z7785 u35 35) u99 99),(R u1 Z89 1)⟩,⟨Z885,(R Z4680 u56 56),Z885,Z885⟩,⟨(R Z1653 u94 94),(R Z5441 u22 22),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2697 116),(R Z6740 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3810,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4887 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z2000 101),Z5966,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2926 57),(R (R Z6923 u35 35) u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4088,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1246,Z5061,Z1246,Z1246⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6270,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨(R u121 Z3138 121),(R Z7149 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z747 u47 47),Z4388,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1426 91),Z5162,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2497 57),(R Z6526 u94 94),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3373,(R Z7511 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3637,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z933,(R (R Z4747 u8 8) u56 56),Z933,Z933⟩,⟨(R Z1735 u38 38),Z5588,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2753,(R (R Z6784 u35 35) u99 99),Z2753,Z2753⟩⟩,⟨⟨(R Z405 u104 104),Z3840,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1156,Z4911,Z1156,Z1156⟩,⟨Z2117,(R Z6026 u128 128),Z2117,Z2117⟩,⟨(R u121 Z2945 121),(R Z6982 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5086,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2351 u38 38),(R Z6318 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3181,Z7337,Z3181,Z3181⟩⟩,⟨⟨(R u111 Z768 111),Z4468,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨(R Z2565 u52 52),(R (R Z6579 u35 35) u99 99),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3432,(R Z7544 u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3483,Z7675,(R u65 Z21 65)⟩,⟨Z811,Z4556,Z811,Z811⟩,⟨(R u27 Z1566 27),Z5298,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2615 u35 35) u52 52),(R Z6622 u104 104),(R (R Z2615 u35 35) u52 52),(R (R Z2615 u35 35) u52 52)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3708,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z992,(R (R Z4784 u8 8) u22 22),Z992,Z992⟩,⟨(R u37 Z1881 37),(R Z5694 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2824,(R Z6833 u94 94),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z483 10),Z3891,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u85 Z1190 85),Z4949,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2252 108),Z6114,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),(R (R Z7059 u35 35) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4256 u22 22),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1381 91),Z5117,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2409 111),(R Z6371 u104 104),(R u111 Z2409 111),(R u111 Z2409 111)⟩,⟨Z3268,Z7405,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R (R (R Z7740 u35 35) u99 99) u128 128),(R u1 Z41 1)⟩,⟨Z828,Z4620,Z828,Z828⟩,⟨Z1609,Z5381,Z1609,Z1609⟩,⟨(R u116 Z2685 116),Z6717,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3762,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u116 Z1028 116),(R Z4836 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1937 101),(R Z5847 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2857,(R Z6873 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z565,(R Z4028 u8 8),Z565,Z565⟩,⟨Z1234,Z5020,Z1234,Z1234⟩,⟨(R u108 Z2269 108),Z6237,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u116 Z3093 116),(R Z7118 u94 94),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4324 u22 22),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1398 27),Z5139,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2449,Z6469,Z2449,Z2449⟩,⟨Z3327,(R (R Z7455 u35 35) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3595,(R (R (R Z7796 u35 35) u99 99) u128 128),(R Z113 u35 35)⟩,⟨(R Z904 u22 22),(R Z4696 u56 56),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1657 u128 128),(R Z5457 u22 22),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u37 Z2703 37),(R Z6747 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z382,Z3816,Z382,Z382⟩,⟨(R u85 Z1124 85),(R Z4893 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5990,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2932 121),(R Z6935 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,(R Z4108 u56 56),Z618,Z618⟩,⟨Z1250,(R Z5069 u56 56),Z1250,Z1250⟩,⟨(R u111 (R u101 Z2313 101) 111),(R Z6289 u128 128),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨(R u121 Z3150 121),Z7161,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z752,Z4412,Z752,Z752⟩,⟨(R u91 Z1430 91),(R Z5174 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),(R (R Z6536 u35 35) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3380,(R (R Z7522 u35 35) u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z178,Z3653,Z178,Z178⟩,⟨(R u27 Z938 27),(R Z4754 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1760,Z5595,Z1760,Z1760⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6791,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3860,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1168,(R Z4917 u56 56),Z1168,Z1168⟩,⟨(R Z2138 u44 44),Z6042,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2949 57),(R Z6993 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4172,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1329,(R Z5093 u22 22),Z1329,Z1329⟩,⟨Z2356,Z6328,Z2356,Z2356⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7351 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z778,Z4488,Z778,Z778⟩,⟨Z1510,Z5203,Z1510,Z1510⟩,⟨(R u116 Z2571 116),(R (R Z6591 u35 35) u99 99),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3441,(R Z7633 u94 94),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R Z7644 u104 104),(R u1 Z6 1)⟩,⟨Z793,Z4512,Z793,Z793⟩,⟨(R Z1521 u22 22),(R Z5231 u56 56),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u116 Z2579 116),(R (R Z6596 u35 35) u99 99),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z188,Z3663,Z188,Z188⟩,⟨(R u27 Z953 27),(R Z4761 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1831,Z5610,Z1831,Z1831⟩,⟨Z2792,(R Z6798 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u10 Z462 10),Z3866,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u85 Z1176 85),Z4925,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2155 108),(R (R Z6065 u35 35) u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2954 57),(R (R Z7007 u35 35) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z673,Z4192,Z673,Z673⟩,⟨(R (R Z1358 u74 74) u94 94),Z5106,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2371,Z6353,Z2371,Z2371⟩,⟨Z3211,(R (R Z7364 u35 35) u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3508,(R Z7691 u94 94),(R u65 Z27 65)⟩,⟨Z816,(R Z4576 u56 56),Z816,Z816⟩,⟨(R u91 Z1584 91),Z5327,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2627 116),Z6662,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z288,Z3722,Z288,Z288⟩,⟨(R Z1011 u52 52),(R (R Z4802 u8 8) u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1890 101),Z5730,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2834,(R (R (R Z6848 u35 35) u99 99) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3991 u8 8) u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1206,Z4986,Z1206,Z1206⟩,⟨(R u108 Z2258 108),(R (R Z6133 u35 35) u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7076,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z689 10),Z4280,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1387 91),Z5122,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 Z2418 111),Z6396,(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨Z3277,Z7428,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,Z7756,(R u65 Z62 65)⟩,⟨(R Z852 u21 21),Z4652,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1622,(R Z5412 u56 56),Z1622,Z1622⟩,⟨(R u116 Z2690 116),Z6725,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z335,Z3780,Z335,Z335⟩,⟨(R u116 Z1033 116),(R Z4852 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1957 u104 104),(R Z5869 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u116 Z2898 116),(R Z6893 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4048 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1239,Z5042,Z1239,Z1239⟩,⟨(R u108 Z2274 108),(R Z6252 u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3111 57),(R Z7136 u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z726,(R Z4348 u22 22),Z726,Z726⟩,⟨(R u27 Z1403 27),Z5146,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2458 u44 44) u47 47),(R (R (R Z6498 u35 35) u94 94) u99 99),(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,⟨Z3343,(R Z7465 u104 104),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7816 u104 104) u128 128),(R u65 Z126 65)⟩,⟨Z918,(R Z4720 u56 56),Z918,Z918⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5526,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2734 101),Z6773,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z391,Z3824,Z391,Z391⟩,⟨Z1133,(R Z4901 u8 8),Z1133,Z1133⟩,⟨Z2086,(R Z5997 u104 104),Z2086,Z2086⟩,⟨(R u121 Z2937 121),Z6944,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z639,Z4128,Z639,Z639⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5075,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,(R Z6308 u94 94),Z2329,Z2329⟩,⟨Z3167,(R Z7299 u104 104),Z3167,Z3167⟩⟩,⟨⟨(R u111 Z759 111),Z4436,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1470,Z5180,Z1470,Z1470⟩,⟨Z2551,(R Z6566 u128 128),Z2551,Z2551⟩,⟨Z3390,(R (R (R Z7531 u35 35) u99 99) u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R (R Z7657 u35 35) u99 99),(R u1 Z11 1)⟩,⟨(R Z801 u8 8),Z4528,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1526 u22 22),Z5242,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u116 Z2583 116),(R (R (R Z6600 u35 35) u99 99) u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z192,Z3690,Z192,Z192⟩,⟨(R u91 Z973 91),(R Z4767 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5644,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2800,(R Z6805 u128 128),Z2800,Z2800⟩⟩,⟨⟨(R u10 Z472 10),Z3876,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1182,(R Z4933 u56 56),Z1182,Z1182⟩,⟨(R (R Z2193 u44 44) u47 47),(R Z6070 u104 104),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u121 Z2975 121),(R Z7014 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4220,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1367 27),Z5110,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2375,Z6362,Z2375,Z2375⟩,⟨(R Z3237 u47 47),(R Z7371 u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3514,(R (R (R Z7702 u35 35) u94 94) u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z820,Z4592,Z820,Z820⟩,⟨(R u91 Z1591 91),Z5341,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2677 116),(R Z6670 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3745,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1018,(R Z4826 u8 8),Z1018,Z1018⟩,⟨(R u101 Z1895 101),Z5737,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2841,(R (R (R Z6855 u35 35) u99 99) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z541 91),(R Z4004 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4996,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),(R Z6138 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7086 u35 35) u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z699,Z4296,Z699,Z699⟩,⟨(R u91 Z1391 91),Z5131,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 Z2429 111),(R Z6449 u94 94),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R Z3288 u56 56),(R Z7438 u94 94),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R (R (R Z7774 u35 35) u99 99) u104 104),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4668,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1631,(R Z5432 u22 22),Z1631,Z1631⟩,⟨(R u116 Z2694 116),Z6732,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3787,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1070 85),(R (R Z4864 u8 8) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1974 37),(R Z5923 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2923 57),Z6917,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4076,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1243,(R Z5058 u22 22),Z1243,Z1243⟩,⟨(R u37 Z2284 37),(R (R Z6260 u35 35) u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3132 121),(R (R Z7143 u35 35) u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z735,(R Z4368 u22 22),Z735,Z735⟩,⟨(R u91 Z1423 91),Z5158,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 (R u108 Z2468 108) 111),(R Z6510 u94 94),(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,⟨Z3353,(R (R Z7503 u35 35) u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨Z930,(R Z4734 u8 8),Z930,Z930⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6779,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z402 u104 104),Z3835,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1147 u94 94),(R Z4906 u22 22),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u121 Z2106 121),Z6006,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),(R (R Z6973 u35 35) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z645,Z4144,Z645,Z645⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5082,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R (R Z6315 u35 35) u99 99),Z2345,Z2345⟩,⟨Z3174,(R Z7312 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z764,(R Z4456 u56 56),Z764,Z764⟩,⟨(R u85 Z1493 85),(R Z5188 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2562 u52 52),(R (R (R Z6572 u35 35) u99 99) u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3417,(R (R (R Z7538 u35 35) u99 99) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R Z7664 u104 104),(R u1 Z17 1)⟩,⟨Z805,Z4544,Z805,Z805⟩,⟨(R u27 Z1559 27),Z5276,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2587,(R Z6618 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3696,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z982 91),(R Z4778 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1878 37),Z5669,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2804,Z6827,Z2804,Z2804⟩⟩,⟨⟨(R u10 Z480 10),Z3883,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1187 85),Z4940,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6094,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨(R u121 Z2979 121),Z7054,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z681,Z4244,Z681,Z681⟩,⟨(R u91 Z1378 91),Z5114,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2379,(R (R Z6368 u35 35) u99 99),Z2379,Z2379⟩,⟨(R Z3259 u128 128),Z7401,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R Z7735 u35 35) u99 99),(R u1 Z38 1)⟩,⟨Z825,(R Z4608 u56 56),Z825,Z825⟩,⟨(R u91 Z1598 91),Z5350,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2681 116),(R Z6711 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R u116 Z1025 116),(R Z4831 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1901 101),Z5760,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2854,(R (R Z6862 u104 104) u128 128),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z554 91),(R Z4016 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1231,(R Z5008 u56 56),Z1231,Z1231⟩,⟨(R u108 Z2266 108),(R Z6165 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7110 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4312,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u27 Z1395 27),Z5136,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u111 Z2433 111),(R Z6461 u104 104),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3319,Z7450,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R (R (R Z7786 u35 35) u99 99) u128 128),(R u1 Z91 1)⟩,⟨Z887,Z4684,Z887,Z887⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5443 u22 22),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2698 116),Z6742,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3811,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4890 u8 8) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2016,Z5974,Z2016,Z2016⟩,⟨(R u57 Z2929 57),(R Z6924 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4096,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1247,Z5066,Z1247,Z1247⟩,⟨(R u101 Z2307 101),Z6282,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),(R Z7150 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z749 u47 47),Z4396,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1427 91),Z5163,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2499 57),(R (R Z6533 u35 35) u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3375,(R Z7512 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3639,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z934,(R Z4749 u8 8),Z934,Z934⟩,⟨(R Z1737 u38 38),Z5591,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2758,(R Z6785 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨Z1157,Z4913,Z1157,Z1157⟩,⟨(R u10 Z2126 10),Z6030,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨Z2946,(R (R (R Z6983 u35 35) u94 94) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z656,Z4160,Z656,Z656⟩,⟨Z1307,(R Z5089 u22 22),Z1307,Z1307⟩,⟨(R Z2353 u38 38),(R Z6319 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3192,(R Z7343 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u111 Z770 111),Z4472,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1504,(R Z5193 u22 22),Z1504,Z1504⟩,⟨(R Z2567 u52 52),(R (R Z6580 u35 35) u99 99),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3434,(R (R Z7545 u104 104) u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z7676,(R u65 Z22 65)⟩,⟨Z812,Z4560,Z812,Z812⟩,⟨(R u27 Z1570 27),Z5304,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2616 u52 52),(R Z6624 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3713,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z995,(R Z4786 u8 8),Z995,Z995⟩,⟨(R u37 Z1883 37),Z5695,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2827 u56 56),(R Z6837 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 Z484 10),(R Z3976 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1193,Z4967,Z1193,Z1193⟩,⟨(R u108 Z2253 108),Z6122,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2998,(R Z7060 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z685,Z4264,Z685,Z685⟩,⟨(R u91 Z1382 91),Z5118,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 Z2411 111),(R Z6372 u104 104),(R u111 Z2411 111),(R u111 Z2411 111)⟩,⟨Z3270,Z7408,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R Z7742 u104 104),(R u1 Z42 1)⟩,⟨Z829,Z4628,Z829,Z829⟩,⟨Z1615,Z5398,Z1615,Z1615⟩,⟨(R u116 Z2686 116),(R Z6720 u94 94),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3763,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1029,(R Z4838 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1938 101),(R Z5848 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2858,Z6881,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z566 10),(R Z4032 u8 8),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1235,Z5021,Z1235,Z1235⟩,⟨(R u108 Z2270 108),Z6238,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3094 108),(R (R (R Z7119 u35 35) u94 94) u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4328 u22 22),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u27 Z1399 27),Z5141,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2450,Z6486,Z2450,Z2450⟩,⟨Z3337,(R (R Z7458 u35 35) u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3599,(R Z7805 u104 104),(R u65 Z115 65)⟩,⟨(R Z905 u22 22),Z4700,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5460 u22 22) u56 56),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u37 Z2706 37),Z6765,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z384,Z3817,Z384,Z384⟩,⟨(R u85 Z1125 85),(R Z4896 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5993 u35 35) u99 99),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2933 121),Z6936,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,Z4112,Z621,Z621⟩,⟨Z1251,Z5070,Z1251,Z1251⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6293,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨Z3155,(R Z7162 u128 128),Z3155,Z3155⟩⟩,⟨⟨(R u111 Z754 111),Z4416,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1447,Z5175,Z1447,Z1447⟩,⟨Z2537,(R Z6538 u104 104),Z2537,Z2537⟩,⟨Z3382,(R Z7523 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z179,Z3656,Z179,Z179⟩,⟨(R u27 Z941 27),(R Z4755 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1761,Z5596,Z1761,Z1761⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6792 u128 128),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z417 1),Z3861,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1170 u21 21),Z4918,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2144 108),Z6046,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2950 57),Z6995,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4176 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1348,(R (R Z5098 u22 22) u56 56),Z1348,Z1348⟩,⟨Z2362,Z6340,Z2362,Z2362⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7353 u35 35) u99 99),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z781,Z4492,Z781,Z781⟩,⟨Z1512,(R Z5204 u56 56),Z1512,Z1512⟩,⟨Z2573,(R (R Z6592 u35 35) u99 99),Z2573,Z2573⟩,⟨Z3443,(R (R (R Z7634 u35 35) u94 94) u99 99),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7649,(R u1 Z8 1)⟩,⟨Z796,Z4516,Z796,Z796⟩,⟨(R Z1522 u22 22),Z5235,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u116 Z2580 116),(R (R (R Z6597 u35 35) u99 99) u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z189,Z3668,Z189,Z189⟩,⟨(R u27 Z954 27),(R (R Z4764 u8 8) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),Z5616,(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,⟨Z2794,Z6800,Z2794,Z2794⟩⟩,⟨⟨(R u10 Z463 10),Z3868,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1177 85),Z4927,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2157 108),(R (R Z6066 u35 35) u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2955 57),(R (R (R Z7008 u35 35) u99 99) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z674,(R Z4196 u22 22),Z674,Z674⟩,⟨(R u27 Z1362 27),Z5107,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2372,(R Z6357 u94 94),Z2372,Z2372⟩,⟨Z3233,(R (R Z7367 u35 35) u99 99),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,(R (R Z7696 u94 94) u128 128),(R u65 Z31 65)⟩,⟨Z817,Z4580,Z817,Z817⟩,⟨(R u91 Z1585 91),Z5328,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2646 u99 99),Z6666,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z289,Z3724,Z289,Z289⟩,⟨(R Z1013 u52 52),(R (R Z4807 u8 8) u22 22),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1891 101),(R Z5734 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,(R (R Z6850 u35 35) u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z3992 u8 8) u22 22),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4989,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 Z2259 108),(R (R Z6134 u35 35) u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7079,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4284,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1388 91),(R Z5123 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 Z2420 111),(R Z6397 u128 128),(R u111 Z2420 111),(R u111 Z2420 111)⟩,⟨Z3280,Z7431,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R Z7767 u128 128),(R u65 Z64 65)⟩,⟨(R u65 Z859 65),Z4656,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,(R Z5413 u56 56),Z1626,Z1626⟩,⟨(R u116 Z2691 116),Z6728,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z336,Z3783,Z336,Z336⟩,⟨(R u116 Z1034 116),(R Z4853 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1958,(R Z5870 u56 56),Z1958,Z1958⟩,⟨(R (R Z2909 u104 104) u128 128),Z6895,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z579 10),Z4052,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1240,Z5048,Z1240,Z1240⟩,⟨(R u108 Z2275 108),Z6254,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z7137 u35 35) u99 99) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z727,(R (R Z4356 u22 22) u56 56),Z727,Z727⟩,⟨(R u27 Z1404 27),Z5147,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2460 u44 44) u47 47),(R (R (R Z6499 u35 35) u94 94) u99 99),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,⟨Z3345,(R Z7466 u104 104),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3614,(R (R Z7817 u104 104) u128 128),(R Z139 u99 99)⟩,⟨Z920,Z4724,Z920,Z920⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5528 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6776,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z393,Z3825,Z393,Z393⟩,⟨Z1134,(R Z4903 u8 8),Z1134,Z1134⟩,⟨(R u121 Z2093 121),(R Z5998 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),(R (R Z6950 u35 35) u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z640,Z4140,Z640,Z640⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5076,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2332,Z6310,Z2332,Z2332⟩,⟨Z3168,Z7301,Z3168,Z3168⟩⟩,⟨⟨(R u111 Z760 111),Z4444,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R Z1473 u21 21),Z5182,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2558,(R (R (R Z6569 u35 35) u99 99) u104 104),Z2558,Z2558⟩,⟨Z3412,(R (R Z7533 u35 35) u99 99),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3465,(R (R Z7658 u35 35) u99 99),(R u1 Z13 1)⟩,⟨(R Z802 u8 8),Z4532,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1553,Z5244,Z1553,Z1553⟩,⟨Z2584,(R Z6606 u104 104),Z2584,Z2584⟩⟩,⟨⟨Z193,Z3691,Z193,Z193⟩,⟨(R u91 Z977 91),(R Z4768 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1859 108),(R Z5648 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2801,(R (R Z6820 u35 35) u99 99),Z2801,Z2801⟩⟩,⟨⟨(R u10 Z473 10),Z3880,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨Z1183,Z4934,Z1183,Z1183⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z6072 u104 104),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u121 Z2976 121),(R (R Z7015 u104 104) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4228,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1368 27),(R Z5111 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2376,Z6364,Z2376,Z2376⟩,⟨(R u111 Z3251 111),(R Z7374 u104 104),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩⟩,⟨⟨⟨Z35,Z3515,(R (R (R Z7703 u35 35) u94 94) u99 99),Z35⟩,⟨Z821,Z4596,Z821,Z821⟩,⟨(R u91 Z1592 91),Z5347,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2678 116),Z6702,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3746,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1019 116),(R Z4827 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1896 101),(R Z5747 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2843,(R Z6857 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z544 91),(R Z4008 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z4997,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2263 108),(R Z6140 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3052,(R Z7087 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z701,(R Z4300 u56 56),Z701,Z701⟩,⟨(R u91 Z1392 91),Z5132,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2430 111),(R (R Z6457 u35 35) u99 99),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3289 u56 56),(R Z7441 u94 94),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,(R (R (R (R Z7775 u35 35) u99 99) u104 104) u128 128),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4672,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1640,(R Z5437 u22 22),Z1640,Z1640⟩,⟨(R u116 Z2695 116),(R Z6737 u94 94),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3789,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4867 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u111 (R u101 Z1998 101) 111),Z5954,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u57 Z2924 57),(R Z6921 u94 94),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4080,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1244,Z5059,Z1244,Z1244⟩,⟨(R u37 Z2285 37),(R Z6262 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),(R (R (R Z7144 u35 35) u99 99) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z738,Z4380,Z738,Z738⟩,⟨(R u91 Z1424 91),Z5159,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2474 108),(R Z6512 u94 94),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3359,(R Z7504 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3633,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z931,(R (R Z4736 u8 8) u22 22),Z931,Z931⟩,⟨Z1726,Z5572,Z1726,Z1726⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6781,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z403 u104 104),Z3837,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1148,Z4908,Z1148,Z1148⟩,⟨(R u121 Z2109 121),Z6018,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2943 121),(R Z6974 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5083,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,(R (R Z6316 u35 35) u99 99),Z2348,Z2348⟩,⟨Z3178,(R (R Z7334 u35 35) u99 99),Z3178,Z3178⟩⟩,⟨⟨(R u111 Z765 111),Z4460,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R Z1496 u94 94),Z5190,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2563 u52 52),(R (R Z6577 u35 35) u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3418,(R Z7540 u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3475,(R Z7665 u104 104),(R u1 Z18 1)⟩,⟨Z806,Z4548,Z806,Z806⟩,⟨(R u27 Z1560 27),Z5293,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2592,(R Z6619 u104 104),Z2592,Z2592⟩⟩,⟨⟨Z247,Z3703,Z247,Z247⟩,⟨Z985,(R (R Z4780 u8 8) u56 56),Z985,Z985⟩,⟨(R u37 Z1879 37),Z5671,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2805,(R Z6829 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R u10 Z481 10),Z3884,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1188 85),Z4945,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2250 108),(R Z6098 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),(R Z7057 u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4248,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1379 91),Z5115,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2380,(R Z6369 u104 104),Z2380,Z2380⟩,⟨Z3265,(R (R Z7402 u35 35) u99 99),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R (R Z7738 u35 35) u99 99),(R u1 Z39 1)⟩,⟨Z826,Z4612,Z826,Z826⟩,⟨Z1606,Z5352,Z1606,Z1606⟩,⟨(R u116 Z2682 116),Z6715,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z320,Z3758,Z320,Z320⟩,⟨Z1026,(R Z4832 u8 8),Z1026,Z1026⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5767,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2855,Z6871,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z557 91),(R Z4023 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1232,Z5010,Z1232,Z1232⟩,⟨(R u108 Z2267 108),Z6233,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7115,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4316 u22 22),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1396 27),Z5137,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 Z2434 111),(R Z6462 u104 104),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3321,(R Z7452 u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R (R Z7794 u35 35) u99 99),(R u1 Z99 1)⟩,⟨Z892,Z4688,Z892,Z892⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5450 u22 22) u56 56),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2699 116),Z6745,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z380,Z3813,Z380,Z380⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4891 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5982,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2930 121),Z6926,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4100,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1248,Z5067,Z1248,Z1248⟩,⟨(R u101 Z2310 101),Z6286,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),(R (R Z7151 u104 104) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z750 u47 47),Z4404,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u91 Z1428 91),Z5172,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2503 57),(R (R Z6534 u35 35) u99 99),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3376,(R (R (R Z7513 u35 35) u94 94) u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3641,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z935,(R Z4752 u8 8),Z935,Z935⟩,⟨Z1755,Z5592,Z1755,Z1755⟩,⟨(R (R Z2774 u38 38) u56 56),Z6787,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3858,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1158,Z4915,Z1158,Z1158⟩,⟨(R u10 Z2135 10),Z6038,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2947 57),(R Z6986 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4164,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u10 Z1319 10),(R Z5090 u22 22),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2354 u38 38),(R Z6320 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3201,(R (R (R Z7344 u35 35) u94 94) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z771,Z4476,Z771,Z771⟩,⟨Z1506,Z5195,Z1506,Z1506⟩,⟨(R u116 Z2568 116),(R (R Z6589 u35 35) u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3436,Z7555,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R Z7686 u128 128),(R u65 Z23 65)⟩,⟨Z813,Z4564,Z813,Z813⟩,⟨(R u27 Z1571 27),Z5305,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z6625 u104 104) u128 128),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3715,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1001,(R Z4788 u8 8),Z1001,Z1001⟩,⟨(R u37 Z1885 37),(R Z5703 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2829 u56 56),(R (R Z6839 u35 35) u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 Z485 10),(R Z3980 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1194,Z4979,Z1194,Z1194⟩,⟨(R u108 Z2254 108),(R Z6125 u94 94),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7068,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z686,Z4268,Z686,Z686⟩,⟨(R u91 Z1383 91),Z5119,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u111 Z2412 111),Z6378,(R u111 Z2412 111),(R u111 Z2412 111)⟩,⟨Z3271,Z7424,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3551,(R Z7745 u104 104),(R u10 (R u1 Z43 1) 10)⟩,⟨Z830,(R Z4636 u56 56),Z830,Z830⟩,⟨Z1617,(R Z5399 u56 56),Z1617,Z1617⟩,⟨(R u116 Z2687 116),Z6721,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3774,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u116 Z1030 116),(R (R Z4845 u8 8) u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1939 101),(R Z5849 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u116 Z2886 116),(R Z6882 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u10 Z567 10),(R (R Z4036 u8 8) u56 56),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1236,Z5030,Z1236,Z1236⟩,⟨(R u108 Z2271 108),Z6245,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7122 u94 94),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4332 u22 22),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u27 Z1400 27),Z5142,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2451,(R Z6493 u94 94),Z2451,Z2451⟩,⟨Z3339,(R (R Z7459 u35 35) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3601,(R Z7806 u104 104),(R u65 Z116 65)⟩,⟨(R Z906 u22 22),Z4704,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1659,(R Z5462 u22 22),Z1659,Z1659⟩,⟨(R u37 Z2708 37),(R Z6768 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z385,Z3818,Z385,Z385⟩,⟨(R u85 Z1127 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z5994 u35 35) u99 99),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),(R (R Z6937 u35 35) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z624,Z4116,Z624,Z624⟩,⟨Z1252,Z5071,Z1252,Z1252⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6296,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨Z3158,(R Z7172 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z755,Z4424,Z755,Z755⟩,⟨Z1450,Z5176,Z1450,Z1450⟩,⟨Z2541,(R Z6540 u104 104),Z2541,Z2541⟩,⟨Z3384,Z7525,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z184,Z3658,Z184,Z184⟩,⟨(R u27 Z945 27),(R Z4756 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1762,Z5601,Z1762,Z1762⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6794,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1173,Z4919,Z1173,Z1173⟩,⟨(R u108 Z2145 108),Z6054,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2951 57),(R (R (R Z7001 u35 35) u99 99) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4180,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z5099 u22 22),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2366,Z6344,Z2366,Z2366⟩,⟨(R (R Z3208 u94 94) u128 128),Z7356,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z783,(R Z4500 u56 56),Z783,Z783⟩,⟨Z1513,(R Z5209 u22 22),Z1513,Z1513⟩,⟨Z2574,(R (R Z6593 u35 35) u99 99),Z2574,Z2574⟩,⟨Z3445,(R Z7640 u94 94),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42753 ok42753)
