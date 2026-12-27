import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s27075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 7084252369413516525592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821735768159698950) (lf 9371810776238875213870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762365821102) (lf 103363488743436) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7305658333200028598407) (lf 1035913685531148316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449468943) (lf 864785696924631068) (lf 7449468943) (lf 7449468943)) (node (lf 46734814781461) (lf 9298122889031309770816) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 130851816718356) (lf 2056315) (lf 2056315))) (node (node (lf 99516339658901) (lf 963877534318641198) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 1144008873956327454) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862863) (lf 98415418540040) (lf 140202833862863) (lf 140202833862863)) (node (lf 3383707) (lf 108864268189756) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 16107724872) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697948) (lf 1026916384095633454) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16712081639) (lf 1048627) (lf 16712081639) (lf 16712081639)) (lf 3506485))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1116987275789402136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679499) (lf 8265006135112823734324) (lf 1679499) (lf 1679499)) (node (lf 2007219) (lf 6936669404126758780942) (lf 2007219) (lf 2007219))) (node (node (lf 1171595) (lf 1026927928028200990) (lf 1171595) (lf 1171595)) (node (lf 434227) (lf 9297969746852769595420) (lf 434227) (lf 434227)) (node (lf 12618104419007622332438) (lf 9372081002112122585152) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926889607277) (lf 10335813658) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10268893331) (lf 1008913530995081268) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 9371954882630858309662) (lf 16711622825) (lf 16711622825)) (node (lf 1843423) (lf 9529876494) (lf 1843423) (lf 1843423)) (node (lf 3260687) (lf 8781713136357328388164) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1144016571477246010) (lf 12953575599) (lf 12953575599)) (node (lf 8255283307) (lf 8190993954647226564616) (lf 8255283307) (lf 8255283307)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 878304192119652376) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1080969473886257176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480269) (lf 864793387868880954) (lf 15906480269) (lf 15906480269)) (node (lf 8389566549) (lf 122055320911886) (lf 8389566549) (lf 8389566549))) (node (node (lf 9961593105864873598982) (lf 1008898684836642856) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101716973625493) (lf 1008892084880998428) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711852185) (lf 9298167936022699835476) (lf 16711852185) (lf 16711852185)) (node (lf 70927023595583) (lf 107760730013728) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 10330428900450345598996) (lf 131954483085370) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 1144008874627416104) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369789637) (lf 846775146571595802) (lf 15369789637) (lf 15369789637)) (node (lf 3490077) (lf 15972958318) (lf 3490077) (lf 3490077))) (node (node (lf 855771350710796430) (lf 1117015865977405536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362543137) (lf 1135023665873649748) (lf 4362543137) (lf 4362543137)) (node (lf 132507057873125) (lf 7305793433487435923464) (lf 132507057873125) (lf 132507057873125)) (lf 3195211))) (node (node (node (lf 1543577607) (lf 94568470110236) (lf 1543577607) (lf 1543577607)) (node (lf 163834346455074) (lf 774706007795548188) (lf 163834346455074) (lf 163834346455074)) (node (lf 16040714383) (lf 9372062984415078187066) (lf 16040714383) (lf 16040714383)) (node (lf 991351) (lf 7231862348601457147924) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 116561320181844) (lf 10403094675) (lf 10403094675)) (node (lf 1515687) (lf 9298275991627431346204) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 1135043461646352504) (lf 14698569883) (lf 14698569883)) (node (lf 70927023808577) (lf 8707745998485074772004) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10404369013426501156891) (lf 1035933476740448320) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100906021045) (lf 9298023796645367906344) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 891816092325429308) (lf 1892455) (lf 1892455)) (lf 3506473)) (node (node (lf 10625756950164884652056) (lf 136355549110392) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1613893) (lf 1135043457082949752) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 81373255860236) (lf 69826438291503) (lf 69826438291503)) (lf 3490145)))) (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 7084261376612771282968) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 1080981569990737966) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194349) (lf 882782501369053196) (lf 16175194349) (lf 16175194349))) (node (node (lf 40134926082057) (lf 1116978478823964700) (lf 40134926082057) (lf 40134926082057)) (node (lf 104465350049934) (lf 1026915283510263836) (lf 104465350049934) (lf 104465350049934)) (node (lf 12544308434414017740820) (lf 9298167925027583557696) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523833403) (lf 84670985535514) (lf 8523833403) (lf 8523833403))) (node (node (lf 117110136348821) (lf 131954482987054) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705081) (lf 9150422816960100646942) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 846775145632071692) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260681) (lf 130854501072956) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 139647305891912) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 837768498280611892) (lf 1564735) (lf 1564735)) (node (lf 16175112361) (lf 1071986465699643500) (lf 16175112361) (lf 16175112361)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 7084333434206809341976) (lf 3154452519) (lf 3154452519)) (node (lf 1695883) (lf 1008905279020531764) (lf 1695883) (lf 1695883)) (node (lf 2056403) (lf 882783596853854222) (lf 2056403) (lf 2056403))) (node (node (lf 17985282052) (lf 1135014319085289502) (lf 17985282052) (lf 17985282052)) (node (lf 1482931) (lf 8264979100320919928860) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 1117015860944044104) (lf 14967038151) (lf 14967038151)) (node (lf 14020088513050675347516) (lf 891802890870751264) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429642899) (lf 1116991672963498036) (lf 14429642899) (lf 14429642899)) (node (lf 4094124059) (lf 9372062969021915398174) (lf 4094124059) (lf 4094124059)) (node (lf 15772459235) (lf 1062947927880466446) (lf 15772459235) (lf 15772459235)) (node (lf 3195157) (lf 130855172161606) (lf 3195157) (lf 3195157))) (node (node (lf 34636831121423) (lf 131955757768790) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325087) (lf 1135012670757371968) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 81372987424776) (lf 16040960235) (lf 16040960235)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 954870333587488792) (lf 10000343173) (lf 10000343173)) (node (lf 3825541129) (lf 131951596470296) (lf 3825541129) (lf 3825541129)) (node (lf 7449862223) (lf 9371810782835944980538) (lf 7449862223) (lf 7449862223)) (node (lf 7852433461) (lf 1062927585975828494) (lf 7852433461) (lf 7852433461))) (node (node (lf 13892837519) (lf 131954482937896) (lf 13892837519) (lf 13892837519)) (node (lf 134702322458773) (lf 8265105201110486532124) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867253227672) (lf 1080987070233313366) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140204578824415) (lf 1071965570347876384) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10268893321) (lf 1144016569262653498) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 9150368779262130241576) (lf 68723570860061) (lf 68723570860061)) (node (lf 125909316706469) (lf 417824) (lf 125909316706469) (lf 125909316706469)) (lf 3178785)) (node (node (lf 999903581552427150) (lf 1144037463741677664) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115624304824) (lf 1144031964640034902) (lf 106115624304824) (lf 106115624304824)) (node (lf 132507057823917) (lf 8191246156226359771144) (lf 132507057823917) (lf 132507057823917)) (lf 3490133))) (node (node (node (lf 2617368583) (lf 878304192388087836) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 7895918118056491204636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974497) (lf 1026926274868215872) (lf 1974497) (lf 1974497)) (node (lf 2040055) (lf 8707601874500905631764) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 125357413204068) (lf 1220629) (lf 1220629)) (node (lf 1466535) (lf 7084306415907579953182) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 806221308240166920) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889394241) (lf 891802894763343908) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 120409073901723) (lf 131954483134528) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557138605) (lf 1080987067146305576) (lf 106115557138605) (lf 106115557138605)) (node (lf 13208400242012120989734) (lf 13153894451) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3244331)) (node (node (lf 1335331) (lf 139654083993726) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 7084360467899201519662) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507192090799) (lf 8191048000041778364428) (lf 132507192090799) (lf 132507192090799)) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 783720903363379224) (lf 95119098552453) (lf 95119098552453)) (node (lf 745551) (lf 9298194936729743179822) (lf 745551) (lf 745551)) (node (lf 1007715) (lf 122055186694156) (lf 1007715) (lf 1007715))) (node (node (lf 9740205152083657170950) (lf 1144000076588236828) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176664227982) (lf 1144008873822109724) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 9371972915721065496640) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 107762474844186) (lf 16980598971) (lf 16980598971))) (node (node (lf 7822230218758660702340) (lf 1135014320159031342) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 1080969474288910366) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194654) (lf 16577036300) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195149) (lf 8781541999571487998020) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186389) (lf 1008922877850550356) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523358271) (lf 1116991675178090548) (lf 8523358271) (lf 8523358271)) (node (lf 1117024664420122792) (lf 76974940848136) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 7084360455804573614104) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 9150593965840568942644) (lf 1794187) (lf 1794187)) (node (lf 1728691) (lf 8191093037137563779086) (lf 1728691) (lf 1728691))) (node (node (lf 11611119757) (lf 878297596123529256) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 9297996768450533867548) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 131956831207496) (lf 15101255893) (lf 15101255893)) (node (lf 1139548161054703804) (lf 1071946878649925664) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7895918115861830975622) (lf 1144021519816441908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001528610971) (lf 954857690277511208) (lf 138001528610971) (lf 138001528610971)) (node (lf 1876069) (lf 98416223059988) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 999907977518104646) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614550765582) (lf 1135024766928781398) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 125355869110344) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 882780298318970888) (lf 16846282987) (lf 16846282987)) (lf 3342661))) (node (node (node (lf 11074117765) (lf 131954482806808) (lf 11074117765) (lf 11074117765)) (node (lf 11342766217) (lf 9298167903037351002136) (lf 11342766217) (lf 11342766217)) (node (lf 1827023) (lf 9150548933142830039098) (lf 1827023) (lf 1827023)) (node (lf 16712114357) (lf 84672327663636) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171593) (lf 1135014319756378152) (lf 1171593) (lf 1171593)) (node (lf 9002839869819446395028) (lf 1080987066340999196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1117024664016584800) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678910) (lf 15972810784) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416393353) (lf 954868683447631936) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810909) (lf 7084360464600666636328) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 130853897093152) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 35736342749209) (lf 1135032463510175844) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953551032) (lf 1144037462198173792) (lf 12953551032) (lf 12953551032)) (node (lf 139104127393965) (lf 130851011411976) (lf 139104127393965) (lf 139104127393965)) (lf 3490135))) (node (node (node (lf 10134560903) (lf 107212853280796) (lf 10134560903) (lf 10134560903)) (node (lf 129754989961356) (lf 774711505353768988) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430150867) (lf 1135012667535720512) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 103364025614356) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 138551552737404) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023615) (lf 864785697058848798) (lf 2023615) (lf 2023615)) (node (lf 69825364451359) (lf 882803942382665736) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195139) (lf 11006902308) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 1135014321366990912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 1117024660258488360) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040911015) (lf 13289021510) (lf 16040911015) (lf 16040911015)) (lf 3211569)) (node (node (lf 15235080355) (lf 1144050654123114616) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 1080966176827719726) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203907735727) (lf 9395503116) (lf 140203907735727) (lf 140203907735727)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 963864888458526744) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695949) (lf 8264979113515059462196) (lf 1695949) (lf 1695949)) (node (lf 2023669) (lf 8781650055176219508748) (lf 2023669) (lf 2023669))) (node (node (lf 10268778629) (lf 878307491057238046) (lf 10268778629) (lf 10268778629)) (node (lf 20401471528) (lf 8264925057125391384604) (lf 20401471528) (lf 20401471528)) (node (lf 1761367) (lf 1135039060378615872) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 891797397205205018) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080579607) (lf 864790093830291508) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 1144001175227007006) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 98415686975500) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 130855037943876) (lf 3326221) (lf 3326221))) (node (node (lf 86321998758028) (lf 131955624009812) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228243487) (lf 954865387127341114) (lf 4228243487) (lf 4228243487)) (node (lf 136355549839528) (lf 6051171642093026263048) (lf 136355549839528) (lf 136355549839528)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 3309953) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 9297996766251510611992) (lf 15503515811) (lf 15503515811)) (node (lf 1941709) (lf 1144046258828066868) (lf 1941709) (lf 1941709)) (node (lf 8121131109) (lf 8191237152325639897102) (lf 8121131109) (lf 8121131109))) (node (node (lf 1215997190170861574) (lf 878307491728326696) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 93091568025198314593337364) (lf 8412580074508629049372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255833) (lf 139654083887176) (lf 15101255833) (lf 15101255833)) (node (lf 139104597409980) (lf 13153894432) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 18143619751945) (lf 954870335869190202) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126003273486450842) (lf 1035922483570327592) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13134604257418382426180) (lf 12013699092) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162395) (lf 130856782774366) (lf 3162395) (lf 3162395))) (node (node (lf 122606218076303) (lf 1035951072684589152) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575999) (lf 139649520484424) (lf 8657575999) (lf 8657575999)) (node (lf 200118431989860) (lf 7305649318299359805448) (lf 200118431989860) (lf 200118431989860)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 1143997877564981272) (lf 13221798021) (lf 13221798021)) (node (lf 12416524425) (lf 1144046256949018648) (lf 12416524425) (lf 12416524425)) (node (lf 16040714439) (lf 1117024661466447930) (lf 16040714439) (lf 16040714439)) (node (lf 16443547861) (lf 891794094777696276) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675923) (lf 98967590363188) (lf 1543675923) (lf 1543675923)) (node (lf 319511) (lf 1080990364875931676) (lf 319511) (lf 319511)) (node (lf 12765696389844703002650) (lf 9372063005305799114848) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 70927023841401) (lf 1071986461069115424) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 50031738724379) (lf 1008911878976176192) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187757) (lf 864783492264230952) (lf 106115557187757) (lf 106115557187757)) (node (lf 134706081079461) (lf 1062947929356861476) (lf 134706081079461) (lf 134706081079461)) (lf 3326245)) (node (node (lf 53328528777241) (lf 1117019164512288870) (lf 53328528777241) (lf 53328528777241)) (node (lf 1614019) (lf 131956831780966) (lf 1614019) (lf 1614019)) (node (lf 9298240007368015970476) (lf 639588121490604044) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3277151))) (node (node (node (lf 11208351879) (lf 963877533110681628) (lf 11208351879) (lf 11208351879)) (node (lf 516143) (lf 1080956280014962716) (lf 516143) (lf 516143)) (node (lf 14430134419) (lf 9298113881832055013440) (lf 14430134419) (lf 14430134419)) (node (lf 1693423836756623416) (lf 8191246162823429537812) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 83418980840616371656237060) (lf 878304193596047406) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361316282518) (lf 1008900885134966814) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 9127780360) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326211) (lf 8781713118765142343716) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 117660831105096) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100905971869) (lf 9372062974519473537064) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076870067985174806694) (lf 14899634270) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413)) (node (node (lf 55528894308389) (lf 5829873772398985314328) (lf 55528894308389) (lf 55528894308389)) (node (lf 56629748359175) (lf 8265006131814288850990) (lf 56629748359175) (lf 56629748359175)) (node (lf 140203773255855) (lf 76974404141068) (lf 140203773255855) (lf 140203773255855)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 8264843990133075312664) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575865442498) (lf 1008901980485648430) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9372026984762097385646) (lf 107761535320076) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1122313) (lf 1035935127148740636) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 94568469561372) (lf 7449468943) (lf 7449468943)) (node (lf 64327135043605) (lf 8412724209487914467392) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523849851) (lf 9933160468) (lf 8523849851) (lf 8523849851))) (node (node (lf 117108525703317) (lf 1008901983371526190) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 1080959578684112926) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 806222408020246540) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178761) (lf 8781541995173441486908) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 136348770959432) (lf 18143888187405) (lf 18143888187405)) (node (lf 9298023808194401632412) (lf 131953073684526) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16175128745) (lf 1466496) (lf 16175128745) (lf 16175128745)) (lf 3522869))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1135001674298916888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695939) (lf 1080969475765305396) (lf 1695939) (lf 1695939)) (node (lf 2056439) (lf 7231817309306648477710) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 131951999672350) (lf 1269899) (lf 1269899)) (node (lf 483379) (lf 7084387479601361141788) (lf 483379) (lf 483379)) (node (lf 12618104422856248573974) (lf 1144030862041055304) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889558125) (lf 8781650062872800903194) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10671562903) (lf 1026927929504596020) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 1135039058096914462) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 12013649934) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 1062957272789778500) (lf 3293455) (lf 3293455))) (node (node (lf 18144022454287) (lf 1008923973604081750) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 1008911881190768704) (lf 12953575583) (lf 12953575583)) (node (lf 893035) (lf 639585922467348488) (lf 893035) (lf 893035)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 864774700667502616) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 9298023787849274884120) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 8265006138411358617658) (lf 6375989319) (lf 6375989319)) (node (lf 8389566517) (lf 129751902421006) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671480967) (lf 1008913530189774888) (lf 10671480967) (lf 10671480967)) (node (lf 103915996881045) (lf 131951864905756) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950489) (lf 9371954912317672259668) (lf 16711950489) (lf 16711950489)) (node (lf 115457138711704186634747966) (lf 13288128544) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10330428896601853558792) (lf 1116994971498381370) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 6641611585233067819048) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789605) (lf 12013748250) (lf 15369789605) (lf 15369789605)) (lf 3359007)) (node (node (lf 999886538786652302) (lf 1135030260728823904) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575969) (lf 1144030865128407124) (lf 8657575969) (lf 8657575969)) (node (lf 139104127639781) (lf 107761266884616) (lf 139104127639781) (lf 139104127639781)) (lf 3342667))) (node (node (node (lf 2617319431) (lf 107213927710748) (lf 2617319431) (lf 2617319431)) (node (lf 163834346553390) (lf 6641539521041959993372) (lf 163834346553390) (lf 163834346553390)) (node (lf 1974479) (lf 954868679756546112) (lf 1974479) (lf 1974479)) (node (lf 1040503) (lf 7305649324896429572116) (lf 1040503) (lf 1040503))) (node (node (lf 14161191059) (lf 123156846174304) (lf 14161191059) (lf 14161191059)) (node (lf 1515671) (lf 9372062967922403770396) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 1144050660901109880) (lf 16846119067) (lf 16846119067)) (node (lf 70927023611969) (lf 8781532974780047196196) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10404369013426366930962) (lf 1035935129564659776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916399599773) (lf 9371810772940340330536) (lf 103916399599773) (lf 103916399599773)) (node (lf 61029808365639) (lf 12617932860) (lf 61029808365639) (lf 61029808365639)) (lf 3522857)) (node (node (lf 10625756967207516225564) (lf 136355549569144) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55531042054213) (lf 1144050656337707128) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503516619794991923246) (lf 8191020978444014092300) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 711652308840333336) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 1080987067548958766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974511) (lf 108861046964236) (lf 1974511) (lf 1974511))) (node (node (lf 9740061028098481635332) (lf 1116999920441557020) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130854635823270) (lf 131952939335708) (lf 130854635823270) (lf 130854635823270)) (node (lf 1531287650685190164) (lf 9371954901322555981888) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17114833147) (lf 7231862351899992031258) (lf 17114833147) (lf 17114833147))) (node (node (lf 6641530511650192507012) (lf 1116988374428614702) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825541145) (lf 9297996769550045495326) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 882803942651101196) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293449) (lf 12617515068) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799962132) (lf 139646433034307) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362592315) (lf 864790096044884020) (lf 4362592315) (lf 4362592315)) (node (lf 16711983273) (lf 1112519965682810988) (lf 16711983273) (lf 16711983273)) (lf 3473719))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 8264925054926368129048) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 131953475518516) (lf 1794243) (lf 1794243)) (node (lf 2056371) (lf 9529720846) (lf 2056371) (lf 2056371))) (node (node (lf 17985404941) (lf 1144001176099864606) (lf 17985404941) (lf 17985404941)) (node (lf 1532083) (lf 8486340029205837201436) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 1135030259721961544) (lf 14967038103) (lf 14967038103)) (node (lf 139105067180221) (lf 11006148640) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671546503) (lf 1116999922052169780) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 810742502201393192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772475619) (lf 1071955127135223822) (lf 15772475619) (lf 15772475619)) (node (lf 3227925) (lf 13288603718) (lf 3227925) (lf 3227925))) (node (node (lf 52229017165839) (lf 131955758227542) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325179) (lf 1144019870012129344) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 84671522357256) (lf 15906726115) (lf 15906726115)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 10920724715757726105608) (lf 1143997876692123672) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6375989263) (lf 1008908577555415098) (lf 6375989263) (lf 6375989263)) (node (lf 16980582645) (lf 1071934785230585870) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842271574514024582) (lf 1116985075893731368) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 6936804533563976614036) (lf 8486466129995403804700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136353804877976) (lf 9150621006130030886998) (lf 136353804877976) (lf 136353804877976)) (node (lf 140204578824383) (lf 108860241657888) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101715094446217) (lf 1144021520219095098) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977629) (lf 9297942731852075089960) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 1466400) (lf 16443613413) (lf 16443613413)) (lf 3211553)) (node (node (lf 18144022470681) (lf 1035953271707844708) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115624304824) (lf 1026943871886327904) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104396091565) (lf 891787501600555016) (lf 139104396091565) (lf 139104396091565)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 864776899690758172) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884109) (lf 8264852999531353325596) (lf 130304812884109) (lf 130304812884109)) (node (lf 131956429406412) (lf 1035933474257174592) (lf 131956429406412) (lf 131956429406412)) (node (lf 2089207) (lf 8781388850795878055956) (lf 2089207) (lf 2089207))) (node (node (lf 15944596496403) (lf 16107724972) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466519) (lf 1080956280149180446) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 806222407751811080) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926620958785) (lf 122056797306916) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6862900449933387776138) (lf 1116998270033264704) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 9150593959243499175976) (lf 106115557138589) (lf 106115557138589)) (node (lf 16040911075) (lf 13154803780) (lf 16040911075) (lf 16040911075)) (lf 3309867)) (node (node (lf 303139) (lf 139654084452478) (lf 303139) (lf 303139)) (node (lf 1026937276964839618) (lf 9150395804158429397038) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140203907735783) (lf 738667307118886924) (lf 140203907735783) (lf 140203907735783)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 810742501127651352) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 1135039059170656302) (lf 876623) (lf 876623)) (node (lf 1007699) (lf 129751768203276) (lf 1007699) (lf 1007699))) (node (node (lf 9740205152083657170948) (lf 1144021518205829148) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4362461225) (lf 6862972507520915324956) (lf 4362461225) (lf 4362461225)) (node (lf 14295802005) (lf 9298194946625347829824) (lf 14295802005) (lf 14295802005)) (node (lf 17114816747) (lf 8191237158922709663770) (lf 17114816747) (lf 17114816747))) (node (node (lf 7822230220957683957892) (lf 1144009972192886830) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 9298023791147809767454) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161129118) (lf 999897532962947084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244301) (lf 891820486949388356) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1026937276360065108) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341807) (lf 1135006073687605300) (lf 4228341807) (lf 4228341807)) (node (lf 131956832239784) (lf 630578723212591112) (lf 131956832239784) (lf 131956832239784)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 8264979098121896673304) (lf 11342766215) (lf 11342766215)) (node (lf 1925259) (lf 9298167918430513791028) (lf 1925259) (lf 1925259)) (node (lf 9224480056518695862450) (lf 8781388847497343172622) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13758734477) (lf 878300894658461736) (lf 13758734477) (lf 13758734477)) (node (lf 33538661720085) (lf 864776895194464284) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711868629) (lf 1144040757645852744) (lf 16711868629) (lf 16711868629)) (node (lf 139105000128700) (lf 882808885621522464) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1253401) (lf 864793392365174842) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 963864889532268584) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 59930162520133) (lf 882803943187972116) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408153) (lf 1062958372301406278) (lf 3408153) (lf 3408153))) (node (node (lf 87421577519247) (lf 1144031962425442390) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 16107536456) (lf 1581121) (lf 1581121)) (node (lf 1126030764565946594) (lf 9127067656) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 1116976279800709144) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 9371954879332323426328) (lf 101716168319113) (lf 101716168319113)) (node (lf 1958095) (lf 9150593969139103825978) (lf 1958095) (lf 1958095)) (node (lf 16980549861) (lf 8191048004439824875540) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155209) (lf 1144021519011135528) (lf 1155209) (lf 1155209)) (node (lf 9002857884217955877012) (lf 9150593952646429409308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376087635) (lf 1135039062526099552) (lf 6376087635) (lf 6376087635)) (node (lf 1148555360443547838) (lf 1048608) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 828746454143238280) (lf 954870336271843392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658630518499585720348) (lf 9297969753449839362088) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16443547813) (lf 882803944261713956) (lf 16443547813) (lf 16443547813)) (lf 3227941)) (node (node (lf 53328528793625) (lf 1144039662764933220) (lf 53328528793625) (lf 53328528793625)) (node (lf 1597507) (lf 1117018063457157220) (lf 1597507) (lf 1597507)) (node (lf 9298240007368016167116) (lf 9127854088) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539287))) (node (node (node (lf 11208302727) (lf 954848892238331932) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 6420223628153316507676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698586323) (lf 1144019866924679232) (lf 14698586323) (lf 14698586323)) (node (lf 1693423836756623476) (lf 8191201126827155750932) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 46732801187861) (lf 139649520590974) (lf 46732801187861) (lf 46732801187861)) (node (lf 1368215) (lf 94568603779102) (lf 1368215) (lf 1368215)) (node (lf 69825364418639) (lf 891787497708085256) (lf 69825364418639) (lf 69825364418639)) (node (lf 3252619) (lf 8707863092075386617892) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539877081226) (lf 1144019867797536832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472861) (lf 1135039058768003112) (lf 139101174472861) (lf 139101174472861)) (node (lf 15503777959) (lf 1062958375723958342) (lf 15503777959) (lf 15503777959)) (lf 3244337)) (node (node (lf 1017911383462019235) (lf 1144050657881211000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630279) (lf 9150422825756193669166) (lf 1630279) (lf 1630279)) (node (lf 140203773485287) (lf 999876089398689804) (lf 140203773485287) (lf 140203773485287)) (lf 3539303)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 1008900884732313624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679555) (lf 9150422829054728552500) (lf 1679555) (lf 1679555)) (node (lf 2056437) (lf 1071933685718958092) (lf 2056437) (lf 2056437))) (node (node (lf 11342651529) (lf 954870333990141982) (lf 11342651529) (lf 11342651529)) (node (lf 20401618990) (lf 1080959578549895196) (lf 20401618990) (lf 20401618990)) (node (lf 52232641372183) (lf 1144046259633373248) (lf 52232641372183) (lf 52232641372183)) (node (lf 16846119099) (lf 122056126218266) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 878307492533633076) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 1080987066475216926) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329633) (lf 806234502782550030) (lf 70925010329633) (lf 70925010329633)) (node (lf 3162383) (lf 13154385988) (lf 3162383) (lf 3162383))) (node (node (lf 103364630364308) (lf 1117009265149542484) (lf 103364630364308) (lf 103364630364308)) (node (lf 8523341871) (lf 1026922981165400122) (lf 8523341871) (lf 8523341871)) (node (lf 1925227) (lf 6936615357632695353352) (lf 1925227) (lf 1925227)) (lf 3277117))) (node (node (node (lf 1409392645) (lf 878287699444989976) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 864774696171208728) (lf 11745419399) (lf 11745419399)) (node (lf 1679501) (lf 9298276004821570879540) (lf 1679501) (lf 1679501)) (node (lf 8121131093) (lf 8781532962685419290638) (lf 8121131093) (lf 8121131093))) (node (node (lf 1216014782356905990) (lf 107213658587176) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 93091568007182266614972436) (lf 1080969474154692636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868569) (lf 1135043453861691464) (lf 16711868569) (lf 16711868569)) (node (lf 2089087) (lf 999906875724562464) (lf 2089087) (lf 2089087))) (node (node (lf 31338296188949) (lf 1008913531397734458) (lf 31338296188949) (lf 31338296188949)) (node (lf 1126004372998078618) (lf 131952939434024) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426148) (lf 9933086740) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195163) (lf 14899216478) (lf 3195163) (lf 3195163))) (node (node (lf 122608365592731) (lf 131956428857440) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362575905) (lf 963886880033259604) (lf 4362575905) (lf 4362575905)) (node (lf 200119438647402) (lf 90169080578056) (lf 200119438647402) (lf 200119438647402)) (lf 3375433))) (node (node (node (lf 7231862348606289805445) (lf 1144021517937393688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828755251310133384) (lf 9298275989428408090648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893165199) (lf 1135039059975962682) (lf 13893165199) (lf 13893165199)) (node (lf 16443547829) (lf 9932374036) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 105564660129856) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123072213014) (lf 1117024659453181980) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 9372081019704308629600) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841377) (lf 103365099356196) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 32437673615379) (lf 1008913531800387648) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115557187741) (lf 8265006128515753967656) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497435301) (lf 1071955128611618852) (lf 130307497435301) (lf 130307497435301)) (lf 3375401)) (node (node (lf 53330676293661) (lf 1135033563021803622) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630403) (lf 136355549380728) (lf 1630403) (lf 1630403)) (node (lf 9298226494919463764140) (lf 666609712812425228) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 1008892087766876188) (lf 13355835527) (lf 13355835527)) (node (lf 385039) (lf 783720903631814684) (lf 385039) (lf 385039)) (node (lf 14698569875) (lf 9371900858127027437632) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 891794098670321684) (lf 2040053) (lf 2040053))) (node (node (lf 86321931657363) (lf 864786795295408174) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 1026915283644481566) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 16577003528) (lf 140202833862875) (lf 140202833862875)) (node (lf 3416479) (lf 1071946879858491428) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477275) (lf 123158389325896) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100905906333) (lf 9372080988917983051816) (lf 139100905906333) (lf 139100905906333)) (node (lf 16175128805) (lf 16577708126) (lf 16175128805) (lf 16175128805)) (lf 3391797)) (node (node (lf 55528894275589) (lf 774704908015468568) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 8486367060699206123566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9372026984762366017742) (lf 90169349013516) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3309933))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 10773348927599102173188) (lf 1080949682676662296) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 963883583311200390) (lf 131953072865326) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9372022478413690945710) (lf 8191237151226128269324) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 22541666164743) (lf 131951865454620) (lf 22541666164743) (lf 22541666164743)) (node (lf 131403384938639) (lf 954857689472204828) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531270608053633044) (lf 1080987068756918336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8389615675) (lf 999880489727410196) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190661) (lf 1008913530592428078) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543145) (lf 6862999530218191224862) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612375) (lf 98415686189068) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 122058407919676) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 136352529055816) (lf 33537319477269) (lf 33537319477269)) (node (lf 9298010295745849426076) (lf 1116988376643207214) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711999657) (lf 1048695) (lf 16711999657) (lf 16711999657)) (lf 3359031))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855876) (lf 1144008873553674264) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794255) (lf 9150449850652492824628) (lf 1794255) (lf 1794255)) (node (lf 2023603) (lf 84671925010446) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 131954482855966) (lf 1155085) (lf 1155085)) (node (lf 417827) (lf 837755297430192156) (lf 417827) (lf 417827)) (node (lf 14967038163) (lf 1144031961552699464) (lf 14967038163) (lf 14967038163)) (node (lf 70926889492541) (lf 8781713113267584204826) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10268893319) (lf 131953476067380) (lf 10268893319) (lf 10268893319)) (node (lf 9150449853405299277976) (lf 1144046257351671838) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 9530433550) (lf 6913040483) (lf 6913040483)) (node (lf 3326223) (lf 122059079008326) (lf 3326223) (lf 3326223))) (node (node (lf 52229017165851) (lf 1008923977362178134) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114341567) (lf 131954281644096) (lf 17114341567) (lf 17114341567)) (node (lf 8255299691) (lf 7231790284410349322248) (lf 8255299691) (lf 8255299691)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 878307490654584856) (lf 4630814725) (lf 4630814725)) (node (lf 2751782921) (lf 9371810764144247308312) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 1080969476167958586) (lf 7449731143) (lf 7449731143)) (node (lf 7852564565) (lf 130851414065166) (lf 7852564565) (lf 7852564565))) (node (node (lf 11745222791) (lf 1026927928699289640) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460773) (lf 1144000075715379228) (lf 134702859460773) (lf 134702859460773)) (node (lf 136354475983060) (lf 1135039061720793172) (lf 136354475983060) (lf 136354475983060)) (node (lf 115457138711704186634616894) (lf 999907975236206624) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10330428900450345598984) (lf 1116999922454822970) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504349) (lf 7084333443002902364200) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497681093) (lf 107764152565792) (lf 130307497681093) (lf 130307497681093)) (lf 3408159)) (node (node (lf 999903581552459926) (lf 1135030264486920288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96718788228421268288241696) (lf 1008923975818674262) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127639725) (lf 8707745983091911983112) (lf 139104127639725) (lf 139104127639725)) (lf 3375445))) (node (node (node (lf 4764803079) (lf 878297595318222876) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 6862900449926877265948) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843405) (lf 963875879145504832) (lf 1843405) (lf 1843405)) (node (lf 974951) (lf 90169885884436) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 123158389948512) (lf 14161240211) (lf 14161240211)) (node (lf 2023609) (lf 9372080982320913285148) (lf 2023609) (lf 2023609)) (node (lf 1126021967331868826) (lf 1144052859924365436) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889590881) (lf 108862657576996) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10404369013426501148690) (lf 131954281373760) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021037) (lf 131952670212136) (lf 139100906021037) (lf 139100906021037)) (node (lf 13208400242012121219110) (lf 1071960077420576828) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162411)) (node (node (lf 10625756967207516225560) (lf 138554572365948) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11953868501719538221060) (lf 1144052855360962684) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503584176538449985582) (lf 7231817308207136849932) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 8264852997332330070040) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 9150593962542034059310) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974509) (lf 8781541968785162420236) (lf 1974509) (lf 1974509))) (node (node (lf 9740205143286557491204) (lf 1134992877333479452) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130853629116558) (lf 1116987276057837596) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295916741) (lf 1080989267780206656) (lf 14295916741) (lf 14295916741)) (node (lf 16980599019) (lf 90170288537626) (lf 16980599019) (lf 16980599019))) (node (node (lf 7822122132367603810436) (lf 1116999921649516590) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639529) (lf 864777994706092062) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 891811141905858572) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326217) (lf 108864805060676) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799962124) (lf 139651063988296) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362592303) (lf 98967589814324) (lf 4362592303) (lf 4362592303)) (node (lf 16712081577) (lf 129754385612908) (lf 16712081577) (lf 16712081577)) (lf 3506487))) (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 9371729699350954491928) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 1144013269854912564) (lf 1925315) (lf 1925315)) (node (lf 1859795) (lf 6936714440123032567822) (lf 1859795) (lf 1859795))) (node (node (lf 147336437276676) (lf 94569275416616) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466531) (lf 1080966175619760156) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 1144037459110920264) (lf 14430036119) (lf 14430036119)) (node (lf 139104664527037) (lf 999889283538255904) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429708439) (lf 1135014320561684532) (lf 14429708439) (lf 14429708439)) (node (lf 105016045559963) (lf 837764099965665320) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007331) (lf 98415821193230) (lf 15504007331) (lf 15504007331)) (node (lf 3277077) (lf 8707863110767084290118) (lf 3277077) (lf 3277077))) (node (node (lf 52228882915343) (lf 1117010364661170262) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 117659287601224) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 8191047997842755108872) (lf 16846266603) (lf 16846266603)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 1026927927625547800) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1080987066072563736) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731087) (lf 131953878171706) (lf 7449731087) (lf 7449731087)) (node (lf 16712114405) (lf 6051225691885624573972) (lf 16712114405) (lf 16712114405))) (node (node (lf 9597722761) (lf 1116999921246863400) (lf 9597722761) (lf 9597722761)) (node (lf 9002857885867424759972) (lf 1080981568782778396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354475983000) (lf 1144046261109768278) (lf 136354475983000) (lf 136354475983000)) (node (lf 140203773386943) (lf 14898937888) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268876937) (lf 105562444988480) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311925) (lf 9371729708147047514152) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 974880) (lf 15906676933) (lf 15906676933)) (lf 3277089)) (node (node (lf 35736342749213) (lf 131956697751652) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953567420) (lf 131956429127776) (lf 12953567420) (lf 12953567420)) (node (lf 132507057627309) (lf 122054918258696) (lf 132507057627309) (lf 132507057627309)) (lf 3408215))) (node (node (node (lf 4764917767) (lf 878307490923020316) (lf 4764917767) (lf 4764917767)) (node (lf 103365704188044) (lf 1080950782456741916) (lf 103365704188044) (lf 103365704188044)) (node (lf 5839167571) (lf 131954280824896) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 7231970434992514236436) (lf 2023655) (lf 2023655))) (node (node (lf 29139004497941) (lf 136350985707640) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564839) (lf 810742501530304542) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 806234502379896840) (lf 69825498701855) (lf 69825498701855)) (node (lf 14167680482238421270592) (lf 129753378816036) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 8043492070650799079562) (lf 1116999922857476160) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 9298167911833444024360) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007367) (lf 1071964475467087940) (lf 15504007367) (lf 15504007367)) (lf 3326251)) (node (node (lf 11208532131) (lf 1135043454868357240) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 9297969756748374245422) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192058031) (lf 846753699786391564) (lf 132507192058031) (lf 132507192058031)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 837764098891923480) (lf 125906229502117) (lf 125906229502117)) (node (lf 876635) (lf 9298276001523035996206) (lf 876635) (lf 876635)) (node (lf 1007667) (lf 130851279847436) (lf 1007667) (lf 1007667))) (node (node (lf 10268778631) (lf 878294296917508126) (lf 10268778631) (lf 10268778631)) (node (lf 167130062766120) (lf 7084333436405832597532) (lf 167130062766120) (lf 167130062766120)) (node (lf 16443416725) (lf 9371981922920320254016) (lf 16443416725) (lf 16443416725)) (node (lf 17114816731) (lf 108861986488346) (lf 17114816731) (lf 17114816731))) (node (node (lf 7822230220957885309060) (lf 1144021519413788718) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 1008893184392626206) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918370892693662) (lf 1062947927746248716) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3260685) (lf 122058944790596) (lf 3260685) (lf 3260685))) (node (node (lf 103914386137229) (lf 1035944475614822484) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 1144013272942362676) (lf 4228341791) (lf 4228341791)) (node (lf 136354878750888) (lf 5682236760618164142088) (lf 136354878750888) (lf 136354878750888)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 15503532199) (lf 8486340027006813945880) (lf 15503532199) (lf 15503532199)) (node (lf 8634058124478226382986) (lf 9371954894725486215220) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2007157) (lf 103363622961166) (lf 2007157) (lf 2007157))) (node (node (lf 7527046286980775231620) (lf 878304193193394216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 7822284264148849655836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150809) (lf 136355548954696) (lf 14430150809) (lf 14430150809)) (node (lf 139105000063164) (lf 12616957984) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 18143619768341) (lf 878307492936286266) (lf 18143619768341) (lf 18143619768341)) (node (lf 1126004373065261234) (lf 1008900885806055464) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 64328745918533) (lf 891811142442729492) (lf 64328745918533) (lf 64328745918533)) (node (lf 3424537) (lf 1071965571556163654) (lf 3424537) (lf 3424537))) (node (node (lf 122606218076311) (lf 1144031966183538774) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592317) (lf 136350985551944) (lf 4362592317) (lf 4362592317)) (node (lf 1941613) (lf 999873890375434248) (lf 1941613) (lf 1941613)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 1116999920173121560) (lf 11074183301) (lf 11074183301)) (node (lf 12416524453) (lf 1117024659184746520) (lf 12416524453) (lf 12416524453)) (node (lf 1695887) (lf 9298167921729048674362) (lf 1695887) (lf 1695887)) (node (lf 16980549845) (lf 738671705165398036) (lf 16980549845) (lf 16980549845))) (node (node (lf 9530605704) (lf 95669055479854) (lf 9530605704) (lf 9530605704)) (node (lf 466967) (lf 9298167905236374257692) (lf 466967) (lf 466967)) (node (lf 8255168603) (lf 1144046261780856928) (lf 8255168603) (lf 8255168603)) (node (lf 1148553160883421374) (lf 1062971565098647584) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1269787) (lf 963875882702389312) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767516) (lf 7084387486198430908456) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15369543845) (lf 891811143516471332) (lf 15369543845) (lf 15369543845)) (lf 3260709)) (node (node (lf 53330676293663) (lf 131956831969382) (lf 53330676293663) (lf 53330676293663)) (node (lf 565315) (lf 1135032461966671972) (lf 565315) (lf 565315)) (node (lf 9298240007368016167084) (lf 1062924287440945160) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490139))) (node (node (node (lf 13355786375) (lf 954870333855924252) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 13872528070710259515448) (lf 107762072190996) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83417800140907063963435012) (lf 139651064365182) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2023591) (lf 954857689606422558) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 9127223304) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293443) (lf 8781650068370359042084) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1144021520621748288) (lf 1286173) (lf 1286173)) (node (lf 103915996946589) (lf 1144046258022760488) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407143526599) (lf 1071965574978715718) (lf 131407143526599) (lf 131407143526599)) (lf 3309873)) (node (node (lf 1351717) (lf 1144052853146370172) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 9297996778346138517550) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203773485231) (lf 1062926485121400844) (lf 140203773485231) (lf 140203773485231)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 1026915283241828376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794253) (lf 9297996781644673400884) (lf 1794253) (lf 1794253)) (node (lf 2007267) (lf 81373390077966) (lf 2007267) (lf 2007267))) (node (node (lf 756688309476966532) (lf 963857191004717086) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 167130062766120) (lf 6862999529118679597084) (lf 167130062766120) (lf 167130062766120)) (node (lf 12618104422856248672326) (lf 9298276011418640646208) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372081034554964132026) (lf 129752707727386) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5838725143) (lf 107214463893556) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 9150593953745941037086) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818464) (lf 846775145766289422) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211535) (lf 8707863109667572662340) (lf 3211535) (lf 3211535))) (node (node (lf 103364630364300) (lf 1117009268907638868) (lf 103364630364300) (lf 103364630364300)) (node (lf 8523341855) (lf 1116994973712973882) (lf 8523341855) (lf 8523341855)) (node (lf 7449976939) (lf 7305550239107557474312) (lf 7449976939) (lf 7449976939)) (lf 3309885))) (node (node (node (lf 2483134469) (lf 878294296514854936) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 7822284261949826400280) (lf 15503581351) (lf 15503581351)) (node (lf 15906480325) (lf 9372062981116543303732) (lf 15906480325) (lf 15906480325)) (node (lf 8121131061) (lf 108861181181966) (lf 8121131061) (lf 8121131061))) (node (node (lf 1216014783430647814) (lf 954870334661230632) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103916265447589) (lf 9150449837458353291292) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950549) (lf 1144050653250650184) (lf 16711950549) (lf 16711950549)) (node (lf 70927023726687) (lf 1062957271447273504) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 31338296188937) (lf 1026927929907249210) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548349) (lf 1116987276863143976) (lf 1548349) (lf 1548349)) (node (lf 13134604253569890156580) (lf 16577101844) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244315) (lf 130857722298476) (lf 3244315) (lf 3244315))) (node (node (lf 122606218043535) (lf 131956429316192) (lf 122606218043535) (lf 122606218043535)) (node (lf 8657575997) (lf 1026937274816561236) (lf 8657575997) (lf 8657575997)) (node (lf 1639378441399517284) (lf 738665114269679624) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3490121))) (node (node (node (lf 1105927) (lf 711654512359882780) (lf 1105927) (lf 1105927)) (node (lf 7181131823) (lf 9372062965723380514840) (lf 7181131823) (lf 7181131823)) (node (lf 16040845519) (lf 1144046259230720058) (lf 16040845519) (lf 16040845519)) (node (lf 16443416757) (lf 999880487445200916) (lf 16443416757) (lf 16443416757))) (node (node (lf 5570207763) (lf 107215270019136) (lf 5570207763) (lf 5570207763)) (node (lf 1515699) (lf 1135039057962696732) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 1117024664285020260) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841345) (lf 7305793448880598712356) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 50031738740763) (lf 1026926277485690944) (lf 50031738740763) (lf 50031738740763)) (node (lf 139101174472891) (lf 1080969474959999016) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705543946405) (lf 98417297588260) (lf 134705543946405) (lf 134705543946405)) (lf 3408169)) (node (node (lf 53330676293657) (lf 1144040758518464614) (lf 53330676293657) (lf 53330676293657)) (node (lf 1728707) (lf 138554572636284) (lf 1728707) (lf 1728707)) (node (lf 9298240007367613317292) (lf 7231790286609372577804) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 1008913529384468508) (lf 13355901063) (lf 13355901063)) (node (lf 909359) (lf 810742501396086812) (lf 909359) (lf 909359)) (node (lf 8043744303020015894674) (lf 8265105220901695832128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114361) (lf 122055723565076) (lf 16712114361) (lf 16712114361))) (node (node (lf 99516071190675) (lf 878307492130979886) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 1116987276192055326) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 1062947927477813256) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 7305793462074738245692) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 125357412614216) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084401006900703232156) (lf 864786797510000686) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16711999717) (lf 15839158380) (lf 16711999717) (lf 16711999717)) (lf 3424565)) (node (node (lf 10773132748219717271556) (lf 6641530511643681980440) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217785703672605851654) (lf 1080969475362652206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9372026984762366017710) (lf 8191093036038052151308) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3342701))))) (node (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 6862900447727854010392) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035941177349128326) (lf 1144009971320029230) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194349) (lf 8781532961585907662860) (lf 16175194349) (lf 16175194349))) (node (node (lf 40134925950981) (lf 131954482839580) (lf 40134925950981) (lf 40134925950981)) (node (lf 131404458745999) (lf 1008900885000749084) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287650685304852) (lf 9150593972437638709312) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8523833435) (lf 10335027226) (lf 8523833435) (lf 8523833435))) (node (node (lf 117110136316053) (lf 1035935128356700206) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 8264979101420431556638) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 806234502648332300) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227913) (lf 129754989428796) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 138551552344136) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808193998979228) (lf 1144009974407479342) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16712081637) (lf 2023552) (lf 16712081637) (lf 16712081637)) (lf 3408183))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 6862972505321892069400) (lf 1368103) (lf 1368103)) (node (lf 1925327) (lf 9371810779537410097204) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 8781343811501069385742) (lf 2056419) (lf 2056419))) (node (node (lf 147336437276676) (lf 1116999920575774750) (lf 147336437276676) (lf 147336437276676)) (node (lf 417811) (lf 7896044218846057807900) (lf 417811) (lf 417811)) (node (lf 14430134471) (lf 131956428505160) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025499227619388) (lf 882795691481792544) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429659287) (lf 131954483036212) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 9298275992726942973982) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 16577052686) (lf 15504023779) (lf 15504023779)) (node (lf 3178773) (lf 129755660517446) (lf 3178773) (lf 3178773))) (node (node (lf 52229017165847) (lf 1026938375871692886) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819325103) (lf 1116998272247857216) (lf 12819325103) (lf 12819325103)) (node (lf 909419) (lf 7305577260705321746440) (lf 909419) (lf 909419)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 107212584845336) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 1008889885857742872) (lf 2751766537) (lf 2751766537)) (node (lf 5302181903) (lf 9150449853951027707962) (lf 5302181903) (lf 5302181903)) (node (lf 7852564533) (lf 9530507278) (lf 7852564533) (lf 7852564533))) (node (node (lf 11745353871) (lf 1035935127954047016) (lf 11745353871) (lf 11745353871)) (node (lf 134702859460757) (lf 1080980469271134236) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159665344664) (lf 9372081013107238862932) (lf 123159665344664) (lf 123159665344664)) (node (lf 115457101795695841518534718) (lf 1062958370958917664) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893333) (lf 1135014320964337722) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 8264925063722461151272) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497681061) (lf 135802839924768) (lf 130307497681061) (lf 130307497681061)) (lf 3440927)) (node (node (lf 999903581552459918) (lf 1144037459983581280) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 1117010366875762774) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104396091621) (lf 108860778528776) (lf 139104396091621) (lf 139104396091621)) (lf 3391829))) (node (node (node (lf 1543626759) (lf 878300893853155356) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884133) (lf 7084261378811794538524) (lf 130304812884133) (lf 130304812884133)) (node (lf 1974477) (lf 1008911876090298432) (lf 1974477) (lf 1974477)) (node (lf 974935) (lf 8191093040436098662420) (lf 974935) (lf 974935))) (node (node (lf 7748434236364146507923) (lf 125355869429860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 774711505487986718) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 9372081032898448162936) (lf 1826911) (lf 1826911)) (node (lf 70926889590849) (lf 8781541981979301953572) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 102815008792731) (lf 131954280783936) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021021) (lf 1144006672785145896) (lf 139100906021021) (lf 139100906021021)) (node (lf 13208400238163494748198) (lf 891820490371940420) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195179)) (node (node (lf 10625756967207516209176) (lf 138554572824700) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11953940559313576148996) (lf 6862999539014284247086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203907735787) (lf 84671790792716) (lf 140203907735787) (lf 140203907735787)) (lf 3391845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 6862945483724127797272) (lf 99517413531813) (lf 99517413531813)) (node (lf 180324806475784) (lf 9150620984139798331438) (lf 180324806475784) (lf 180324806475784)) (node (lf 958547) (lf 891789700623810572) (lf 958547) (lf 958547))) (node (node (lf 9740205152082650513412) (lf 1135014318951071772) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130854635823246) (lf 1135001674567352348) (lf 130854635823246) (lf 130854635823246)) (node (lf 14295916693) (lf 9298185939426093072448) (lf 14295916693) (lf 14295916693)) (node (lf 16980599003) (lf 103364428267546) (lf 16980599003) (lf 16980599003))) (node (node (lf 7822230220957885309074) (lf 1135002772938129454) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639513) (lf 8265006123018195828766) (lf 8120639513) (lf 8120639513)) (node (lf 8265145767599913156766) (lf 12013633548) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178765) (lf 8191246189211708604484) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 963886881576763476) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 954862088592457780) (lf 4362592287) (lf 4362592287)) (node (lf 136355549855972) (lf 130853897240686) (lf 136355549855972) (lf 136355549855972)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 6862999526919656341528) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 1080987067951611956) (lf 1925339) (lf 1925339)) (node (lf 1859763) (lf 90169483231246) (lf 1859763) (lf 1859763))) (node (node (lf 10537246853) (lf 107213927809064) (lf 10537246853) (lf 10537246853)) (node (lf 1466515) (lf 9150422815860589019164) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 1144039658134208584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000128748) (lf 1062939679260966944) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14429642887) (lf 1144013270727770164) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 94569274867752) (lf 138001394393243) (lf 138001394393243)) (node (lf 8634112179769926238370) (lf 135799216537614) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227927) (lf 8781650087062056714310) (lf 3227927) (lf 3227927))) (node (node (lf 86441664369572614550798358) (lf 1117010368419266646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 123156845822024) (lf 17114325167) (lf 17114325167)) (node (lf 16040943843) (lf 846751500763136008) (lf 16040943843) (lf 16040943843)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 131951597019160) (lf 10000375941) (lf 10000375941)) (node (lf 11342766245) (lf 9150593950447406153752) (lf 11342766245) (lf 11342766245)) (node (lf 1695943) (lf 1144016568389795898) (lf 1695943) (lf 1695943)) (node (lf 16712114389) (lf 7231817312605183361044) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171597) (lf 1134999474403246120) (lf 1171597) (lf 1171597)) (node (lf 9002857885867424759956) (lf 9371909845535072895004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354475966616) (lf 9371972933313251541088) (lf 136354475966616) (lf 136354475966616)) (node (lf 1148555360443678942) (lf 15838576672) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393365) (lf 107215269199936) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311901) (lf 6862999535715749363752) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676901) (lf 2023456) (lf 15906676901) (lf 15906676901)) (lf 3178789)) (node (node (lf 53328528793629) (lf 1117018065000661092) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953567416) (lf 1117015864433901664) (lf 12953567416) (lf 12953567416)) (node (lf 139104127590573) (lf 129751499767816) (lf 139104127590573) (lf 139104127590573)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 85771235688476) (lf 9597689991) (lf 9597689991)) (node (lf 129753983254668) (lf 9371657643955939688476) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107619411) (lf 1116998268757803072) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 7305757411287486660628) (lf 2023639) (lf 2023639))) (node (node (lf 46731190542357) (lf 136352529481848) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564823) (lf 837764099294576670) (lf 1564823) (lf 1564823)) (node (lf 69825364451415) (lf 846775145363636232) (lf 69825364451415) (lf 69825364451415)) (node (lf 14167680481138641207360) (lf 130852890460196) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 8043618172539944263818) (lf 1135012668542779456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 9371954888128416448552) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040911047) (lf 1112519962998456388) (lf 16040911047) (lf 16040911047)) (lf 3178801)) (node (node (lf 15235063971) (lf 1135043458626453624) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 7084387489496965791790) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203907735759) (lf 882782497342226444) (lf 140203907735759) (lf 140203907735759)) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 954857689203769368) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486246157188972610) (lf 7896044232040197341236) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 111830139851395718072385586) (lf 9396289548) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11342520455) (lf 878297595452440606) (lf 11342520455) (lf 11342520455)) (node (lf 167130062766120) (lf 783712101901647900) (lf 167130062766120) (lf 167130062766120)) (node (lf 1098995421161226388) (lf 1117024661869101120) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816699) (lf 8781541976481743814682) (lf 17114816699) (lf 17114816699))) (node (node (lf 1237015) (lf 878304193998700596) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 131951999123486) (lf 16711622837) (lf 16711622837)) (node (lf 9371950412022486253726) (lf 1071955127001006092) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453))) (node (node (lf 846763051944411276) (lf 131955623551060) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341883) (lf 864793394579767354) (lf 8523341883) (lf 8523341883)) (node (lf 136355549855912) (lf 639585916024897544) (lf 136355549855912) (lf 136355549855912)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 9150422813661565763608) (lf 11745419427) (lf 11745419427)) (node (lf 1679557) (lf 1117024661063794740) (lf 1679557) (lf 1679557)) (node (lf 8389599349) (lf 107761669537806) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171471) (lf 864783496760524840) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 8265006121918684200988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950551) (lf 138554572243016) (lf 16711950551) (lf 16711950551)) (node (lf 1139548161054703804) (lf 891820483057057824) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18143619768329) (lf 107214866546746) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150620029082) (lf 1026915284315570216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162274341) (lf 9932529684) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490073) (lf 129757271130206) (lf 3490073) (lf 3490073))) (node (node (lf 105014032031887) (lf 1026943873429831776) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592289) (lf 138550008840264) (lf 4362592289) (lf 4362592289)) (node (lf 68726792478821) (lf 74775380885512) (lf 68726792478821) (lf 68726792478821)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 1135014318682636312) (lf 13221666949) (lf 13221666949)) (node (lf 11342749833) (lf 1135039057694261272) (lf 11342749833) (lf 11342749833)) (node (lf 14966972615) (lf 9150620990736868098106) (lf 14966972615) (lf 14966972615)) (node (lf 16980549813) (lf 882786895388737556) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 107214062059566) (lf 1204243) (lf 1204243)) (node (lf 516119) (lf 9371954881531346681884) (lf 516119) (lf 516119)) (node (lf 6376087579) (lf 9298276029010826690656) (lf 6376087579) (lf 6376087579)) (node (lf 9408965512754617893054) (lf 1071978764487606304) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 32437673631771) (lf 963877535526600768) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557187765) (lf 9297996775047603634216) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081079493) (lf 12013830180) (lf 134706081079493) (lf 134706081079493)) (lf 3309861)) (node (node (lf 35736342732825) (lf 1117019160754192486) (lf 35736342732825) (lf 35736342732825)) (node (lf 581699) (lf 1144039661221429348) (lf 581699) (lf 581699)) (node (lf 8855504637150434525356) (lf 78074720927756) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162463))) (node (node (node (lf 10134610055) (lf 963856091493089308) (lf 10134610055) (lf 10134610055)) (node (lf 385063) (lf 8264898035527627112476) (lf 385063) (lf 385063)) (node (lf 14698602707) (lf 1080980471687053376) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264583224) (lf 108861583835156) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 83418980732527781374738436) (lf 878300895061114926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023575) (lf 963864888861179934) (lf 2023575) (lf 2023575)) (node (lf 105784551419033653416149022) (lf 12013600776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3318163) (lf 999889285820432420) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 116561319460936) (lf 18143888236565) (lf 18143888236565)) (node (lf 139100905971885) (lf 9298275998224501112872) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143297191) (lf 108863664685126) (lf 131407143297191) (lf 131407143297191)) (lf 3326257)) (node (node (lf 55528894275619) (lf 1144052856904466556) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 864786790799114286) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773452463) (lf 1071933684510359564) (lf 140203773452463) (lf 140203773452463)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 131952939302936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925325) (lf 7822284277342989189172) (lf 1925325) (lf 1925325)) (node (lf 2007251) (lf 6051225688587089690638) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 1008893187278503966) (lf 1155211) (lf 1155211)) (node (lf 20401618984) (lf 7084360458003596869660) (lf 20401618984) (lf 20401618984)) (node (lf 12618104422856248672278) (lf 9372062987713613070400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 130852219371546) (lf 2072701) (lf 2072701))) (node (node (lf 84023517438318590189256710) (lf 954870335466537012) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416524441) (lf 9298167906335885885470) (lf 12416524441) (lf 12416524441)) (node (lf 1585337444088922144) (lf 882803942785318926) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3244303) (lf 8781650085962545086532) (lf 3244303) (lf 3244303))) (node (node (lf 103364630315148) (lf 1135023667417153620) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575611) (lf 1135009372222488634) (lf 12953575611) (lf 12953575611)) (node (lf 7315742819) (lf 78074452492296) (lf 7315742819) (lf 7315742819)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 878300893584719896) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 8265006119719660945432) (lf 15503515783) (lf 15503515783)) (node (lf 13758931085) (lf 9372080995515052818484) (lf 13758931085) (lf 13758931085)) (node (lf 8389566565) (lf 891790800135438350) (lf 8389566565) (lf 8389566565))) (node (node (lf 1216014783430770703) (lf 963877533915988008) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103916265447573) (lf 9298023790048298139676) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101239449) (lf 1144052852273938504) (lf 15101239449) (lf 15101239449)) (node (lf 70927023726655) (lf 1071964470836232224) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 84626873552489231146975240) (lf 131953878720570) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026805) (lf 1135001675372658728) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676963) (lf 999897533499818004) (lf 15906676963) (lf 15906676963)) (node (lf 3293467) (lf 15838740588) (lf 3293467) (lf 3293467))) (node (node (lf 122608365592719) (lf 1117015862219309152) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862567457) (lf 1117009267364134996) (lf 70922862567457) (lf 70922862567457)) (node (lf 200119438647396) (lf 103363220307976) (lf 200119438647396) (lf 200119438647396)) (lf 3162443))) (node (node (node (lf 1006706695) (lf 756690508633669660) (lf 1006706695) (lf 1006706695)) (node (lf 163831125229602) (lf 9372080980121890029592) (lf 163831125229602) (lf 163831125229602)) (node (lf 14966972559) (lf 9298276008120105762874) (lf 14966972559) (lf 14966972559)) (node (lf 9298276040562678857908) (lf 1062930883167911956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10134659219) (lf 13087637576) (lf 10134659219) (lf 10134659219)) (node (lf 1564857) (lf 1144046257217454108) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 9372081021903331885156) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808609) (lf 107763145932836) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10404368998033204142098) (lf 1026927930309902400) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916399665325) (lf 9150449844055423057960) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074083391570215076) (lf 882808893070671932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457321)) (node (node (lf 10625612834976808796184) (lf 1144040762276560998) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1859779) (lf 139654084264062) (lf 1859779) (lf 1859779)) (node (lf 1957999) (lf 7305577262904345001996) (lf 1957999) (lf 1957999)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 1026927927893983260) (lf 13356032135) (lf 13356032135)) (node (lf 3154436111) (lf 837764099160358940) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 1080981571198697536) (lf 1744981) (lf 1744981)) (node (lf 2039993) (lf 129752305074196) (lf 2039993) (lf 2039993))) (node (node (lf 86321931657349) (lf 107214061240366) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825639465) (lf 1135001674701570078) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 1071955126732570632) (lf 123710025162911) (lf 123710025162911)) (node (lf 3547567) (lf 107764756545596) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 126456924258376) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401697964) (lf 1008901985586118702) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023721) (lf 15973376110) (lf 15504023721) (lf 15504023721)) (lf 3473717)) (node (node (lf 10773348927599102173218) (lf 6862891440528599253016) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98531217821732469624815622) (lf 9298023799943902789678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855513644349823500462) (lf 738667313292935180) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p27075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bec7da89188df70cf41868661013e0a8431e867711b6205c2e586fb0ef60adc471c1f504dd23063ae887310be23ec7ea86df11e52236330863b1eae19dc3e5cfd10f9521ce42f870110e626ec446885f1fb221ca446c88d1f6e238a446c37111c521ce3ae8701118221bc4ac8873137521de16d8f6b0eb521ce1498fbd120521be7df897290bf23ec3ae870112de3f544e147839e9e239a380c8fb0146027c380888d03311bfe37f878285730a8415c47018eba23ec25f8fab10e618ec25c887708da1c0442f830d0cc221ba7eec14d01a93f6e335868b0d9d3f661b683cc9f571c0447d88e7111b05347d5488188da21be33b8487102e1f1e41587c68e031c047a7885e8e0323ec25c84bf0eba1984186888d1e9e21cc43788770c7619dc40a87010f9611b43308fd907ee22043368fdb10ba04747ab84e709ea224434586cf0bd622127edc0a30142070c0918503038222441d186e110d53f6605180a10942127408e84e703862172446c8fb0eba223437386d91e9e22444358fd5863636727a7c0e91e9e028c04f8fd4911b028c04f888d1faa03a47a74fd786d60f327eac18302ee379a4b0c0a3013e25827e9c0a3013e008c009810d02220de40ce4fd1906a20524f2c9e50dce25923afc8090ebd3f3e05180a10a06070a7dbc09f04e2027c01280130b92088413648f391e60dc47db4fcd8b961ad27e5c6090d5d25ce4b986eb138d1e8e3d18819903620624fac3b1094a143a4e1c9f5138e1b644e149f58dca1b7c4fa4fbd81423ef27e4c87b0dbe22427ddc66b0d6a1a2c7dd4fc78146027c0ce4fc58caa195c0884fc38ca61aca7e0c737103d0b4e15482d29f7f1b7c37089589f7b17c41464fbb8c0e1b427dbc09f13d23ee447941c79f6e071a7dcc5cb04e13ede36f86eb12e6236c4b2868b0b961ac27dac36d06ee236c37588e29f6719dc15b8fb1937e205a4b7c1c713861b9c4ac41c78dca1bac4b741c383860bbc0e346fd88da1bf43e484868e971c44412874a9f5f189c3574fad8d6612540884fa78cae1aca7cac68b0d651e9637f87a491cf028c04f88e69e9f028c04f8df11cb638ce0be8e869b3b0e941e7473590361cd23f8c8090fe1275e4eb814090171c04405861693db3e9439849d78e6626fe415877a935b0b8c16f80a3014207024cdc6970da51e16380878505b51fae41a87ea930705044b5c2db1ed61cc24b0c37303392576345863292ab006c009809c929b10c421480a30142009c012801b0026143c7ca81c0925315c417c490f8cb60b42485c21b0abd23ee050809f0036004c476c09d01a9239e7288de111b305e472d47378dfa1cda3b0c2ab0ec12356155866b0d2e18ca467c2e70c65232e15482cc85a30aa4168475d9f4e3eb4050809f0eba22b604180d490871a2c357475d8c16183404f8025002625ac3ae867f0b0e19ec456827104de08841b4837706ea0b0c42188b7119e1ba423488c09087006c00988cb1086027425d84c105261084009802707de006c2148407129a25844ae895512a20fdc1f18f0c9087006c21484071b3a0a4c4a6896107ee255425984bb10860a4c4a848438842004c01383ef052625344ae886b10860f8c0778da4919723ec48786e908d2240a456c8d5115a004c012821f0842009c1f788e711da07e446c82a905a2232c6e185371b9d23b6050827b04fa38ca465c01b0026214e0a6809c8ebb25ac30688cb13ae260c2ca890b04521d7447647618d2e3d3a3aec09f04e209bc19e81f5042a24a415082ff04961d743b086fb0dfa1dec3de82b7056a103c321864907ee27b44cd89ad06f612d444480ed10a525ae30685810af623b44b58469137d25ae04f8025002609c4137822106d20ddc4b586e913d93676050827b1b393e9e7d3860b1f5937061fb8dc09f5b10a4210801b002627847d5809d098611aa7d5c0a1013e03527d4c5a30b753e9e050828c9f4b20d43e5428f8d161b42146c28d05da0a3a396c1ed04811ae6401872c85970aa416546b58d72186c35a4fa385561a4419c4fa185560cca1e8c6550d6d0f361e882df07993e7e5b18b5b0dbe2d7a7cecc9719c21b746714f9b874a1b4a7ccc4a908091fe63fc87ad90261eb2251c66709453d2e0298f4a880f0f6c20349f193e226fc371896a9f2f0e341c9839b18913e5609181210a1e10c40174f93807a3e460548f8f85323e3638888250ee13e2e41187648de702a438986f30f5a0f9a7c4c3d50a6e01141f34f87847208dc2ff476b8ca618ca37bc6f70ed53e162d484349f071ebc3abc7db0ead3e0626d86329eff18242d485d68ecf20943b34f7d850202f27bdc0bd1ebb3d743b34f7989be10d23a9c03d0ea602a27bbc60d0bad3dd60228247081a01940474f738b4e09f41304f7186360f3a7b7c82b10191ece41187b29edb168c2dc4f6b906a1e127b4c76510461c3a7b3c06b01793d961d8868b1ea9104e05e841304c13d8e387871b90461c6a7b0c8230e713d7e39d8f5d904a1c727adc7fb0fb61c5a3a9c2010e260b5e409875285ab0b5416b83c49eb3190435347e18fc61f827abc46d093d3d5633585030da53d4e07d80ff005d3d46336823505f13d3e1d5833a866f0eac34b83369e9b11840654f4b887e0fba7a4c66b0bee3d1e11e85789e8b12bc09384ce8a77149429d4ccb8cca199c6654f438a4a1592339c6610ce5) (q (ReplayFast.packedGroup 6 0x403e7008e8f9d6a05e4747500d8e0a1c464128710a0171484235500987b201641f74f6b81463daa19bc2ab066d401e4ad89750dbe25b2802c6950599400e5bb8b6d0dbe2dea800cf8d05353f9618d8fe502a506060c0818702f6379a0c0cdf103023a1a7ffc6a51c8d3ff615881109ff71d340ef4ff985c20a2a39cc73901ee208c3934ff787760a6a7fac55504411dde3cf87769fd700447f5447188e218ca406c80d0c2d3fce027818f1fe303840894fef82460eb40e04fed803e087a7f5c01f04353fa629885b89fcf11a46364729804210d2049c8250e510246049800101213f9617783c69fc70ec4166472b90261caa3efc8190fbd1f3e40d87ce9fc308c41454fdf8c6614ac2948594866b0aac19a4fd583be1ce441187489fa70ca45324fd1886a3f2e2d885af0c653f261dd81e29f8f06847dfc27b01713ef609c80351f77036c07a4fb9805610d27dbc6cd0a253ed634883349f670f7c31947f7904a1fda5abc27b05352d4e5ab833f16a51fde3fb85ba9f570b040884fa39f161fd2479c41111e51e6e401879a8e331e7c38c474d90061d327cac77105351d963b288230edd1fbe3f7881b106d3dae07084df02d93d3e04481e69ce702c45d44e6f806602a2727c66f0cd614326eec033011d27d6144860493e3275c05449e9892604324f2cf5b0155278620d842113bb0abc156802e93af3d6c2dd47758fb61dd24e1c259029602724ddc03b0306029a4d4c22b1e85266e01d80ad1eb616e23fdc7db0ff5145621f80b48a2314542128510932f109c217850e8da717bc2f38434866719ac1d5899a859b19ac369420985560d7c16782cd0666015410480e1005d25ce02683f092df0aa40808315059d2566155895892cb27944f0496183d61d4a3e1c7c3082d25661d483328e0f204c38349518e3a253641287f690bb066442e49498b1a1332214c431085225341d2850c927f0e94499c31d079d0cae1518157065524be151832a924b0b8c16f81c0906720d4419491989ae06b40af490385de0f3a479c0db02bd236e3c880a891471c743d5c8250f552216305846a9103057c439cf610e1d1e4638c879f0f611e0e1b6810a8efb111c03580ab0e033d8c05d467990361df20e3c0f10571065e41a8790804f198433c4023875a0a22009c19708d2065c0e380a3013e1c044b28027097a195425f84b113c2213c4d4830f0dc2046c4f4868b1eca1acc451833d03a2004c1bc89250c7a06640748872802722143c186550d161abc359866b097e10cc21080230026123c46d810a804f028c04f80270332009c0e381970e02259407489970146027c0ce8fd306f2130c25c892513c226a417e86490cc22202013c1c7032e1c044b28433086210840138023002622143c1810d0226130c25c82a90cae278423e86e113d219ac34586b30d5e18cc1bb853f0bad1c064b088850e02240c35a831908661084011801307961e0c17381130cae23ca481c961110a008c009836d02261e0a380c961110a008c00984bf1206009c25f865512c210cc210802300261acc35a86290c5623cc0858701092d23ce18c88f3059a083c2eb490386da042c3c148f38ca60c64154836d04260b32473ce571bba05e472748db86ee175c15488cf8a7e18ca460cfb1057122de1bd85d6912319ac27e86d305de12ba43dc0ed10e7275c15c486f8ad618ca0cbc19710bf10a4210846a8ef70a8431e877a90b312a4287475d87460f3a0cbc1c70b1a065c01180130eba195432b84cf10b20dcc089885f0f0621ea42fc31f1b39216630581c70b1a1d7432a88590c32133c18f8657032e186c2c480a3013e009400986d105da21cc1bd81990446053412d477b8cc20c0c7d9475d804e10cc01281c70b12160c297858d0ef60b9418c875d10b11dee0e3858d0ef60bc433583cf10b11dee0e385890b1a065c01280130ef6217c42c837106e6088c43d886f1113096c17683ce90df0dcc21085890026009c1f7801b0852160c203858d0862008c1e782ef0746144c4378783091e044a43dcfc9111121be25784cd098a053424b485f804e10cc01281c70b12160c297875d90be1a2c368875d119d217e3458fca8ef7009c2198025038e16242c1852f0b1a065c154836d10b21a2c3198fcb0ebb1a2c21884291fb627d43684197838e1d742c681970cae3e5442f475d838e065c15483130cae0b34109820f086610842eb86b4832f071c2148421032e163423546fb875e17fa0cbc1c7032e1bec18c89e10ef61d7237dc9bb13c21bac4b24197838e1bec42f886f032e0094009887b05da224416f825b0b12088a0cbc19710e5224604f8fb890e7008c009811310e521ee7dd885e90e71e0c43d886b0dd622220cbc0a3013e008c0098197029a0442437c3190ef5217e1e6885990de27c237dc0a3013e067437d475d93761b7c4f446fb8caa028c7d186fb1f2a1d723bdc3a507911d760e384310852008c00983cd13e21304259810b0a1a16342c2877b0eba26ea3bdc4290036009c2028949125e22444d9898910b227741a280ed07ee39ba3aec84f13522494442893f01da13a41a28e728e0315341f746fb8caa0f347ca886e838f028c3ae870110be21cc37588c110de1a2c37d8fa312663e9c7e3877b0caa071a3bdc9511232008c009886b02260d140798e708df7217c3ae8701118221cc37588b712ca) (ReplayFast.packedGroup 6 0x3f42874c281017d439e13d90e58b46098284cc171213205b23f4c0750fd1438e03a882a9efb11347be50e1860619d286fc2f3051543760f5800ea1b701ec3f4c3db0fd1436606d90b487571a5c1d586d08fc31f843c550d7875205c22a2c4e309c215142ab8632a1ab178c402872291e7017c4795095806a017c84a87050e061cec38d88f2a1a7068c7da50d181160ac4121821aa19f08e429681f2a19b14dc12cc59d0b7105461288258829305440a482f8a1970c5416750c9874e0cd2863c3e312bd4316142828705f1430e0de81bf05f143061498b34a17f03840b850558342032a2a0c3ed07de150482a50bd85f219fc2cc50bb841a00ba85cc779056d1e6649787990c2d42de16f81c4a16b069426b815ea0df060c83790949f57053c7d550b38b4e0982858c07700f20be280dc1b720351f263e4878a8f9b11b424f84870f8e1f32857c6510cfe232a856c01f044142ae0a7814705f142a67ae80bea14f42840f0c1e1214b1d3439048538092214a851c07f05f1428622590a091e7068c47980baa14306ac05d509f894a11f284ec06b088e068c0bc80bb1ec6029a84dc5a91ef3028c7bc509987521e7a84bc03f0151425609c808c90571164415509384f607ac20946f58dee1bd2848c56f0b25423e220826900a202d2846c5970b8e1652845c03f1045419e21e9066a11341dc7b35087889606b405f508582161974086508387420f223c8c79107cd42062d6907f8b5618ca83ec10b021a197446542d38cb60b4a83dc3fd04ea15842ff4823904602a281cc5a703d640e2838c44920e239ba4f4c05713d141ae225906aa0f3038c23e502b8052087a08ad02b059d043e08a8015021d37761238e6f201a377283bc71d0e2202a283ac4e10c6541c6838870ea0e70e9c3cf50718b4e1e22837d00d014d41b67ba900d1cdd41ae0d680baa0d31c3c38d8f569047208c38748258e2e1c3c37b871b1049419e2a68f9aa0cb206c831c71d0e2202aa830c54d1005417e38780ac919f152c467505d875e1b4282dc41920b3109c2eb47878fe21e1a7abc44d1ead415e2d685ab20ab12342488632a0a71ec438c80a6a0a3195435940b9801202e2827c71b0175413632c8496a09707ac13050498ade100a7bcc45d1ef1411e03a802ea08b12a4201504384f6003438e80bc801b1d9c2d1827b082e003413046f98df21f0a819c5a3082d3dee81983e69e8709ec7bd8f42a08310341f2503f8e6e05122a1c54304c140f6268816e8a871db43e141ef83de150a81dc7db0fd940e61418260a06f1264200455d88b601ec13a80ca8a9315242ae8632a06b03840b64fb78066029a407c4d7101d3ed602f80ba9f33116420245438a8615ac2974f5780be3df27a2c45b00f6032a7a1c5a304f6098a4e1c257013926a628988d98d2e0eac19a488185023d9a41cc1ad1232001c05d48358b3a0a042f2482b8ade101a060c009018120a602f870f0e3602f2412c0bd00120982411c71b103709ec7b3481384f602f2379c03f0de520463378f44901f00ec440480d8092270a404c45d1f6d1ffe33289a882fb05f446c47e988ae3e623f1c6651e85159e33285668ad319942b445658cca15921f2c3d507c90fa61ea83e887cf0f541f3449d8cce127224fc667093d1e9e3338f568ceb198433a46778cc219da250c66709411b1633186c48d8f198c36346c38cc61b0a200c3d708010ffe1eb83fe87fb0f5c1fe42b585420ad215bc2a1056d0aee15082ba87f70f5c1fd479f85563ed23ccc7a70f311d8e3d387628e5f206c39746f98f3e1be23b6c79f0ed91d663cf87588e4b1e7c3924417904a105a007c825001d1d46412875089b31f8c26c47d18fc61f423e4c7e30f911ef63f187bc8e831f8c3a047e790121fa23edc82b10191f5e41588288fab20ac3f3479390561e4a3a1c8350e851f063ed88388f3b1f6c3ce411f9026047a3dbc8130f6d1e2641187888f7f208c3ff478d90461f5a30bc8110c2d1e2e407861689b31f5426c44178f82105a3c4c7bf082d0b6e3c682da8f0f1e2c16d472f8f120b6a378c78705b5047e397811e801f1bc400746f98df2003a37ac6f5001d3d9e2238f669f3701341f7497387b225ca28ac09f0a290a3e335828e9e9b19ac7cd416f814605ba0b5c0a302d505c6051817082e7028c0b9440b87b6102a201c3db08053d2e0508f4c8197028406546cf8cd61b3a19dc2ab06750ce615583388daf19ac36b46d18cd61b420b6c0a302d911f61ee847c816b027c05a43ed87b20fb236ac66b0da9039e15780e6859f0aa41674f478cda3d1a2bcc66d0af110261ed8408880b0f6c202452f87be14ba1f5c3d907d50fc61ec83f087df0f641f741f3855a07ca257c66f095d332e3308cca90070f647a547d990061f62440c17d01b6220405650338f561c12818c4590869216622b8858900b1f6c40245518a821544319502f8b46266a816c6bd0bc940ae02a821ea04b01c481250298486409e2b08592a04b01cc17c50238b3a17923fcc7f90b711c363cf870ca04301946ee4f6f85b6185c7b78786844b095417c421d844a005c10e501f86220c6c085501d88e6139280dc1b305f1058e0058162a0331d240f1425984b20be23c7c2db0f4e1e3a39dc8250e75405e0148110906f20dc40c8672a02b16642cb85270af1404e0258257044940461ec843707d9))) (q (q (ReplayFast.packedGroup 6 0x53c15f46fb8df617ea911c6b90e2a26ea8d0c055234114560298514a44304e407a521f8ac240dc287521d8c3a19342bc8592a437052404e4405889e1012884c8190f291da6884881285af0b5c3b45219a01a024290bc0fd005d48562548ab8a427017c85052119016209c3534fb387ba3eca86cc17721b1483e83d87028403022c0048200a41b0b5c3b9520b8aaa4022904c4b10809481e2588402a40b17fc2fe83b10b623d52901c43d0a9a0fba900c43d0a9a0faa7c1cf8307cd454e2069152a1c3112c05d50a7809e02d2849c7030e361c143b39092882709ec20950738356429a3e5c36520e5180e08d90e10f96128a2fec603084e17f28f0d1e11f6245a28ffc441016947f6070816aa3f712ac28745f98daa0ccc1d283828beb17d42fc8434a3f31a1435351f78c8e0ae28fac0a3013e403e0c0900ea3e713ac3d351f1861a19d28f7c30d004d47b61848026a3d70c646ce51e98982042a8f3c1970ef147961d38288a3c7190c15c51e18c7a0ada8efc65711953fbe05180a11fdd47763759168925f1a1449751db875e1b528ecc6830d89475e1d3833aa3ab0e9c30047018e023eda0b1cf8b1ec2098c12f841502c5474e33a86a70fae205a854c44d215240e205ec44d01791e8e31b87a2a3a30ebc89551cf8d121b128e6c3130cb6084c16844118822057a8e5c317059d41ee223907a8f371e6c38a41fd83d607f2208c41101754726383808a913b13a4276889ca38f0a7c7c680aaa38b0dbc1e651c3817e4706887829aa37f0a64182829aa37b02240ef4063865a0a2a030c06100c546ee15e8255043546de7ab8281236d45d62259174a373204c8dbd10f053146ce02891b2a36b10b43024f2387863c8a8d9c2650169450e2d39142a3630c7c12d51a985e6096a822c5a703d6178c3b6826088af115c82240bda35202f28d7c175015546b6216802ea09f413c04651ab8dc631ba7f6c0111fd946a639188050bc9201e22283fc8edb1db440351a7889e469603a8406a3473e3c05551a18586086a8cfc07b1055151e2ac85470c65447620e911ca33b0c0c15d519b85460e543c751998456465e2928566a32b0dc435a5193835645aa7dcc0a309c60cbc7dc5009886e40228c8c54f088209a47bf507b80d61c6c3d9907b0179428e0c380ac90e700fc1f243fd80ca0ff2307c6932265122e2a785d481cb039423e40a790e6029a242c48b0c1e12123d3c11d0f4d01f603e90a2887f10fc1f6518f81360c7c0a9518d889e1144257518b837205ca8c4c8210ced22162298884a30f2044262518580ca1034046406380c61e1280bc055202e088a8bbc4a9098940c615d89bf20612ace1e68ab2890f11b42435031902e450260fc77f057528c68bb8a3101de03b460f4a319462280251ec3db206127f609c82b313f928c651880f314793dbe2928f6ea30705e4479504980f6116c2024ab988b2412255acab3156a0f8c55c4b578eea2d5a8c0c6770faa205a7dccfb902e145fe00890aca2fb0154088917b805208828bcc13903bd45de5008a9f01e22ad28bac1ad1f6945ce32a86aea2e3140c1d886d4972f2e5c8b88a7d067e2a028b8cb9706820d145c5516b80be413c0474b9794fe2e241a58b96972745ac5d48b93067e2e7a8b5d16b172e0d1c5c5516b86860d345c44125820e45aa090c125024200ba87ad0f50ce920e67b0871b089620e28b7c129005d45b621784250cda19ac302516b8cba0b423eec8330fb945a631e90e090631bfc4185167832e209a8b2c03f11b60f928b1c42f084a4586336866b0bf5457e02f808ea2bb015408546f387aa1bca8adc29b221e3d9a7afd08712333d7c48c5159a04a0272380c05f0e01455e2598404a2ab01ac1fe40b984f60a6c3b8876f0ece1c6c05c90e4a12b05dc84a49d793ae02b28a9c06b07f545460a582bf857e042a8a7c06507f523ce01f80a68e4f04e40bb80db01ee1c9c38d8f6111e5453604e84bb0809452e115824a8bbb161c10f45d58baa107c2ee473382360c040a087310e663e944df849f0c1e0ae28a4c4df02dd08de01789dd046e0be28a3c68d0d1e10d2361c0c703910e6e1cd86c2a28b004400f8222a28709f413151418c7a19da89fc689125d44f61b583caa2771a0c3615139875e17c414751378bd61b5289ac38f078944ce36986d09f3710dc7cd513186f225ba897c11901e205023d1c6e7061219d43d183c4a25b16a42ec512b8d160b32894c60d224f10e423550fd835a135c87e80baa24b00f4054512388fa41fa890c47d2101265e21389970a1a0ec4368511f826e1f32007c2a5001d40ee2d485d28fff40ec3ff477f8ebe1dfa86bd0d72069447621785d6a237137c0c79034a09f413c381507f8bba175c346907ea23315347bf4759a22e1d643fe506f80ca00cc837511783d6080288ac45f0a1d444e7ad80a8a22300ec054510f8e361dba886c44b035602fa885c27b0e363e2c7be9109801243927e8c3db1fa1441e00e809ca20b137c0e45103891e18ca880c4471e8543fe2d48600a1fb1c943e148a38072111c2068fb511460f9a7b5c1b91ed543ae32d90eaa1f700240474f7b881a00e47bd505584ea41527c1cf8304013dee7ba85371ef543e6003808aa1ef149c31950f58f1e2082879c4dd086943c6022853707d143be0358447017543b62568404a1d708544654fd188b2) (ReplayFast.packedGroup 6 0x9ec7d1530587863c2a981c3bb11b94c060c9879aa0973d748254a019402074c0e58ab6940328fc0e78a00a5ff02c454a51058d6e2e4a823d10f1fed011e04f8047208d1e6e17382eb05560abc0b591050f3542d62be84ca9feb0ab41548ff4a08f0ab415783db208d2a8e55f834715453156024814d2169310e13591fe98430aac1548c211886315419f8c3298870aac1548343069a3062610c2ab05523084621834719114bf60bc8e94a5f73d6c12c52f982f23a3297bc03f1b8549d6070832f24e94bd60bc8e9089df1c3c2778788a5e711fc21f52f18372032a88ac4df03724452407c1a5101d41be206906ea5df137c0dc816ca5db06e491c52eb81c249d21dfc6a5077d48de1ec804d13b942ce3fa85b881eb01040c282b301e9105620a84f8a0fb048c83e4d8b9b12362c17c4f698cde13225cbd23723be1752540cf69216529f60fc877a8f3f1e7c7d08b968b6718742d9479f94fa05c4540879f069a2a3a974ce2b030e38d2973cdb302f236aa1dfc3bf06a94b968828170a5c70dd408852b3843a40ac95952e19e0e061c767440580ea10125c6cb2f03f22e3296fc23704760be296ec7ab01de0f9296dc44f08d54b6622885212251409e2989026a55f169c95752d78896413a96ac1791d39164611e8590a247447489152d3829a496a968c3a50c014b3e03a8852a16b0abc85a52cd832240d2965c66d0cd2165a957c03f255d4b2615482ad04354b1e0c18da8a58b061c6df452b87be14ac21a52c382361f32960c1831cc94a5615492948e5b01e439652bf8db2478295ec6a52505444e88985bea577444c2dc50918ade20ac22c8ab92122165c25385530cfe3f2c37d807ca57318a435752b78ca61aba827c05f209d4ad633585fca5670d840b852b18052005c0895113807e444a957c44d255b0a0c412c82501514aae91f81728ed302a438b870f0dee1c6c3b452a9a54e194c2cc52a78b32165c293855ea54b053c24a84cea54705e40d29256a54329242348a46a4b70b0c92d42c98cf60b2424a865ea2fb14c48be5219848e486489252618892498294fc47d1f95493626f924ca53b05344e1529b899e123c25743258cfe0c9294cc40d20413eae02a8faaa48f110c92346c5a0363d12053c179014e1b1294bc51b0786079285ac2a902211f7693287168b4b169426a87888d8b05e485a44d98d8a1f7428f40dd81ba036c26c5245899e49142cc529586220be2949c3270d3e0e02948c49505920442947c59d0bc540ce1ea9032a1f709bc1c350b98cd213327eacf730eca49ea7c4c06121713e0e0d28fd521b11ec62ce8445082d1c3601c8f890a6e091c3d88f830e1a43ea946c3a50da9427e247909ea5171a942df528984ea439226cc4d90f154a1e252863286731a6419c416182f60ca40b0509f81c6427a3e9d19b0fa51fe629887f882c709f40b15285848608828bec47f22f91bb61e186bd0dd91f2623687c9090d4a0e2ce85baa5031b2434e527f844200a4089527d877649ee13e829aa17f063c85f47f18fe22072937c6450a7714ec3f187eb0fc91ebe93287ae8297052c93752799f12499c3d7527786ea08824e1c04b1385437e17790de89373e2c87242cb869a4782129c1e921c9093615482ad044104d6107831306ea0b2a08fc1eb1ee50366129824d05f101b606c806d026a126c08f5275832205c2939c5311ed949c63c2875b049549be160915ca4db06147e4504b8b46412a935c3a70515498e025825324c5157614d81a10ab949a61438f448817116c20547598eb23db2933c53724cb1fec7b6473f8272436439f873d0eae08063838200a4bf497c2df4fa38b463e8a92bc3c30a36078a128c2510ae2165a112c24f04493e8e7d192568e5b15c439652638582086a92cc27d24b13e8e7d1904a8e7304e486c817701b61ce2930c1a509ae13da92fc29f129a1dc20b1c3bb02f60ca414d81630edd1bc63c986f0a4bb1af464d525b81c206448ae5259a1663e8c866523989be48e292bc5370b7149560c791fca4a70f0c14f5251877e078a0bec17d24a2060c743525182fa394285dc219217540ae00a902a9d1f0aa41568222830302940c08e8ea49f067c91c819ca49b06e47a5924b803a05ca7b5c41d085e1762205c66d0cde01ec205418982ea061c0c18e8f1e0a3dac73841479d6a062472d41318a06142c26440df80ee06f425580df028e04c2924c66d081542ce0f590b2a29f11148a7524789ae1e22922c133048602420b0c4d7034a05823cdc2af055605c21a9c0ad0f360d4a37ac6f504bd490e2908512a48303840c880550586044a91fc4e320e948f62538632a4770064016821a857b0af410e523981c205ca91bc65b119548d6337812d05f148ce1bf8167070d40b6224902c9f0701147c150fd889643f2301c63d0c0517e67ed85f8a1530a0c85451938896464a8a6c075229944be180912ea20301ac8805153888e454a8f0c30323c148c631c8676a2ef14848bb50a38066428a393c0350e4d45460249150a27b0c4489e46c3875a1b0a8aac44722a9473e1cb91cea33b18f48ce51418606450289fc397227d427e26d909e8ff31fe41f3522f88be06fc1d780ca887f014c21f4125862a0492898c657226107be2d781ee822b045410e522d8b2616648a68578a457048c0e4522987860a6a913c3a10521489618883ce857f)) (q (ReplayFast.packedGroup 6 0x12149b28b9b1c262a1405a841d06ae39fc76781771d3a1d740b74a8595062a2454283e31e2d2e6e18a918f079a0da41b5835706da2e6c32884c309760b441e7902b07460e940b5851115f24e4c74d8ecd02ee39f25cdc31502a602649b2918f090a0f342cc846906d20dac1ab836d067a36742ca9367079e0e8c5e98df11bc24e0c0bb8b9b2292379a5e9c3cf074636742ca9367016a4dcc9c18b9b97362f4c5da8bbf179e4dfc1f18f1497a718e45e986730cee0c3480186d916812f4e40b87d70c722f4c5e08b9917861b643ef4bd3902a065c31c8bd3176e2e7c5f283e3227e39d40bb8eb897a7205c3eb8815032e2f4c36c86a1079e2e841d1832b271d2f4e3ef8f590d062e825cdcbd5177a2e6c5e98b3717ae2f2e3208685061a1b648e94485879a0da41b5835706da0c549c38485231e054c9b28bcaa5ab39d40c18eb897970ecc2ca859926ce36749c18bcb1cb6444430580d10e2e3b447158775264d2f2e0c18e75007e02a430580d10e2e3a047418e1d0eea4ce2242d387271a0f341b4836b06ae0db418a82c30f8e12145e54cdfa5aa3b3a5e5c59526ce36741e78ecf07464e0c0bc91fd1d391f1e04d8888890b04141f883cd058603a49c3836906d60d5c1b68315090a16646ce8469079e0e8c8fe92f50f8e14dc97c8eaa8f8f2e6c5e98bcb19be2bec0ab8ea0890b2a345418a89150a29c431c83e3061a19dc40b87c70909459e342832b22ce1f7a9cac1571d214e1e1e69395062a054c25d84c3014a0da41b5835706da4e1c1d183a523fa144457c938b27254e563288669079a0da41b5835706da0c5426184bb029a0b44025809b205607b49b49295074605ac288817d14d24e4e5438a8f15221b6c79d5391887602d28d6c6e50db62f8a26cc6d909b141d6975927520e910ce21991ac886310c4215802e9ea33d442cc538f96021b6457f4f519ea2163a9c6c3cd06da0da430685d4a5eb4bd475c538b9d9a38440bc8e9aa713106c21685daa70f0c541e744d98d0613b41ce84d886570e5419547df869247e228fc7df0a3d46d621191b4a70b20648f75291a6e64a4241bc4ed106d4e0e5478a85152229fc53d8a8d14e2190436c839b102a47c241bca8f15222a3441b91d8a7030c34114824aa6ff2bf42768be295c71b9436d8ae2a6fb4d442cc537b8882174a9bcceff1d7205ec74853778012150a9bacecd030a39f29b9c419083a144a9b8c3a3038908ee1d0823b25292b9636f8ae495af2b4c56a86d915ad4dbe56e86d915bd07b60f6821ea55b11342ce92ac8f4f13d43d3536d8a9e1662890ceff0d4a3c5a7b5c5d91ed644829b5c3a315914da633583a52529337e36f86e519bd4d9e1d0866d047a4a52564cac903814d964b98152a5cb04040cf4acf8db22dba564d2e502d529a65348a6f159213d456b4a6f89da13ac5674a6994d629a42748a6ea42f101c25751f7820a485a119c23323ed46a618f918f013646a21cdc689106609f41cd52d783564b5a9b1cf632141300e01f907721411bee37d912a8f2300e43c88e6e97ef2fdc60186e3180d4d860d590e8938f083c4e351f7845e00ba1a2c34501da47da9afc6930d9d4d7629b9052a6b718248934f85814211847c2535986e61ad2102c037011507fe102800503fd4d5e30d86270abd4d5609193538a060712744c1951d114d4617682df04b54d3e26f9239259a26a2995c17910721c3c8c1485989be2162948c45108d543ce25784cc8a830f648798540a14f0a1c7a5455189c613842a84e89888209ac8534bc98a1e144426e905c978b07e416549c78626477a4d9c3291d11268e10790ae91571154235489f8c7a23048b4489d913a271c4d184f5113d227644e89b309d622aa57ccaf7178a2be427a8bd095ef2f2457b84e916012f2627584ed17913e769488f9d2656326a9a6c2e105e6015c0a9534b809a4cb603a809ca54b060c73852918d764cb2644c6e119111cb6127872c8cfb19f495242c98aa60b22923c3d7248d069e02a929080db069c0364739806a1ce241ac44d1069435e07090d69feb01647fa531d8c924c72361c1230d854d263498434a68f302c8ed8cd4a393091c01991250ea61c4c00491c8a383470444053458e9623ca209c001000a104a9a1c037048e023a9a0c2690bad4cfe37d8288a67b17ec37d9004a6773dd4206920ea6730a04914533789624122994c40d20f5015e02b9328a1d311348744ffb9ff61c8299ac3c315694cce3578380a4ef49dc10f505d8be24172998c6531f5e157a997c1f91def1b6c77b532d9f3a4cb4995c6e126554cb636c8c98a6571b9c6724c898db21b7c6445053807e414c1f4530984f64c2440953298926404293ac4e324e94c9e140829a8ed309ec3b4532588ba17fa991c1b90a254c861e180b88327064c8d9531f834643ba8c4c11923364622165c6e705951dfe15b877f04954c7618080f105751ffe33285250ffd4c6e02a82c3044514be2d5852ea15b012c856809c8a03140427d8434825311e409480e6a1c3017c8705319874a0e7c34e531780f6116c203415f8e76057a057c54f015d1ca605084610e523d2a98ac0051ee502be15682a904d2423c0578222a62715bc2cb5119887a4462988c76505314c1e13e9306a61f099c1bf530d84fa35fa985c43d0a9a174a984d10f05294c1e13d8d2aa027099c2a790129f47) (ReplayFast.packedGroup 6 0xef414d44338a620832218c765052d104e0358447050246e21f6c2ab05522d4c15582a906860d345a743e99eda25444094395a21e48a211bc0a9224a00fc6a942199eda1fd43fe871b1f161c6420980a8841b01441264105848e1d6207ecd1f1fea346a07cc27b2096206a073c50b076204b41668629095d02661cc81190f09025618a83cd06da0d5c1b583690132196c07c8237012a054c08281070586121c1e7842907460e947a280e7016a03f49b9862d095e1312073d1fd00ae08340738a87235a2a3a106c3ed07e208ec2068baf15e62ee45da8bb7039e1362094d1090ced039e5438a8d151e29fc5308a910c6e0e5441b4095846e03e404c865b079a0da41b58357062a0aa428b82c304320254106809f016a106c20e83cf21760e8c073816f025213121cdc03f11b60fa2106c095062a08341e68517058608dc07c80990cb60dac1ab82a9079e0bc41d183a50736039c21984c502fa11e40b7914908c6138c21840e788ea1554073420d862a0f3428b82c3041a026432d836906d602542fc861310c242ea309c3dd07b2125a2fcc3570586196c1b582a908ea039c1e7855585e20e8c0b7849709c61522106c315079a145c161823701f2026432d836906d60d5c1b682a9012a131433783cf07460e94430820d025211e48a4816f09c64634218d0f7242d083610c820d0cb60aa42184433846e03e41e682c3098a19bc04a80990432083432d836b06ae0db4154885f25221554218d0bb086610c428a4555898a04a423c816f1022107496d451781320c540a6890e8a2b1a747d94237862a026411b82130f8d127626f92ea88330f6420d85d90abd0e6e0b5817c846f03e41e6836906d60d5c1b68315046e10a453d8a7114fe2a3c54683cf074a2a4436c839b083110a61d083ce846f12fc07c83cd06d20d5c1b6833d062a08dc59f8be117822e7c31d83cf1b3a0e8c5f28aff0d12155211bc0f9079a0da428b8237085212e45e3442981f20f341b4831506ae2e743428d9d067a1d745f18afd06561e543e787a6846f145c1e6836906ae0c5411b8b2d085236745d04429879a0cf436c86830a2908de28b8641079a0da41ab833d062a1a142148d9d16821b6424e8f59104e065c419823688531a1432083cd067a10a42aac32b0f2a2064294c30d0ced10a61e68369067a0c542148bcb0eba2c0228ac5151eb1145e25f80f9079a0da41ab8b31177e2e6418686850a522f0c36c85168a5312fc1e6835706d22e6415180f9177e198419e831526d212e43ae822717762bd41ca832b023a1bc228bc4bf079a0d5c1b48b9901f22efc31b87df0a2b4e14416449d965a459c5734429862a367220cc81523dd08de89f91cf02aa139c9b841f18c7619ca07cc4c301f103f674485150abd03e615483cd06da0da404c865b0cd2161c07c810701fa0b0c25d849d06d60d5c18a823707464dac94a80a100f203248fb81f120ea4dc484f863309ba367428643f19d864bf470543eda5ce364211dd2f51c0508de1e6836b06d2026407c81050586041c25d823b06ae47f407e823707da106420e850f083e0fc42c3857d0bfe17e457c43f188764e2a1f6c36b06da196c2c3866906d20aa405a8f6b07da15f42af93570a520fc49c58511074a4c9436843f189ce3d3457c423784760aa41e6836d06d2026432d86690b0e03e408380fd058612ec24e8105062a0e8411b809f014610842148fef27163dac1f6889d26ae0b3211dc2a9079a0db404c865b01f2041c1b5835707e108de1d0823b046d12761ec83df08363dac2af4487a72203521f8c4bb01d2161c3348ac3158e2b4456e8aad159a190415186850cce11b424387c51f4a202c8f9852314da41d49b8857d09ce2b641fb849c81f302642c383cd06d20dac1ab833d062a243c10c84c3097636741f880b50832107420f850d079e15f41c483a3074217ec07c8ad914d22a6c28b8ade81f303e45ec8bcd15ee2f7c28bc5e11e7103e65f88c0b160630240ab81cf01f10fc618a83cd0132130c25d8d9d06d60fc46ce890f079e0e8c2aa8511035e29a478a43f18132473418a890f0432054c28b83cd098612ec068858706d60d5c09982b107e2114c235841f0c024d9c2fd4517889e45321f8c3b307e21d146f080430c261c7428b80931f76379a3a2c17d0a2e184e7058dd71102385228bc3d50e3a382c70a854f1c260f3c3d883a320790fc601f83f10c26060c83b85168c2700fc7408e1d1cee41dc44043f191e61c3c38a871b0e9a0fc428bce2b1da2220476143f183ce077c0d08a6f0a22390479c88811e4906be96a8e0282fb05f46f38de102ee37c2092c6951f0103e608e84eb035e1d1c3a287cf0f26127c309832a81330fc4083812508fe0f341b483150266463c25a8153097e02640f693690a2e2a1407c8d3d252a0e8c2888af91cf92a169b48d11252a0e8c2888af91c2103e69b482b101f2353c94a83a30a222be476640f98076060c91180f88a2f0fc4083831501a6054a242c41d08320e8c1d2851687e32a140a683f1079a2a14161848506d20c5457d80cf0f8e37ec6c88247166d2bee1f883cd150a03f4242836906d60d5c9b591fd17a637c46eb8de703462bea5e9c3cd150a04141b4836b27210fc6542810507e20f341618485271a0da41b593911737384c70185371bf52a1618a83cd02a602641b58369271a)))) (q (q (ReplayFast.packedGroup 6 0x29fc53d4b45895e46342894b438cde42e257fc1e925092bf66688cd30dce32122bac57523492bee303912c95f309ec7c94af78cde19b42014af38c1a113c89348198ac2206256cc1831c652b3666c8cdb0dce322a563c4391eed2ab617182df03912a1607982b894ff29fc5d486d9174d29fe37086dd17c129ee5f28bab0dce2f8a537d2e3021929b60ca91b294d30c4418c822082b305643c44a61945209ac9c44a2d8aa63eca515ca2904ce4e2244fc303113d28a635586ad1f6527b611685e10fc525463c788212281244e1d181c8804f19841228785102a009a3d1c38d0f45243e21b83ea8e3309643fa87fd0e361c647be8001015123de12391b691b71a14195489d8462096a430c45108ce10d241bc91922e9057e8ba81ad09ae036c0af871c905b114426d84348fdb10e4306854b0fda1762414c4391efd15de03f8577080d209e3048600903309f48224811a622047a405c065241e023a400c2c320251fde98a80a88fdb1aac31947df861e18dc8e947d5839a44d23e7c3a520091f1e161805524fd1f0e321834d056d045618b8651022a42ba3d8c3791f4d1e9e08d81448f2746a40fa91e08ecb02c40cf413f811204fa3b1c6512395059e0b38958842346a48c78207042204823acc651062e0b42097c12f22dd1d1e080836b0ca2432a3a2c11b08da03c425089ed02851bc632381f9183e092a2fcc10d02220b0c0ce4517881a0ff223cc59d089a1f0a219c4512015104e15582af09be462a148d2f30e4d08de01989f0843320a473740318c1a00c207ec3c31f3d00c66be80fd0c1618ac17482e705ba0a2c2d184690062345c682827d0da20f3c68c83c3245230045fc87710db61fda106c27d053100c6018860b01a233dc9868d4b1cde1c5c3ba92291b0503f6067803080a300cc28b80a8806300c407e4047a5f639ba018cd230c160ba431785790c1a15ec2b0803100a2011c23c8f9b041a362413d8d59089a4112106c60b041a345c6ad8d6d0a6e0862106c281089a16742f188010e22253411b8d07219a342a028c60b0c1a15ec2b0803100a233fc6808cfd050211342ce85e30de22004674894d041a200c67690cd19e10146305860d006235fc02f82810aaa17e414d824700a103f6691860b260e104c07e82e905ce182c148874519fe34043068cfd08661bc4674862b0c420b9c16e82eb05560aa41e78153032a4cca378c59d0de2482c9578cf08e8b00c4305860d0bf20a6c14c824700a2363c1e18d5080a33d5c38e87230e2225344028e6f1aae01442ce88350e8a34647f4820c8e8b1b7494140519b1a34541de80511e0e0994964441381fa104c69146f199da00f44f891250e2e1dd4402829b0dba20d2219ccfd1a0218ac31082e705ba33bc1e486b10e89104e173860b00620ba4148930719ee1834173862b0c161b442fc829b05320ecc12387471eae1c74388894d08d2104c6c68d5d04b210cc37847478c16363c9148d508bf31dbc38d8f571afd104e5fb8413011228b451486e31455104e5a68b450dc62d1a07ec0fd0c1a469c30585f91a46182c983860d234e11342098d551ae635dc92c811f2216359c3b387f50ede3e6c400829b0a62408c36e85be8827182c98382e70c561b4430682e905223d9c3918775053611a4069826f170e2dfc3718d8d01f235721f6c11f0dee1c8c44040fd810600c4305804b08f24b242e480fd03ea0ba417382910c56188416e82ab0552161c1e486b107da104c5a28be917de2fec5ff82ff0c861d62209c2ab0552104c182876317da2fd460a8c11067e18f43a34763860a0aac1548763181e2fcc5f5822b0686190c3bf476385560aa437382cb1e160d0c5f3441396862d241658b4a87db104c14983ed1aca0a0468e441385ce18ac36882ab0552104c64f8c271942312464a8b63061a18dc3acc3470e8f08ac3bf441388261d1c6498c9d08d217846448d8e8e8f08a415582a90e8e309462382ff0c860d1c3bf47478c6e4e0436c8763104247c2209c2ab05522d445aa8b5f16c20d1c95f40fd806211e402592c90b9214c40fa82652416182c2098d2b1a5203f468185a72575104e30582191a2e34542d3910b2165086630582191b124abc78b40318c16160c121862b0c420ba417382dd05d616242c6860d0da2104c12b80311b16363c67f874707921ac46b283bd0d4a11a46508c8919391d1e3ac87471a2d1d6602882651d1d1d161de86a517fd00c630585830b1216343068413055200c42278407228a017412b82e70c561b4412182dd0aaa33ac234875907921d123acc2651a061d1e9838f8f1cdd1d166968d290c5618843588d1d077a1a946108ca10dbe32722aac281089a46e2018c2430c1a182c2c185890b1a104c12b855508d2167417482e705220bac040862b0da24c1c0fa824305ce0b7415482990ee21c444a685bb0062027c02889dd079e243447b82cb11f900c601882110de21d14489891513b91d1636c86db18191bc668c8e6f1a0100c615682a904462e145c380310db202a468c441385ce18ac368824305d20a4416e825b1f36469c06983cf04de17e4983855508262df45c28b870dc23572209d307082614dc5c045f985d20b9c16e82eb1b16356c69580f91ae9104e68f84131acd155669484131ae5145e806929889b3172c36c897088f3012c12644758a4a1fb43ea853c88c7) (q (ReplayFast.packedGroup 6 0x31cc65686eb197e18dc785835f23f2313a013cbb9078a0d2c5b38cad18e6292c0ee8cbd016630b4108881f0e6e20743af86eb076a20ec6038cb9004e046458c8085189e0d0c65f85cb07a102163e58167197e0d3c56240278612262c0a28141006a009c04282a505460a9c37a43d1867a0c241da883b180e1f2c62782a306822b14058827303ea0f44013814487a30b6408c824b1632020c06380d4878b32b46398a4b03ba32f40598c2d042220843d286eb06120f141c58c4f17720d7c785434b816630b41a5820f17710d2e0598c2d062632b46398a4b03ba32f410888210f4a207c39b86eb06120d2c19e88cb0cba133a1a5c3c505aa0e340a28c0701062272108cc73195a1bac8f640b3997a32b463986eb22d232f46398cad0696292c108863d0dd60c2440b8821137e1e9415b82b901d20f4456281db0faa0f1458c8389071a301c09181f5056226348c780c70d862d9c0e087df197232bc5dc85c904de0a3405985e91ef10f4665e83090c7a084440b89bf057203a415b81f50696292c15886eb0f262d9c3ef8cb9195e2ee42e480b104dd0d2e108863d0dd60c248b481dd102e20844df87a5057244d41e280ed16320e2c5628c4f02ce2ee2108c6eb131a262419e834b069a0cfc5dc8ac5197e313c3e58691180e45a440b89bf05262d9c65c80b10b9609cc0fa919d01d20844525931d07a2328a41fc377138d059e1b1816690770a4c5dc8c730fe30da41e647df985a32f43ef8cbd14fa30b23efcbc5197e0cfc6278bb90f960a4c6034797827240c23bfc293189e1f2c603418b831624ba3a0c6650cce2b2a39ac66705b61f442514729a69244ca33ac30110f51856303826e8c1f42c406545ef811217322f3c7350281062e3cb87410315147e18091e2831b1e5c3a0818d15b2062a1c9c0f301de20fa1a8c3a5079a0dbc5c0835101660e4a264c157039e3a1a1c9c09f074a0f3c18e82e31ee211a4264860b0da2186c34a8693072513263e78f4d251a18a43498a3d21e50d461d283cf06320d447b8846711f613243e78f4d251a1a4c2f886d30e52008400c88ec89930e945c083cd06de3dc41a883cf06320c7423388fb0992141423484cc89931324216860e8993218401080190726027430d80d520ba1ca4368439388d221840158019099e042c3094351879a0dbc1ac83a5079e0b8c4d684c90bce0d445648913005614244304351899217c42f583a5079e26b418e831905f60b8c1a88f71079a0dbc1ac8b810a3e0b34284850b249a332c2f78467072515964738ad90aca37ba1c9c5f10bd60a8c369802b0032042c301888310f220ec4328a7310ce046c1c989508c07033c0be45ef874a2e041e6836f1ee20f3c17184c90a3e0b3428585030a12139c4d6831d067a119c369892b10aa222c4e089af01da19d22e6c64703f21dfa2b2c1771bc9147e2f785e70d92180c0e244c9874a0f3c18e8f71079a0dbc5c0928d0da245c42b2850b0c3600ac00c84c886a318541a883a5079e26b417d82e31ee20f341b8836f06b20cf45c0851f0d2617340e481c50192180e2338fb88b9b0e941a883cf0c2a0bec7b883cd06de0d6419e8b810d9215944208917170e21a228fc2cd0da21424281850b0a3e28bc42086d301661734471877a8a3f139c3018a9d1832305c0ec811b0a3d180e31e8b850c051cce4df88172281180e2f584e715622aac5548aa70dca180c1fb8aa48c2b0e941a883cf063a3dc41e6836f06b20cf45c08c1b146e2abc0768615059a139c281850b18a6314433ac1d90e6518561e683a506a20f3c18e8359128a26b434a856508ce1b4a2b2c6930d2a0e941e789ad0ce90d461e6837106de0d6419e83a517020d442b2893f183625145848aaf18be250c150830101da478c3bc86150c4e1a5434987df17e6184462b8ba905c236723efc5f10ceb21849464615a0ba1b445f985eb18ae184633286108acb0f341ac83a51ee20d4449f8a368a3f0c3c43d8c1d183218dc372851f0ce90d461d28f7106a21b442f5905d079a0dc41b78359067a2e041e782fb0632159423486610fe22d3c5828a9d183a2f9c60c81190c6e08a41cc87df0dca185487a47f18cc20a845c38ab1155629945548a9314e61b9404c881522d1184611680988acb17ac2ef8a2f13fe28e45138a35141e08a42348a330fbe1b9430891690fe215921a8c3cd06b20e945c0835106060c3c517435188d21a041e6837106de0d6419e83a517020f3c18c8a750fbe27fc53281d306a11f7e3ef8a07039e2e823efc1d90fbd29d61e6835906de2aa45838a3303962e7a3efc7df1616307408c887b8c7a21ea1a8c6810ce20f341b8836f06b20cf41d28b8106a22e7c5d08a9d156227fc53a863d0dca046433a91e1103e091c81f4ba1974228bc51c863d0dca474a5d0c119174230743efc6e50fbd2e7e1e6836f06b20e945c08c19155228cc0768119173d29ce115822d14e51326085861309912ea62f591370af20f6c4304ba181da2e7e8a08fc102810d465828b0914ca281c5858351170d29a67d9855314d12e1e31e8b8581da2306460914097030c441b483c896ab17ec11e860096a716a430385fa898f133c263867b250d2d467ab8281089a43525a6c3bd1fa92d2e1dd8187238d1da613d87691693168c002800104c23d744094b47808a445a53fc30f23110136026901094f7) (ReplayFast.packedGroup 6 0x172c47748ed93d6172c47a48e787620a3a457c159039e0f640108423115e219443380cb1196238c4f786eb0dc227148b889f691c7073c44e86e70dba45c44f948cb839e25c44b686d90dca25d48b8895a90cb10b420d858d0b16174a222c27b1c6d10c60ac81cf0c1a0f644b483c9877a0d2e1e18eb2852f0f7c21183db0af243fc7b2912882b30f341a583c90d520ecc21583d907a600ac1ed826706de0d640b884311dba3a2c3bf88af1dc609f42d38445052e23e443281590edd22d63ae80ca915f10b420d84230c0e17fc2bf85d2886322bc1a583c90d520d641358319076610b4215841b07b20f740108423079e10a417383a507461a7406588cf0ba6181c2188e0715f238ea218c11f04fa10c2457c34b063220be17883ce8d5310b420d85d90b124e221e4c34b06320f241e74611885a106c2c6858b0bad0f2617882e707910d2e1a588c90bb7172c45743c994520f321a5c1cf07be0f6c46888c90c0e0d2c46686d90dca234c46183a50da245c434b8895116a0a8c6ce82e105f60c6c1888579107a22cc4639141102a184414588b08697232446885b5085a106c2c08587063a231c2ed88c50a4a18fc29c87e7105e1aa41a583c88d530cf41ac88b50d0a1aa2452c8c9063225a244ec6e70dd22702444c8550dce2112441c3af1fc10d2e46383d90042108c1d083a5074622c446991b5019617841a5487b91a21b7446948798a420b32439c66b0d163eca3e1c2fd0f851816216842323d60c64214860490d326144c386d91319219e13e834a82cf059c47e484190762342413c82713b520ee45c86e71199209e4ec86e712c51f7e4a789850dce261a3ebc9eb13c61b844b447d5885a10ac18e931907951e964f389e30dce25a23c9c9bd13ce1b944f146fd93d61b844f145e992421b8c49844eb93d61b744f342238112215a0e7c4eb044617a40e7840d1ba518de32e8496839f073c46f422387b63cac11183d90dfa1e4c31b46fd89d61bf4111908b01a2073c20d8d2d1a5e1e943eb46fd84461f5406887d30fae182c37e47d7839e392c146827d11ad1bf620d84330df91f5601f80d1104639223e9c4470ed11e965148afa8f27073c78583cd26051dfe18c8428839f088c2f4877f09d6425c38987ad039e11fc439840d0f25073e0e785e90efe3b4c2758e8320de1e4e0688dd2839f13ac01f90970e261c1c2f480190056073c5378133230a374c00c802b039e0534537477f87b63cac723908b09d50f1621583c48ebf220c1fb88788dfb391c7698f3b0deb01ac60146379d8200fc068875e839f1bd478581cf07b20f3437e8e091bf20eec31b894f081a364c068860b1bb2386c14091c08dfb1bd41ec86fd0c6e3b043bf80d11b6e10344c0477f87b23b0401f875f904638aa37ec1cf0c1a09c237acf0b039e0f64010842307b6383c7658f13030e00fc05687170e2a1dd43a683cd077618dc5a5829b04ea253c3058f35050238fc06880cb1b9606848de435b846a15e2111ce17039f10b420d8019039e1bd41ad83cd04d6310c1b982228deb073c37a826b1e160eec76946f5839e18344754411a6a20a221adc1cf0c1a25a2111c60d0bb1073e37e86f504460d6c06786f504463cfc37e842b00560f6c78588dd0162073c0b89099064e25c47ff91011e55073e35a86f504461bf478588dd016221b42088959113225a47698469039e256a1adc26511b9088e216842b083600b400c83cd236609941b5835b06e648ec1118319079e0bc417383a50d3a28b23a3c31911111bf679f86f501a613ac20d86fd1e16064c53680cf1da6374c1ed8f2b081a3a0c75090951c8d1bf61dd83db1d96034c6db84eb081a10ac01580cf1c56440419389b311be02c40b846f581a613ac1ed86f50dfa1d1c774840d1b791d1e6e98537008a041237ecf33081a375237ac4eb1de249e479f46f1a18e254a361c66d05e20bd433589f48c8f106c00c802b016a221c0e581d7114a25a41ac83d126d518de78583cd077625a22f4c3db1e5515568368ef089d70f6478d441190da24d41a48970828f002c0048f610e36051a1e8c2e312050cfe551833f069a2ac21e2c02b02da0d8c0b943b58b52114c4134147834610420a2c147028a061c0c28de086bf110c1fe434b84f638ea1a0cbdb17be1b7c5e642d9822229bc85742bb8aaa0a040008f90854b4d8c4dd4211839644ba0a3c1471be1059e48886e7121905160a292a51c0105160a38dec827f137c22f9322824f0c0432381f905761bc43c082d90e6e04fa059c63b0ced021618e80850852301a042cbb9010a292c18e814516ce0c2c65c85870b0232bc65983cd079e47141ac836907462b146278c2d16320a8c1a286110ef102162618cad010a30b43a38095158a048c0938b190a22329427581cf1d990216042814516ce0bfc059831d09820f2c25d8ca3067a329432482b90dfa1e02042c14516ce0bfc2618cad07420e8c1cf8c071632313c11484c1097602146518ca523e6199c3e941458b1a32e2059c4c1016504d61b983cc8167328c0798ac5079a0dbc5dc40858232047452584bb1949009e63980b3185a009c5dc8085067a051465f834f06862b14627810112de04d430d8b67052643246034145a26220fc5628b6706821dfa042cbb9016630b465e8c73195a1bac04283771e1502165dc8cbd016630b410888170fae))) (q (q (ReplayFast.packedGroup 6 0x257c0ae88ed117105762c6896882b70f640e78101117e3b7c45891210d3e03341e983db12da1e9436c8f1712ea20ec2c1858912c6253c4af83f707ea0fe42db895711ba039c1ba8363078a226448d89351d2207ec0fb815b02ba1be241dc0cd039e25b4372895b0db225d434f87a5107623b44af894f0af622444b148ed83f223741ba891a9123033408083d907ba0f6c2b083f70b2a255c9ab8890917f073c34f80cd117e235e4b68297852e1e9245fc1cf02020f6445f9121118f00b400c85870b1a49da45fc0cd12d122ce0e783d907863ae2458c3d907b63c32452c3f7096e269a44bc3df07b2225a44ec58713cd225e326855e91270f7c1ec855f0b1648ea3afc0cd0202073c436889711161d7c37486e3111e224c438c64b10851d7e44b888b07b20f6c43e84b710e2221c2c0875f1e19225e066886d039e1bac43e8469110d22564f189eb0db2279a309c64f0c25218e25e810c8c8f0f642b2451387424b42066c513076610ac1ec801900560f3443191c506d20d640b88895079e0c6c44388a50216159413280190056042c1ec8851124e03b47308e57048e191c0668da4912b10b41ec802108460e841d283a30c02032c433890890c723ac289c41b005a00642898863079a225c05a8373112a0b8416f8319237611a408081cf07be0f641ed85d70c1615e444e86d0912b073c6ce8894912f0f342898897039d220e0ab81cb1d0d218e28983d9039e10ac00c802b079a220c214831b0622218c8e2835906e205c40858565111e222c36c83511125218e441842906220c6c18c82230202144c1e681cf07b200b400c91bb11de218c47886d911ea417444ed3570b29218e1ec80190056218a441c1010a260f341ec80190042108c015888301960e8c1e78f710622227447788b111e2218e1b98863021606ba458c1cf0dca11a4472489d85ca00c4216842b005a00641ac837106a21a74534826e9107144c1e681cf1106225e1b88351112b11a42eb488387b2235c30588668a270c74214858108560f641ee802108460f6c1e88d9d079e46d41d180cb08d2219c2898b4511fe225c48a8907120a240427683f71e1d21962818332907b0064015810b097e044a37ec385073e0f3a308c41b07b20f6c2b2860323663b7c71b8f0d01f23c5a080c60d020117b61d08ff90851175e2eb85ed13921b644e245ed8dbe1b944fb45d793de27cc36d89c0820310b420d85d70ba6152c08083dd0bda20f430886fd119d184630883cc907b040417383ce8dfb10b41ec842305e20bd48b08d6f051609f44844611885a106c2ec83590856367434e45ed885a106c2ec810107b20064211802b05ca0b7418d83111f660f341b7826b1f72042c2b288868baf23ac08085c986e20f321a5c655092d0406306810112d10a5e372846912b5088e1ef83db0bda3d1a0acc9810b0e1f7a08ac223130d04060ac83b3022a090c0e783df07b200641ee802105260ef41e18eb3052e0d2c2eb854f0a963a9c46a82471b6204043d289e70dd2027426189bc8203152c2a780190042172404e837f07060c5408082d08baf0f646a2842d0836174c5308a2b0c0e37bc75385d71d7d0d2e1e183d91a8a0ef475984eb0696181c4578ebf0b0e29845158def1d4e175e54091248a7313644fb86e31389136637486dd139110c644e89ef0dd627121a5c6e1086223d20acc1cf07b2056414b8a290786351214bc3c31a8d05660e783d906960ef40e74115839e108c14b84d902b214e408a84bd2251045608a85d7117a16344cc41158cd200b41548a29215e153c30881150b962322308c9a30c21175e33486fd0cfe192c1ec85d70b1a1614308883d10ca3ecc34589eb1302275437183f7137a12dc4d54865877a357a41ec2311452099c173825b01a20a2237ec3d907b6359c51488948baf19a400c802b11661bf446184c3107a044407883bd0bad1bf637188c92272234a2ebc3d91cda34cc514453989b20a5c1ef83db0dfa14e489c8f490b1d14e637e815909b20a5c2da81cf07be0f6c2eb86070b963d1c47783090dc2274c4ef86390a4a460429c45d7885a106c2eb843113c51bf60ac84d9039e171c37e84d9052e1aa61d792d9225505660ac86a911b91f9618792308d53056426c85cb12d1176e1fb895689b30a5c0ac85b5039e176c35488650f4a181c2c485830fbe209c441896d09b2257c4b888cb23b618fc29286e51132139c29c895b0fca13f47d2895707ee04742514883839e176c43286a9110610c4457c9f30dba27ba441c2970bb6073c0ac88650f4a181c441489587b20f6c1de8efc8bb70a5c0ac85b5039e0f7c1ed88b911a2210443d86e91e92232446188c70c0e161c8b891db1176231444a84e709fa18fc29288bf0a720fdc08e87e51f4a128a14bc159039e0f640108423052e22e445885db11a221ec37488c91186181c8b888ae8bb70a5c46482970bb522be065886689b325b44ba84d912d110c637386e113ee172c4f5429782b2073c218829711fa22bc4328166915f073c45789150cd628a40188908915f1b84484858d12190a5e2188159039e10b41ec8423115e0a5c47686690b1a28a4300827d1ad90a5e1ec8021084619ac14b8a29019609ec68f48ed87b223b44b489750062181c2c18a2912c617846b74297885a108c33588e71452181c2ff82e9052d23b647686e113c6) (ReplayFast.packedGroup 6 0x59c413822d0fc505060d881cf0766046408089f70f4a15ec413843113de0c240a0884102b21f7c1d785f120ba1b548b8869709ce13f4454894713620e3c15183f7023a1cd20d8c1cf076604640a088410526059a0acc7a5045608a4413822302cd05060e785890f490466080889d020203340e789d1023205044484119820227440668119138a05064c383e3097a267a08cc10113ee16044ed89d1019a0f7c1ee858d11a2261c1f1899f0982193c42b88d503ba251c115866507160a8c2608857060e022425989b1023625ac3d341098c9e0422080c1cf07be0f6c3748101023206c40a0887d0a7222447a4905d0b0e26e430d8697136e163449d88c306860c14115897b062a130442580890b9a2484084c31702120b3c46382d0828306c408c80cd097a056419b822304fe12dc1d785f120ba45c436a86810d2e139c261858d069e05041c783f9117a2654424898f072624e21fcc3e3118a272c42689a7127a0e4e182822b02360fdc1518734869f22ec4bb897d108e25e449b897f060a08ac320811b0cce11b4151838b1edd0cde0ac80cd05b7056c4c04159839e0ecc1ef83dd0b1619342be84c30b0e13ac4cc88c910a2275425b88d5060a199411589ab128211b408d82a307160b6c3e884a107ee056213fc98d13a60f8c4d041b18232073c37481b1112224142c68293118506c62348119121212f44cc81b1139a162c14988c8836303341f18980831723a41f188e0828322841f1889a8233073c21883b308d21e92080c1cf0dd21b9c1d98019005605d41a7810101d205043d2843107a620ec0c5810b10aa043419b830703ae2514151838b0232229c1d888e30962140c89b85f1135e209c66584d88233046446d85e70f29062e0ba81cf0dd2050421883d310760ecc3d280e9069e1b9c1c988a7039a062c1c78107096a24ac1fc89af05420bf48f189450cce04743bc869706661e143a1905d09ce06c413f816683170734074834f02ea00640158113066e25141c58157031505060a084c109860c544bd414181d205d40e783df00320f740159085021a12f425985391122212c4a489a511aa160418381d71186199c08d893b137208ac0a082a3071625aa26cc167023608b44c143f981d20d3c0ba8019005624ac08582fd23c61de40cb88db114e0e4e1d89354865f0ec47aa4315819a073c44889910b0e05761f189b682b727341f18998820304040e783c31cb504060ba842d0836108c08082a902b619a4328876310ca3ecc7dc817c82b705d40e786e70766033421883d31076056c4ce80ef1112057432d89cf07c61f7a0aec31502ea106c86582d1236605f20adc3d907ba18da080c1cf0dd2056c309810109862484079899082b71b9c1d98431125603b40798889097e2672080c393123e03b442440cd839e0f64066815b02ba0fe419784d9020215942db8e75097a1be22dbc1cf0202176c0ad84d9065e1b7449686110b6e215a308c15d039e0fe408080cd098615922edc15b02ba136419780cd07b2246c73a80ed01e6211426089528acb14e44ba89710db6256a0fdc1fb12d104060ae864b09b2056c0ba8101085a106c21186b50d5e3ee430844d9865e05740ad8175003200ac457432f82ba056c0ba80cd0202073c215841b07b20064015832f0d6205c435a8377016a15943af84d911ba1b8c47244d9803200ac2618862865f0cbc0e783f90bb60574275858d10f616041ec801900420f6c4fb898713b61b8c4e284c3096e027408a8dc113610cbe1ec81cf07f2176c216842b02ba19a415486511f661a740ad834f09b23bfc19786468bb7057433482a90ca23ecc1fc815b02ea033408081cf085a106c1ec842312ea25c436d895b0c8e3c5c7dc86a51dfd0fe60ae815b02ea033421583df07b20f7401583db11660fe432888d502e224d44588e9112d2055c2c08899129e258c07385da87f305740ad8175003200ac1fc88afa3d2044a1fcc0cd115e22cc48d897102ba056c0ba8101039e0f7c1ec83dd22420e0446a864f07f2254a457c15d020221c22dbc0ed0b6d22464f386e9137921963ac91b30ec5191e0ae815b02ea106c00c802b098612f408687590ec646cc32343c5878a401a0aec15b02ea03340e7815d10ca25b44b886d90dca25d44ad883b0ec2056c0ba80cd10ca073c0ae897112da1b944ad86d912ea20ec3d288911132182c4654891926a0f649ca4865839e03340ae87a508d210c219bc3df07ba0cdc16388d4907710ac015817110ca05b21e9c8af0dce1b844fb415d87a6057408080cd039e1ad41bb875f0dc223723afc2a90cae21cc1bb88f482bb1d7c0ad8175003200ac0898655019a04040e786af107a1a2c1e2815d12b51d7e0ad8175020210ac20d83d9003200ac35a81af016a0d940b886108df3268407989308d63195c34883610d610f4e0e7815b019a25b41e9817502020f641ee86b50df2195424b875f10791be608086b502b61be43afc37711dd1be64ce8175003200ac495811301e616de1ec8e7487a705d41ec801900560f144e0866b0d160f4c0188fb30caa195c089899d12560fe60798e7487eb26f41e9c6eb13c50f161e289c90dc227021e2c6eb0dc627ca0fdc9eb0dc626f20fbc9b70dd6273a0aec6df12e9056e3af88b3019a056c4b881010d6a0dec46e415b87b2073c08088bf1dbe4484066815b112e)) (q (ReplayFast.packedGroup 6 0xdc446f457588d226022b4c109130d159616e83ce8a7326744c283e3139d14a61bb8fcc8a3f22dc41e45158552195c31944ff8cd23da21c8c6eb039d0e2e1c8838b129513ae1ef83d90b8e157a1fac3f512d1136630686b48943255c274897487f30064015901e87a7042c24b43cb8c9621ca1c9c65510e50e3e1d1812315910dbe3d983fc86af044c0be4101820204244b84099821202644fb434f885e265a1a3c64d1125051e0bc8146868b00e48c243378c922a12180c3dd1059071e18081c6824b19ac092431786020d12187c4590ae902ce18780b2862b113c20343098c7614a2182c45326b50ae6142872c854f11642bb41098d3e042214bc33d0f3d089e01a873e83f34b2c84840dd854e03720d8d2cb2029063601a922082bb11242d2411982ee3e0a084c109039e04640ae88ef0dca2392084c109039e04640ae85d706a21e4a0b3c17102f90576234815d0232278a0aec469021202644f583a5079a0f3c19e831b06222144493914111d6205c1b789bf110e03b428f41598c36125a0abc11d2336208208cc119097a042404c80cd02ae06c4042827f134224c42c5857d096e130c46989df136a216c17f816682af24fc084411982120c7404c81191b3a27aa093c15d132104660848099023224fc042411982120c7408c8d9d0b0e00c4334810901320334216842b04fe24c4327818d0a290466084831d0b0e026406681190982367413f411982120c7404c81270232367442d41278b0e00c433480cd07be186c327827f098e3d3208cc109063a10a42c380310cd202642c68fb30b021f5419e8127023236744e941279b3a234a08cc30101121734114822b120d042604c8101019a0f7c1ee89750212246c09389690b0e160408c895f12c62114180815707c6254c32788d50b1a24d445c8347045617ba0abc101129d049e0e7810111ad04560d68e8682130404084896d052e073a084c101024e25a40668587021204544af4127820225a44a7810110da033400c80210b0e04642c6895f108a22e404e83e30112254c25e895b03b236ca08cc58712be033426081158232254a078c089024d026608081cf0d7603c42eb8895022a1b644b68159039e1b6404c83cd06b223ba04cc1cf0db224ac341866308560084211802b128a0e5c1e681f906de222c0b88099119a0c642c1860508520f3c4ec890d0746178445380cb02ae09ec713409987a20d1c32182a105fe0ae4486822901320f3c1d188a70656055c3ca8e870cf21cbc0e58a85023a21544ce84b5135d026615082df0636215407691e30ef20264113878485730bfc1a382a10742088c21489d9063608ac42a80ed23c61de40cb87850656089e08d88a7135e13fc0e241f9839e1b64477415981e204040e781150db225b47eb8311031a073c36c8945085600ac4458171079e0f441d18095114e21540e58158831b0c441cf83570795056634183490656055c0c6411583f2267c0808971022a0c440e780f10d76225401880cd10d20f8c4e8865b02b20f3a0fcc6bb039e03c444a8031020225c408a865d244a0566216842b05e20e7c28a411581e227bc0808971039e1aec44a892d0606045418c858313b616244e89231102a1fac4f684291221045646880f1125a04044b8811511a227440fc89ef0c7a0c0c9188817137e089a08ac115133e03c44f7892d0c7a0c0c15081cf0d7622542eb857b13b621a41158663097e12c433b88571362205408d83f70fd61e1435f8568822b24b40ac811511a105660e780f10d762254066858913a20f8c434414185da0b841e7411581e227bc31e8529102e26fc181810112e223c408a815905710456080897101e6471444740f18d76073c0a080f1022a0c140d8c4bd055206c2182c1cf01e2045425e8999019a249c25b84c313562604428815b0602162c2be88c913aa059e04483f70e8904564f386db137903c62c380f113a21aec066842b0032008421183db130e0f8c4cf83090b02163426084b3138a276c468809d022a26c428684e907ee3722078c5870062050435d81cf0db6059c4db84bd0362130c2c3892312fa12f44c98019004200ac1ed884d022203c42c0858d139602744628089114a369a0b3c1cf0db61aec331842b0032008421183db02ce0c141848991098212cc425858d134a14342c088c3013a046c4dc808906160fdc115919919e637243f986c10f1d0c2601881410d7612f40d884c3097a247c18481f906290c2625e84b7131e161c18483158b1a22f2184c849005a006401083db04860224110809d1b720fdc2c08994860b25ec25e897682cf073c36d803102820c7435d80cd08fe0f8c4bd85810b1a25fc45d81b1123a059c25b897882cf07e417f80cd07c618fc341846d02ce1bfc113c159056d06c6334842d0856006401584c30ca23ecc34e839f06ae44f4086876282cf149433187f30c2e27b415082a311fe247449b83572105056619e83cc82831aec08080cd039e159425e896912a6161c4af811987c6253a080c0cd039e0ecc08086bb0dba15941e984eb097a161c4c3899f07c62742080c10113ee073c08c8431076627bc184814113a21f7c4f780cd039e0f8c4cf9231102a20843f58fa502b245c445483ab128e059c25889b082cf198408e919b039e0f7c1ed82270af2209c11683f702ce128c27391da82b31e942ef85f10bd6) (ReplayFast.packedGroup 6 0x17be161901682b318a40ac418b8316174a071c0e301c213922f4c0a301c200ba2ecd33f0bfd124e134849283ef0e5c0fb86b28a8b028c2a2838a8ab70e5c35944938ab620a211dc2671efd084e0ba814d04263bfc0a6925b0475084e24989e90bb225cc10984968bcf03c42bc45db830639fa2ecc493029a043a2ebc01522f515de2bb8e4c8b9b0ec485345c7a43e17fa2dbc0e1022116965ab87228b131b3430045779cd639a41ee8e668aeb1c0c1a245698082437212fc06b04bd1596268838a8a73424c7ba450188ba1402294c45f25e1147e9148e168a2b409490d450189ba16c41c544fd87760462275c3c32421136622e91631c9d128e09c92d6894322041409046892f0054883443587764c12216c45d22c23e041c5442b87862e92211c39709c9106e30080c726e5006600c87288833006443043f980324b7a097c019025d08ce00c82328243006409043f5803247da1efc0191f090f7600c909a87b7006428043d9803217d21e9c01913b90e5e00c9146872700647bc439180321b4a1c5c01908690d1e00c8f52805f006401743298dfa0e1a183c7110ece1fda16dc01f24c5097e48c906a82cb09ec19484d7035a421c38e873b0ece097c0b242d187ca49bc1f3425f8016097a13fc6fb16a508fe33692b482ff05fc0af4239874a44aa111d0c30c1d08263888e6f1be107ee01980391bdd07de30f84e48257133c09584cc839f09f41238810839b197418982d083170ddc8ef417196222bac1498b02828728040ea81d1039a280a095c65908e1048e20291a71f3601342bf84b52695047600c80e1009e42fc0b690d703922ab4091812b210a082408541098b3a2d42080caad20fa0722078c019047208fc01740cd803240149a482cc813b071430740998a121a547f1402d82f2418c98f402b8a12401200cc01901990086353883123c5006600c810100320084016802b0aed00b604c8019005a15d204cc93f004100b6010835102120064478402b8b6e0f32010c099003300b400c80210b0e0e4432583d309b246541b9836d03ee062a010c3d30c9600644218393085600ac35a919526b23f641a3817104fd006632583d310860e4c1e981cf003207ec26184bd096e0e4416d857d0b16225c0fa809d12d2198c1c5894110a226ac4ea88c90546008204ec975129626d442d88d313be0e2c151866700430224183811b045621dc8a54019839e0e4c00c802108d216342c38391023a13042598613013a03a40a189c912ea274c42d88d303ba03c42f4852911e9050e21584230a1a198c1ec893b12b6269442588c305460e5c04483070236050c3988785045208ac482822313710f661ed86e3117221144ab84a1011237242c083f712c5047608e839087a70f4c01684bd08d20b6c2e788ea87a7108c894439385561a441c943c585ba0f1a1c9c6690c963eca181c2e5105d0bfe32586ae824f0dec3b2411d824e0474378427f839e00b413f81fb097a0b6a13fc02d0c960e4420d801900560dc405a81f702260c0a0fbc3d900320f7401584c107a50476371827e805b07dc08e83df07b200640108423039e026432982ff0fae0c44016877f06320f3c1e682f107460dcc1b88a290196121c12b855e805b04740e782ff0fae0c440fb81cf0fae026496583cd0ca60f7c1ec802d00320dc41b68a2912150bfe0fb811d0132194c2e3858909d6073c23483c50d6a46541b6923a83ef047421583d907ba00ac1ed81f705fe03440e780990caa125c0a6839308d20f1426683cd07a20d741b9936b16890e4e20d842307250f2e140803f21110bfe0fb811d0836108c17f839388d60f6400c83dd0056073c04c87d70caa0f3424b84bf06e61e0a17fc46907b200641ee8021084618340e78099078a195426c9195092e0dcc9c883f901aa10a445a425585fe17320fbc39105b6047413f8539039e1b7c2348126823b09540fb811d0202367408083190b31056e0a88598823b09540fb866b085a106c1ec83dd0d160e4c08e815b0caa45cc359851f092d056e12a81f705b5047608e83b303ee0fd40e7411d8cd61a2c1c981f702b60474493439387be0f7428a415b84aa14e44b68393074a159208ec25503ee0e4408e839302b50c0e0be83ca823b0c0c31e862105ce0b740fb8391039e0f3c08e425584aa15a40fb868b05ce106c211887908d50476173868b07b20f741fa82cd1eca13f4273889912ae047433b888d102a207c4a98fa50e6e128c24b84bf081a03a40a1884486230b9c2b2425583ee0c442d282550201026e04d91b084ab04244f783cd02120e94158842d08360cf42db85d904aa3d341978419115109561ec9357247609541e74419860610b41ef84e709fa26c408e877b111a07d44cf8659083116de08483a5238a0d647b883d1111e20ec4a3885711064d4c45445a583ee15d63c981ce862304244968311020107de0fb85a50ae90c461888d9c8b4b00c42b483510aef0424478457583ee04241a888f103ee0d4401883910726062a0fbc46903ed10c60ea9134879721d41f1887e83ef00c40fb8569020107de0fb83910062257c1f183cb12a507de0188391039e10c443983930ca607dc1f189910dd626722b4c65310e50f2e1c981008723260401885690aea15dc1c883cb02010e462ba8569129e25ec1c889848aef253c4bd898d0dc6073a2b4c569079a))))) (q (q (q (ReplayFast.packedGroup 6 0x20a41bd85d28847050c4fc888f14cd0cd6211838a820316a421c80a308a60e2c27183dd0c1203840c78335020102fe22586090e361e3405f84f904ea1aec4364101a4aa0eb40804899906a3baa44bcdd1106a3bba016ce151d3e00b479448958e6a11a455b8a99052629da449ca0308d22812448cc7508d231da447c13303ba1fba435c0a323ea067443546cd8d9a107c20e842108a6106423283ad26e520d602f8834911b112c26b937721f9222e3b88298871f063c070836906b2042c1c79254906b091c84982048fdf283458781d714d51efe3e98f0c8047008c8f281728e5b02c450845bb878619322b3d2af1d711286306825715e61fb4261936c835311a439640698b3a0a0422683bb09423fdc8e187710ede06ac0d4894d0e361efc2dd92bd04b23df494788350a6601a48ec87ef0acd22260d081a3035636ac88d8dcc910f14dc01e48839fee3bfa440d2291de121fe0c386a513ad21f6226828316924ab243dcf1510f306ac8544877949e11a452a487589c2138c2a3911c8a9315248044081814602042f4487389be26a491c41e183c23ed21a4c34922850e7611f839c8837118420d411d831e047205dc44b01751bb628d86ec884b10bc212423b887208ea436c45321fd21a621c8afa90cb114c5a94863887244b2072c4e101c90f7e21c83de87bb10e41ee412b968604aa08ec0a3023914fe29f8ac68a8b10f42a2422388be088a430c3970d5d0206090808080cf35246a680671d9d216e4678ac690af0eec14a4849980a21246364407889e101c9038011202121567ce8b931e1521460d581a31bd1213e42787d514b121264248428909b130c0d8450d8a1e239c286484ba4d605ca424c2e1244d05960b28e8687d309ec1f48f6c908f211c5bf447588ea465a423d0c1174521165d98089143d0b3e13382ce8edb0eec3b6455d8aba077a34dc69b1b6a36b40d18da0908736fc6d9817b1b551fce1e68435148119be2d387f2881319bc2044841822a438241ec08916d120ee30e8fae8fe70a0c816469b822a1fca34cc6990d35155e21e855721021512418c4b920911a6e34d838a905f4bfc5be482d892e042a413ce19023e37f2071c4e501c611cc08648259ffe38d2410d0e31c15019e03380a890270f8c88945e58d7a1792033c71700ce1c3a408c6b524ea1aba3fbc25721591bf616386fc80030a0422685a7060e209438e80008feb01d47cc44098cda1022033c775100a1c6c03347f39b2e06946ca40bb822a02ea3f6c04b04ae4cb23d7c5370f5e43c224dc2eb05d202041e943e987d21fd4004849a800300047be447987aa11e47ab47eb82ee3d7a3f1c3d508f24d823c3c37302d50086321802084c74a4c131471997060a4c5d2435b8b1e0d6c2cc45e3827247221cec5ff075a24a215dc44b0ed1019e2ce8281089a1c6415d8f7d106a220487491bf0bc608ac8cc8067073a1e1a3efc24324ed11e639284788fb709f41838f948faf1134869474ba5461d2c8c147d5a6be1b3c34a838a8f93198c0c393448f4f091c98445e584fa169c2f2811e8edb400484b45e58eda17923d2ccd5163613d466441f783ee0e2a378cbdb0dc22e92360c6c10de21bac3718ce28de31b0464d86df192d01f6378807c8807129c201479780664bda37fcc6d196a1b8465c464795b6191c55d46c5996a32e436c8cb6869b31b41a68c2a8c7b31b43748cb68c0b48fc0b7458988c20a1c2c4434388161b1219cc33906851096212933c8ab310bc302413d8c7a04f2162c55905891b4e33586d28477153c11d44ff8b621bfa0e3c649038d131e27f84c68a7f14fc3f646678cce1f222fcc0550bf104f609e87968c77198453f402585ea1e9200dc2570096006c012863b04411e961788289047d181e2c285d884ff181c2d4827e8e87123c83c46278c3a189c3594027804e1d0c6548c670dc2009a3cfc44126811e561de8c6c8f2719ac34a863308ee11cc265478f995a32ac36c8ca8825f04bc25746d58a261b52162c2c50cbf1ab432f47838f0638e475d81a31d251e0e08a8e29034a388a3b2cb21163e1b6458e473f99a21cfc66942bd86320af23b1d0030db61b945bc475f95a22b6c3758aba8e8b335466986dd190901f603e90ed05f11d0e36f91aa8e7f1b6466a473b95222a3436f8a868e6b2aec53c829315350d0e46c91d51f410cfe19f8a9d15420d0c54f4731a0062b3c5b5472f87620332396cad70e532b8c5728ae08dff137494046fd892a043a37dc1b7214d1be65668c8919ae1b7464346f18cde4922198d2ab06620cd236acb55051218021d6c3b1075a1802369c65512b905b691f816c8d83335466886e119091afe22c85a90c0e15bc99e433591b2475419a46b180fe1762340c68116b51a9e1de85a48d3b013c0c791fe879310d41e48ec08d2f14c44b0468196da1b745b746798dd22d72331c1ab030e18da32ec2430115196690682948ca301242f4464f8162299a01ec03d20a6080c23f8ffc8c9b09ec0d591c28bab09b42ea434d869a32da15ec2670579191e3708ade8c77270c42990ca8c6f146c92846298886145a001c25f1072000c82f46178cf6132a309c3c30231184694b80eb0ad10f1617383c4822b06ac08a4605884a1f3c3004501888e0f0c98444838902120c3ed442d8a0210b22d2c5a5102517be13385ee8beb0f0c14d905503c5) (q (ReplayFast.packedGroup 6 0x3ae2b5923e818303040698db301a6373c16280d300460f546e68dab09ae03aa162c0d31b9e008c05b80d3031e013c243811d09a2008c1ea80eb9b9a2224225800c818336446f88e131c22112c075885107aa03046f340eb9c26384401180eb1c020eec225864c81d703840a6804924b60644086847f0f5e37ea060c4d7001b168c13d800d0a861c740604023858a03ac73a802301d61c92011c0230872182421980eb1b8614041ca80eb05a2438c75b42d180460c1407592d5014a0b42280c39501d64b5483242d181d6008c78a82d11e350e560758395082f034c6e1439580460c140758e051bde06bc70482d18b8e1d2445b40eb80464b64075422b84ce21d2075c0eb0cba147c07580230872114c30485a90456378c72e809f07160b4472981a3072a1afc73c43958072111c20688a322d614c4123879f1ccd0b462d4843908a6027c1c58d3f00be18248b085b50bbe05541ca8577048e1afc74285011cf108ae28f80eb004616a43048453016e1ac420b87b51cee112c01c811522d6210438f87b70e0e1c743d585b50bbe45541158f7505a1105e22580390b52182422991610872028c1c58565082e39646ef8d352326091c1ca8e62882f16a421c84530716134430484168acb017c2068e591bbe39ec8c883c30f4e398a28fc0eb0cba15d407580230a3e3a1c06d85650ad216a421c8453013e1c0a2b4c0db087216a42068ecd02fe20dc75a81752366202a2b2ce871be605f441b451f81d6008c21c84530b5204e42b2851f013e15a435f838a8aeb15d407580230c2216a421c845301461c0e1c586bf1d8518462d4843908a6028c1c5860922c2103483d87031a9637c41ca8f751d5515d601185a90872114c051838b01d604e42b286bf0ad31e64792456588a618242d4857481d703ac162c0230872182421940eb81d615946d482c51cfa396c9958e50858b008c22983050a3215a42d4843901460e2c268860922c234e473e8e5b1d0639dc0d587c9080a0c3c05f8e71096212dc91f870f058a449473245699cfa1bd472d456581d636a40698de081d7008c21c86090866008c0758569060a14642b2861121c63b0a308c0a50046060c4dd870f0b8e438c79245c78e36146421c84530b5206ac88680bf04ea13441da838b01463f3c42e45658086206c003843908a616a46d98dcd137606ac053870f1b5602fc05185648ad3422c075c02301d6147c06985a90872114c04f838b0d7e371a28fc0b710420352075c02301d60c121cac26910e903ae011851900d603ac0699191072a1c6c6e690a11b650e563a483d51b9a36cc6e98dbb214206ac45b86110e3903ae03580eb0e3638448508df081d70f543a48e111be2385c85081ab24da22dc38e92971c0203ac11d85691bf5008e45783950a3e20ac0118035242a02a438785c71e19147e415851f0046380a415c82b115f008c73a482b872a008c392cf151d72097c78d40238e4a008c73f839500461ee679b8ecf04be3cfa3dac40d1ced06d60da91fa8f53060c817402380461c961ca8083016e0ee6254843b01a9008e0118e7d00460ee41ca4417889600e41ea805f081a22bc38187a922be0f9c12185312596164c2cc85610ad619ec1fe87b50f72105c392859b242602ec1c58d31247d0ee602f8d3b1a6e0ee474147958ac2145a32ec0a503f3020c2d2402380460e543058f3b1d9a04e40fc4575a65215d20fcc3c31af200e402f827b1f4648a48ad8eeb0ee63c94383865d03f1008e0118394835b3f2c2a9858e80470f5404185a5004606b43ca8798835b00e420681ad09463a1a3cac43b0c16114c235805f010602dc2b782a715ee2ae422c84030bb212dc0f7859b0b62163c87e85531a8618ca011c43b0072182c011840d1ef6128c75581931da60f343ca8eb48047182c229843b08d6112c02f879910560a9c00e856f0c16114c05b90431e8613441938173004648123cccec304be3caa2d2c0b701a90fa62068e0a8773112c1ea888d1e86410c2d283e909aa134c1de83b90a6a14cc3cc425f827206ac90990a5252d06b620684470072036c8ba81ad04be1c7496e904e8b8f182c2e3481b9b660a946e6451f887612a63058432872b147c2548dc70a3e36cc13d881b072a374a28fc51f1e2e12a428f87bf117122fe1e686b5157d22e60698e02911f0f0c2d2451f8952147c447908b1ced223e28f84a9111e12a428f88b913761c5c3ba88bb1e5522f679288b71e5522ee13d92289173422c28f45c78a42114c219841d083e171a28fc4a901a6147c6f845c780d6111c38d87b321de3d9c0d082750b8d147e28f8e0a8a2b095c02585930b3215c433f85148a3f09ec40d87230eea147a327c64f15e122de0d5925688b30a9c21d809f08b2182c2b78ab9242a221425b931326a20a2406685fc895312a48718dcf242a0aec6e645eb9ec64432254d0e31b22373c21d88b70952148421984570bd614446d98dd303424c8245bcdb31ba637340d59320916b07ac87346d584721b5213fc45304fd22ce91f82ab02d522362d1827b111922c621b8884915f111c1eb87890b3641ea454c61f2571229e9a18eec914b11a45b5440788a610dc305846b0ade101a450c5a313e10b5e0f5911705ae439a405c4531d56182c01b82471015227622986b18ade1ac4415489ba1c60352447d08b1d8521b621c86090b52) (ReplayFast.packedGroup 6 0x7e43c190ef1e19009601180130182009478b8013004603043df8025814a02dc01292e11e0e23cc38787150e9a0354038814d0e36028c229816d1ece02fc13a85af025e08fc0b24071829a038422981ef04ae069c965816502d9009605280b701aa0534038803f01521c543a6870f00e600fc05487150e9a1c3c0518453016e16bc0128081025f16bc0a680490c3e125433d8251099607cc097407380e602fe22991610f661c6c223806b1ece09d42ff85610ad610040b28499092a185a038c0a5016e01c406a408182ca01ce7808f2b1e4a198c761407183de0384229814d04ae4a740d392cb00e601c405f88850102107c1d68330817f07bc12b92cb01c205340d3923f253a01c400f808300aa00fc05487170ff61c3c0518453014a177c23286b502ca0f341c5859b1f9609c424780e5017e087c5d984b7071214c42078597073616f43dd87bd0be620cc40f8a7b227607c45f140c18026008c060821b016e07e40c8879a8183008c00980c104371efc78b40c188a602dc06081f983f23b0c05290970e2a1d34101c3f1117907e603581f91d0e425c387871b20d63b320fcc03f213a1bd474d41958092029416182570fee125c298810b01f217e20b6cec71e5a198c79941658f661c6c070844700d643bc7b381a104ea4aac19986010bfa3f2c2b0848f206e0392060c0c122c204520a5cee5081a36ea08ac0e1018249d40c88115059a17ec5aa856b21561bf40b68633155a48d424780e4822b0cb41d6816a81f305d423f905281b309d430085ff0d9221ba040cb4305f219fc94d84cc8027036496c80d90026008c05b80811d7637bc744810102ca3aca040c0d90026008c05b80811d1204043c181c326f2045206cc0b701f2036404040f9802603e40404115879a10d432740f99d723c5c07c8f151dfe06ac1dd80b881f33ae4011843b01a629b407c8f1d1b8a3b84225805f048e3c8c98440f9804610ec53680b71e2a111476f904b22190206701801380264b6404040f18a8e1e7a040c013010202dc06cc0d3077102ee8b080d905f240941fc80f11f0e0902040c0130102008c05b83b9029a012425486cd0a42182c26c8d0f01c6095c05d849722b206740a540e3829a012425486cd083e148430584d908ba038c17182f30956456430384cc8177008c05b83b9029a012425486cd083e148430584d908ba07bc12b929d01760b0c24b801f00e6457410d85d906c60dec2be84ff1a1e04aa05fc14d00aa036442982db22b1020605b80230026137c22e85210772182c25484d9036a107c3668081017e09cc07182a9055618843158d09078a4412071c14d009205448ac867f0cfa4a9a05fc04909be0384051845d093a0644966915105560fe41ce408189521b3420f8023016e0ee422e84df0a4206d430592d3253a007c03980808177095c12685148103095c024845d051209c443992c924c60e72009c0230026020407185a90872114c04f838b016e04040e18e890c12020c8c88459079a10942b08571017e02ec756933b1d8902ee02f844b01761c7c3db80f8817f18247448435017e3c942068c6c817f3a2421a83050a3216a421c8453013e0e2c2688083016e112c0d59213017e2c3439087490fb2079427c80890d762ba420883b48103004c07181f90102114c21d860b110a146408a8ecc829f39cc45f41159d0e017c225811509ae02ec38f87210f6e1f6427c84f70d76126455c844b00be0f5487e859b0bf6158407cc5171d8502060408083004602dc35a814e8103020c01180b7010210ec5368459032a3b5476280f91d590656743805f089602ec26b871d0e3e1c1c8198eaf1eea3b1a040c023032a013c04180b70182121c229860b04ca1b0c44e808083f3038c0098083004602dc0fc843b110a0f3421a86b50a320b14782814f03863cdc74d8f3b03461a94589414f88762214305804f031e1e6c9c88203023a053c26184bf09c2458c21284e31fe615c42b5863321d642ac164937c858b10d41e6860b009e02dc0d592130e421d340f281e3026605d49c8820303862c42101c04f01c21e6c08e908522c603ac21241f98046017c04180b703f210ec536845904063bcc29c8f2c84073e8c77541f980460654027805f010602dc909871f0e0e10ec305939114da009422c808103f23c9c20688a683f306ac1ea81f9111a3a52040c09f009e126c0ca80e124ea047427084250ae215ac8678633010242120fcc40d088e00e47da88a322d61c7c29882430f6e062e3ca859281c707e400940c183221e6c21792cd21ae072491582f7025a1bf43a18fca8027008c05b80c100263a2406981010316008c05b810101a63a244218dcd013e008c74485a90872114c1c584d1086a038a080ce89009e1a741348100831736d40b28dae802703046c88df1004602dc00983cd086a062c0e18851201e0674533418b88a618242d48439086a0f34435838b084a13440a6804922c202dc02281751c22038e1828519035602fc80c404589c603843cd9085247e1acc29385d28027384405b818b10a20c1428c84530c12053402484390b52379c70b84d7017e1d243a7925702ea004c43185d304ce14c46fd81eb168e01141018243056220b2009c0130d56038c1c5418b829a012422985a90c12458421c80a301c2064492d838b057e4214085879b084a48fc293818b1051))) (q (q (ReplayFast.packedGroup 6 0x112c13d8218834f00ec740416590b23a7a01dc0b7014a00ec06a406788663cda01dc01302ca26ec38a874d00ce1fa40c1803b1e7222dc7a0403ba55e019c3f4812302ca00ec76f887b034d00ee03390e302ca00ec3f489bb0e1e1c6c79c80bf02c9069e03381231e3100ee03384a10075045610f82cf044100ee03387e90bbe05940c18067007602dc09192af022a219c2f580ac83034d8477541659da205940338181089e2bcc75c92032402004490441819da20f842b3417f909e05b60448b7482bf004c76440e380063afa033c0b7014a22b40718db301c6019c7cd800302be3b247cd800302d9057e0338f9b01c6057c7cd817e82bf4abc75b406782be038c009806702da019c0bfc3cb1d7105b68458ebe80cf004c01d854d00ce3b420b2c87d1d9d057e0718ec2829f10dc219412f80063c6208ac87d1e39038e00080130306419479440c1916e429485040bf84f6443204bc439225218342a79058810301642a4848d202101c60098dd0809b09f43fd87750dee096414c8f730a622bfa009c013000610dc25440138026029405b80d5009a000c0098ecd089601c2026c013014a013405b80d50006015c0c18e7d08963e6c2a687690bb501360268ecd089602dc00980a501aa004c001804d00e33e6c2a687691d9d01360388013016e000c05280571cfa00ec0268e9b213a169404b8f24809b029406a80a31af235ec21b84531f36030402640718006004c02b808100e1025e0268f9b086e114c3fa91a5096215ec96d4071812e3a0c0388e50812f00ec15289bb000e1c54053874d116e3a82040c0130356112c001870101561df438787150e361d34850805d117a020445b8dd28103114c57b80a3086e013491b848d09220c3c91f8fd080e716a48b0854480a7243c25e85988027000c02b84370026025c0ba807300a610fc069848d092202047438ecd1cb636cc0bf91751d6a1c7462191b30ece3b3c45a8eaa812f004c001805700e6025c74380d31d9a396c0af8db2812f000c21f8491091a02060018803013e10dc2298d4f1a9602fa039cdf10027000c02b8437002601cc04080d3022a025c02992130e3a1d9c071829104be3a82071c1751ca205ec7388c432366038c45a8e64822b36a40bb8daa8103015c0be40738026000c02b807301a602046e680979d360a4473e4081812e020474182911d41025e6e980711b5501ce7088de71c2e01c645b88390e91004e0018057002601c400184371cfa38449ba80d31e0a37340c98139113101c605b801302ea1e6c001805708a601c4069843f1006123403980970a9a038e3dc8e7e812f33ec07140738006200c29880d30356015c03992130e3a1c844a6874d012e10d408a8e83030a3c2a08ac51b03ca04e49458e70812f000c02b84370326025c90987230eea22ea038c1ab0006015c6f08e1704be0f0c6c890670172384a009c003014610dc229801300e238446bd8d79087e200c060c48d092202fe7e580bb8aa20e2a038c00300ae10dc2298071087e200c24680bb086a030467d8cf7017e038e2ab8dce818306ac90980810e423a0c3a69178817f16d435a83cd1ba636fc352814e8177064c0398081012f3a0c77881391069020690987210e9a22da039c44b0b76374a038c1ab0896378470b8d910a3604e40f040138026034c708401381a6438c0d58e171c16495c85290ee8007004c0018045816e029406a4003a1c6182c0014023830e0efa001c0b700064b6401182e705d218ac16682890769008e00192d90026029401180b701aa01240a68073079a01c402281c30302067404087831dfa3adc1dd8a66810302940c088f3012e1c52022c5a908a6458421c80a301c20e2c27184e1084a233c02285d30f623eb2038c3cd004602dc00980a501aa053402492d900e202040e18181033a1e0c1e48a66810310e42d4845322c24b640098023016e028c05f838b0e1e10948d7804480e301ac223814d009210e42d4845322c202940408181033a23cc387871b0f663d9c13a83b50bfe15842b58401093201c44aa84970716421408686952205020621c85a908a6458496c80b7014602fc1c5870f084a23cc0ba804480e7000c0408f0d002602dc011845325b216a48b0811525ea029406a80730e1e02aa040c00308a64b642d480b70046004c0529161022a0354040807301761c541f888f28177029404bc74d04063b0a040c70f212d01ce0358447016e008c22992d9087216a48b08115029a012438d87b31ece09d41da85ff0ac215ac200849900e2255424b838b0d2a139480e861f14de42d489140718b0a15fc26585d3091e1b4a012c61d092a131a001c00309521b3420e852110be114c00980a5004602dc01282af05520bac31080710382143c1dc8049029a31541e9810b0966025c0ce92a7032a086a038c2ab016e1e6c91c817503421df46b84025800612a4366852109b2008c84f80b7004a0ee4024814d01c607bc12b85150aa6456431989250d924a42012c4a90d9a107c20e852110be136422980e1036a0ee4024814d01c64b4c0a880bb05820f3419240038182004c052802505520aac16e82e70c4218ac1e386b7059a01c40c0819d067e3c146a080031ac101c605b82eb05ce072415582af08a61e6c0b98175085e02ac300870f04ea1c6c7b38d70804b03040098025030202ac387871b016e) (ReplayFast.packedGroup 6 0x1c7404980030212158447b805f000210ec006800f0036115c18a8ecd1dd6004400f806700d609948d9819314da05d474d8e7d01b600ea00dc00f1eae1c8c3ba82811d8648a4795400f8006167400d84790d0e00e41ea8f570e3e1edc383871d0f560424332805f001a0d148a9840d0ac611bc08d849f07ca0f9c3e885350f9a0374007878a80d7003478284571e0101a606980018026000470a844d0b4a37c40068e110fd2382c035888f1c2d019e03480028087068c7fd87d6801b010c22580030026015c0338f19023a0f540d5800d00ce010c060843b09ce004c05b84d109ae02d474f40678086030421d806700be139c00180b70b3a006c35e80e307aa11e487e84d1016a3a82071c0671eae1c8c3ba88f70502010c02b80c108763ae476f8a6d1105019e02180570182019c20b80d3002636cc6e880030fc6135c0698daa80cf010c21d84e70006004c05b80b501a613446d98dd10fc6370a022c51b1909010e02180c10006034c08e8ed31b6616740224043825e030421d804300ce4d84140872301c61dd47fb8f0b021a23dc75081931de104be06080430026052c09781468297004c06080431e1206141dd814b01a637420a5c1ab02723fec909412f8876064c09741479d3e09ec071412f8026034c6e88139112d043608680c10876010c9b082810e3a038c3b38dab032640e46dd410d81a60302071c0db0fd5030600980011c2a37c40338e16815b1ba4656404380263a0472d80671d05000e02180d30006038c6d940038026038c00180ad1ba2030443c8dcc81834b6406040e3802604340018043048e04bc02f80c125b23ce490987230e3e1dd4383820502723a047448f0904f6038a097c10d023b004c768410d91ee000a060c00300263cf405688f71b9d02b6069804280e30bdc17281531685019e9b082810159010e00980011c2a010c227844d000602dc06a88192349010e001800107da382a001c04300e2019c08e80d30502000c6d992d91b9a4d840568dd2800704747ab8723100a000c96c8ecd0cde3b4a001c10d023a3d5c390874d0e461dd41408003211e05d405b85190a4211a40608f3b07860a346028f4f0539030602f81ab018241cc7e481391e163a24741411d8006423c0ba80d31ba23b4402f92d91e7203047a040038926000a033c067023a3c1a033c147025e01c421d8a6d2366064c7678dcf1e4e39fc0ba8e9d0e4e036c41b847f00ce3cdc8bb858108ad047600981471b9e3cf402f811d1e7d051e0698070825f01c40698dcf00e210ec09784330c163cf479f8ecf05020f0c8ad412f9e6e482c0018f3d1eae0a0476780ad1e7d01c600080711c2502b639087d90e46201422686bd0a3606ac20a902c80e3183400080131c2a4b6470880711b223d5c39188050cde385a038c0b70026000470a8283051a01c41338e17079a02b4700411d889a1a9a021c04325b23bb2021c0011bf63bb48308eeb00063bbc1408edf016e034c7558dbb030206ac39187210eea1d34306811d1dca052c0218e651d123b6c1dd8848823b3bbc775843b013e113c3ea8ef10d7a0f0c94b8cb901120a7208ac6bd0a36322a021c043081a128a086c269012d02d6027818f023a02d2085c861072e16ca07bc13901ed03e612e835481c7091c42b40bf89ba1a4c1c540bd88d22dba056c3bd17f9009630d802480ff06ec9a7407580fe15cc18a40458d7a006a01dc035027243440c6402d881a0f9a00dc05f050202f2002c0ab1eb64a0a000c0450076006c0028000803700b4000801b25b2422c1f08003212e1c3c38d92af1e5e02fc764404b821603e4088401b805a10e40a6801b014a01d420492cf234e070420290cf094e19443068af30ada20342c284b118aa00f4136819d172e043a01ec03d210218cc35585d2807b0b1c32f401b80361284016401b807a012c016800107c2000c30682570a9e16642c980710cfe19ec1338115003600a429685e680e3153c12b860d00963fb40f68ac720b616ac916403d807a000495783e10006422c781908b04f61db40af403d900200b6016803ba55e0002016c03b00020f84001802d007a3ac40a6803f0fda01c201ec00107c2000c0568f3900020f84001803b005a00f484b870f0e360434773929d00ba038c74b81a31f7d038e01d803d005a00041f08003021a3b9c94e805d212e1c3c38d8fc701c5043600083e1000600ec01690970e1e1c6c01f909d21de06843e98ef91d4a038e0a6852108a2496c43940ada12e1c3c38d80be807b000401683e1000600ec0a687ed1ddd00b600083e1000600b429b8f3c805b00ec0a6804900020f8400180a5007a02b484b839b0ea61c5c387847f0012051c3ab8c0303fe0ac408880e11d461fa401640ad807a00041f08003007e0b5c76c403d848600f2038c82302bd00f601d814d0092000484b839b0e2e11fc3ab8497021a05d40f5803c80770004957800587c2000c0d3400180020014833812e800b004c002803b1e3e3c843f487d31e2100ee009803b00ae3a02002c2bb000a01c402b800101c501c601d8e5720ce397a002c4e700e20aec002803b1cfe419c73a40058026015c78c80570356029414093610e3a1c443b385a72152098400280ad030e084c76f41c1a59e15fc8d34071838201c48348e6f0383070495780708383370c01d80571b5101c603880131e72)) (q (ReplayFast.packedGroup 6 0x42ac350859f090636a210cd0970e2e1dd414f82430c16148433f85990a6204ac1cd8f710612325a109c4330c1601020b9c173003a48ba102ca3f140621dc52983cd06e6080e36c8a5083ff01cc6e741fd8d320cea0fcc5ad03ed07c62348cac83cb079465a4185879a067455b40f9872e1daa039c07303d603548cf804080e707ac6c88db30c1a07c496c8109087207ac06a8dc71b9a01046e983d7088616a41ef8073084a15ac1e184d11b8606146d5923f0a9619ec2cc85d304861a7c0759097258a36fc38b870f0eea1e743c480f9052907de0508455071507c617b82e505e20bd4312866925963d442a7825a83d7033c08e41d384fa066a0ddc40d00a240a4403419b860e222a035c06b051502de05b86e90dc62dea0c2cd910e96374a0bdc4550142418421e92010a9a12442ad85d480e701cc0a5c5a90c121154050843d0a9a174c487848d066901ce0398011240501ce304845500b204040394059887a0fbc304843d0b52174c41486fb20c2005402c826d105221b41b2912b02d6031c1da40eb87ba1ab4075827e828f115405084650fa9043656e8c99238a2f72084c031020210cc08481010a4200c40a7814b242a017c31084390c561abc21d841f083a114401882e705ba0aac1548413028e0f3c6b58d0f021a143c84b827104de126438783810f66066402a89e100ba03142ff85611ae233dc20683fe8297040420e84510c560b9c368924300be051e31084390c561abc21d842105ce0b7415682ab05520abc0dc80c3079e00bc086827104de0e0402a8198821b0b7417383cf0c4210e431586af05560aa45c9837f1ac50426068805e8203017c06880cf0c620bac080919f095e00c4317862b0c420b9c16e8625055e0b341e78109110a146408681471a0a344c68a8d191a1a33a41da83df0786031c27288b30296342c2068c65161a13d4639414b8b52015c88c81272615051e06780d1021a352c6c1862b05ce0b3431786210c62189415783c31af235f46b88cf7076a0f7c432844304ea031c27288b30ac205d47db87170e1e1c543ba87b30e9a0a547a783fc821b0b7417383cf1a1e352c31582e7059a18c417584af1af2360c01883c312ce31fc67b8c9b09e6168c2778e6e8213119416e82e7079e00c46bc8d4b001e360a080c2e70c561b5c16e83cf1af2360c6a58031078649746bf40f7875e0332058d1d706760ea406540af819e0032009c01314b1027e5ba8b710db22dca035cfe10b2101060018dd0801b0404097800d08a6110404f85a9071601ac27084e3015e036c06980b1023a02e401a804080d74b6408080d3016203a406d819b02f6423c29882d3021a03dc0a3806b021204e427e410d838603a408681850566298c0a589fd0d35052e7f28435153d0436086814b1e0a091c113419b820202c4074819a82f7027c220800d020216a4304937b08a616a40fb410181b6003413588290c12218c35585a908a6110404f916102020c0402f88ce820305ec08080b1027203c20bdc00d0c1209ac43186ad1052114c220809f0b520e2c8b08393260248fc293827e8203034c08e40f18182038c309818c8083091c159804081634b6405880c0815f114c2d4860922c202bc07840b181b600340af8e89037602c4097810102f606320ddc4e70202070c744860908a616a4431812f031a0eec0d286d515e102c6744812f016218242298e8902020ce427381c3031a06947e9400d81ba09f42ef828d001a18345c140f59476319c0e98b0c816f2d8c36d8b60801b003407a826b03d606ec0868b4d016d06ee0e780f584d202e2020c0f503f9006e0208247027243e400d416381b607c405c843b001a177c0b18193025e06ec0af818f051a09f40ff81f8837704bc0c28003027203a41dd85df051a09f40fc882f1fca1cb20b1c1630376057a0b1c18d03e202e421d8a6d02c604ba0ddc1f1017210ec0c681770b6a038c1e181bb2366000445f41bb81c60f0c0c68177000604e4074800d0bbe0a3413e872d037620ba0ffd27d0ee225343b38349250507e61e68435152907c60e7800283df4d3404d41ed8caa21820f4d04d0696174a0f2c46919510786304903a839310dc04941c1940a2b0c0448a7881eb04e43aa87570d721c2c07a8007040906ee18d83d102a506ae05587170dee43940f487fb1eda468c29887de8003000441241a780024ba20d1c0011c8506360008e24830300046eb4165800234920afc0011c39052e0008e20828f000470f412f800238d208fc0011c7904760008d9e821b00046cd4109800238b207bc0011b31038e0008e4681bb000472240db800238aa060c0011c8102e60008e2e816f00046d14093800238da035c0011c6101a60008d2680cf0004690405f8002348a022cc9118e60f8c63d40438892179201dc9e50b7d006e01a80f68027295c36c8a54801f0f0c022400380060036068800101a6375c71587db0786391a001c0011b3e000c13e829b0ee21c443b3811f1b76033c6c890972416370a001cdd3078636ca000c00100d236cc6e983c30006004c6e8910b0ede4c9a000c00d0006004c0008f390a4204747a083c304f602e48ad81a103460594794400185023d5c47b87230eea00044408eaa8003003c7ab87230eea0a04000843b24163ae478d8883078646cc0c98a6d02ea3a4473a81390085003e7ab871f0e0e) (ReplayFast.packedGroup 6 0x4480481091f361d1c9a881cd0b0609bc00680010cda0dfc9198699019621bc03540c18a4614f205dc0d1000102e62068ec2816b2f8c5f286e517a1028e00088f30e2a1d3438b87750ff61c3c1ea844904b200140ae87890a6614d42ae84d3077613aa050cebd081a3b1a04ecf29081a3c62049d36f15b5020604e800080ff20c4000406d85c642da034d3370001019e00084df03720eac0b9828e80bf2bf402f86e90dca325a02fcc990dd63382027c00108c20bfc34585b10c01012e00082e305de06cc3074049800210e427181f880870d743c3403f94a6294436e8a3e8077436c00040259d9a008c6f8800121b63b0c2908d4b1a9e1184254841d083e10e40de8ecf0c1603442c4800f1ef6014420687911d56090c29882b92179008e0678000801b0284000400b8846050c3f781d903b62822000c04300ae0424049800101b6425c0c0843b009e0374069805f0096019c442818f01c6121c08f83c3081a3f9c1c783cc80031c5c3ba80690212010c06d8023031a012c01d8083029a0584229860b00020304290909f004a3f2c07180d9245100060218023031a012c01d814d0092036c0c08179001a068c02b8093007e1c5c3ab8001014e065406b800b110e02e201dc18101b6010c02b8093007603043a580e28097063406d804300ae024c08480dd00da034c02f860b00ce03040e1811f034a103458b40238e1e1ecc02180570126042401181810876037403680d300be02d430580670182109408f85610c51008e02180e1001a015c04980690212008c228852109be01fc0da803b010601240a6815102c200948ac860b0cfe4a9c0ad82c10a62012a01dc3b90255008e0528717001a068c02180570126030400080230a6e02e47ee925a804700340d1804300ae024c1cd847f2482499c05c4001801a068c0d38023000200ea011c0db025e0eec0d3800d03461c543a687170f821e743ba804300ae024c29a80e30002146c23180230c6e1bbc0f38b4b045218ea006c00d01aa4b64060800d0302183421c804300ae024c0348109010601240a6816101b6114c2d480e30e96063405180e10716109427084e30ad6233c91f8fc50ba5017e069800e8087010c02f812b0c16053c0218093010201b40c040818086017c095800f01b6057c8379215023d017e02180db00d2017c0af84510106058429080d3060a06040d181830c1612a408e841f0d9a26ec07187170eea48a413a85ff0c0215c42b586c90292131c23f935d20a602e4298851480db10ec06984a90255019e21d82a708a62bdc305856f1572116444284030bb212dc0d640438102057c021860b21c62ae400780db0272226c21d8459110a03c425c81930fe5010e08f8043012603040af8081020202ec00780d30302048c0d180e301b6146c06d818300ce059484b83c30e2e1c4c38a877500da1d34914829f03ce078c1cc822902761e1410c412382be034c0c080db0306182c049806908a610e42d480e30e960f0c0c680a30716138427181e910b6233c2e981270b922ad205dc1230346003405d81808247103430580c10886048c0c0843b01b6038c09c870d078603c405c8c6d03260f32091c40d1cde1c3c02887910f66090c298818a817741bc06d408181ba22b40b040438182010c08f8407023e037409180d48087040410d804302be123424880691f96038c22980db0a36020400780d303023e6c0348453086e203c0c680a30175020607183c300d210dc0328035027203c4051838b09c6020405c824701161c1438487510e9a079c0c18181100614c488b40dd801a03740b181a28087037490580b90086038a10dc15f086e0fac21f81810a62153406d87a9034508663ad9267049507fe01984430a2e014482084810ffd07ae7ce8965019907261498b6482c3000c06e412b82564b640d1412b81ba058c06a411d839211aa007c00f023901061d982750526211c2348b3a801f07fc007812b00e6373c6e680410b46086c6e182190e2e1c3c9338dbb02c249046d59247233e371a0b0c073001e07fc10d8dcf1b86086438b92671b7636cc3878f61025637346df81611b5603847d581eb00e607fc67b8cfb0082086c6e78dc304321c5c9338dbb1b661c3c7b0812b1b9a36fc0b08dab077609c415c80550dee0f542d184552036087c9348dc708861e242689035249e23641cf8bab09e22bc210fd01b05f2183c03b827504a617a210cc2190436425c6e1421b80ae07fe10c8da903fe1c5c88841ff83fe087c6e18437001e086c932421f80e6373c6e985a3008233d467c812b1b9a36a410c8db3258e26ec28d83c3233e266c38b87130e2a371c29b87750e9a01b4914829f03ce09dc13c830b24e1086e29883ea80c7018c0b5400f801e0102055c2e505ea096c965400f823a08646d9845308fe04ac0ff85a31ba6373428d860b0156370c3cb839b212e21fc29887171b7e1dd410d9229048609dc2cc8255097a30bc0078369179902ae0958dcd0a3610dc02b92c71b5202ac81787170e2a14c43ba874d07de00442fa421ba4a6374a10cc1eb1b2104ae0f5812b1b21084e30d85b2837b06f48fd412b823a36cc10984371b86107c0ff8451212e1c5c3fd87750082182c2c491611ba60f0c9148cf919ea33dc14f8275048618042ff86c90ad615c411185210cfe08642cc88170a6204ac889839b0b72)))) (q (q (q (ReplayFast.packedGroup 6 0x42a049c1a9012501f6060807c81ab033c06a4203819e14320cac41f032905de0bb8fbc80970bac0254201819e490a033c0671fb507f6078851283f303c45aa41f78182455a0f7c0ab224d07b6055912883bf034440441d981e217fa0e6c0f10bf501ce05d8072817f033c05f41c381b2452200bc017057d06fe92084b524b5067e961834482c348fc040414d8c8a019422183fd07f61e2429284d50ccd051e0a386e90dd62b820a3c14715aa11a456e41478dce2b6c2348ad2816f067c0ce80550b6d01c60a6851080c702dc34040378186038a00ac0bb001e01c412380370d2e005202bce6f1f1a494a01bc0231c2e02ec0078071048e0054031853100ae04e401b405780ae008c6f04037806e494a038c023241637ec0a3920b0176003c00a8531008e3bbc21b8147002a14c40b080bb001e39bc38b87fb0b72166c0db80630eea48a413a80710e2a1d349518109241645b42a88e8c82c3482c7784071828e10dc011920b0176003c00a853100e237fc79d804709523bea038c023241637ec0a380630786015c00a920b0176003c2988e6f0e2e1fec3ba85b92452166c13a8e65028e02ec0078e6f0e2a1d3400a8531008e015c084920b00c610dc05581830272077c0f381a10a32032c45880710022058477a4147802a15349058eec801b00343974001828e00020dec00d0d3106e600681fc81ef003407b41b783ee0002058c0b1000103e600680f8817f003405f410b801a042a0dad2ef000106ce00685e6835b003419a41a78a5200020d2c00d0fa9068e1a18000832b106c0004193a4d200020c7c5cd00010636006842c819b0034066418b8446000209fc13f0001006600680188313180c00041818c1e00020bdc00d083105ce0068232824300340904169801a0fd20b2c3df0001058e455800082c300342a0415fa14e00020aec00d07b5056e98b800082a34bb4000414f857200020a6d0c30001052e82480008293431400041438816000209dd01b000104be0c48000825b493400040df81be0002095cf450001049e9178000824700341ec411fa33e000208ec00d072d046e0068390820b06dc00041019e960002065c0cb00010316062800080f301e4000407780ee0002078c4610001039e006838a81c700341a340dd850e000206dc285000101be0378000805f003401740d983720002068c1bf0001030e0618000818f031c00040c981920002067c45f0001030622d800081571154000407b80f6000201bc0370ee21dcc3a8820080c7000405d800f00c6033c02b8ddb006a0054298920b0a9a37ac0828df480db0034430406380c63b3c73787170ff649cc00a40638a9a005201fc03f00c6297c3748a4480c71b6c3718a4280b3294c101887680a700340f64015886e243c248801500a61234804880300ae3e6c137860b00021154084846b097a016400080ab0b1e15ac7e5923f03ed01660cc817d1515014e0008015086e0fbc0088609086601640a54015802a1834000800d08aa0054487848d092210dc804880300ae04247cd800f08d610cc28c84bf028e014c0e68747015605ec82b907f067a4c2c19a837b06ca05540318ed31d0604e444981831c2d018e000890f08aa10dc23584b1097e12f428c806300da03046668a5919c630e408d81d70ce903063708c3710ee33740358c5880db29046468c23192e31143f28fb1062d01ae18b91e7227d018e000890f08aa10dc23584bd0c8d014e0008455086e014c23540158002243c21b8455018211ac25e8599001a000421b83ef0022115406c80cb121e1244060846b10c210cc0a384bd091a0054804880300ae04247cd81cd0e8e02ac2c7806b046a096c036806301a209cc42a40d9800210dc4878455018211ac25e90091f3616649a88fe081ab00040638bc881a71be406986e50dbe1bac65040d381a61b8c3748ce681a7327436d8c9e8097437c02540c1801a0004804880304de034c234890f092210dc1f78011002a015c7cd800f07c2115443080d501b2160406d819914e22a245478a8d01ae18fc1868677269a12d440e90490fce091c060857881b700340008f9b00ae10dc038890f091a12441f780112012200c084800f08aa03743ea80db01c229ec1d985ed019606dc7b880e3235a2edc0448a2281c72ebc044820481c3091c77840db967a29c459a8b37167e18e40cf86e50ce60cf440a819701b503760008011002a06e429484df047a212a06dc00d02aa1f5479d8b4109da44fc57380d116590366000800d0b2a4c5c25984c10eb2035c0cc91150faa036c06c8b3516722d0459f8b3307ee13a436d8f3081b3022406c40db97622e345dc8bb7175a2ebc2748ef681b3286c50e8a251426288c50c84e9265d035e5388a83011227ea06ac00108aa11a4246805703de4d440e685830b1a3f843a38949262e032c09680e7095e29ec0dc850703320a5c1c38f0a81a700040068f9b00ae10dc48784912012200c22a8175028a034c0e688610e8e43ea069c0571f3611a40388001001a243c02b8437100605140be8175091a12441f78011002a4024084845510c2018c2ca87590cfe09bc19440638002018c06581b701a209bc1c1922507090346006869902d214ac31940638002031c11e806280d7243c25e806b08d21662035c00d000210dc4878057100606640cf84550922218425e848d07de) (ReplayFast.packedGroup 6 0x32a043c03f0c1602140bb84c302ee003c120824b0dba32e40b68a58810b00fc49980850c1607f2042c933007e0c743ae815f003a042420f860b02c612f4038c42f0cd219ec25b929e80c73c9c78b8e131d9e0194837803922ca425c83680510f221c3c38982450c8a1ecc383853b07fa02341ff8443223d0186793840d1e2d00fe01f846508ce01845b4807116e624fc33c4061804600fc21c846708ca0184138841d001e018c6538089149a0c8c25d8085127e24cc3ae91c506b212143d2816f27162b42042c745190a1aec14983c3004a4d1a031c03f0872119c2328061001e018c1d986e9006e092c04384bb0982052c66283c301a9018e011843904e2119c20e8063021a32640ba831d0eba0d640b78b230992316a031c023087209c4233841d001e005436d8085006e022452084bb0296018a042c31d127e1d748e28359164a05bc56f84c918b901865ee8bcd0dd21b6c5d2893f17bd00fe011800f015600fc0308469097a021426181110bda0e8c1cf80cb003a04fc06b8845001d04fe59d801d0046003c06bd1c50442035a042c03f00c20214088c469001e02ac29084c3034a05fa042c4690046003c05585ed07460e7c065801d0022130c0428feb0222471406bc16b02fa0702042c3cd0fe20b0c1b5816b02fa035a030c03f015601842f683a30196004400f808502c6161c2ee87f122fd021601f806102c617b41d283a30256003c1d98023002a1834137813f010a018c5d740858046003c1d980150db6018c042413f804609bc007801500c62eda038cb7516e61b6c5b44061815601840bb84330349018601f800f002a161c2c0815b00c201c4056c3c3011702e475c4071807e161c2c08061001e056c011801500c70274056840d0fb6382a030c00f05be0bbc055808b034a0eac1d88025078601846388c6b18d2310425d84c10106149431f82a30d0a319463180e90ccd0096011800f002a009475c403f801e24cc055823d049a018c00a81770116021c044803f097613040a5821b0b0e01c41e1860d01aa1b743748eb907c6333a06ac00f004637c400a820510260282038c933049a02ac11e8177001e018c0458089007e161c260821b0976091c12280711902323c1f186450b02088c6494071849a02ac11e8933001e018c0bb808b011200fc26084bb0296008c00a8071013a02b42c38044815b1f6c7014071849a02ac11e8933001e018c0458089007e130410d864109760c8c08486690db61a0c63e846d015a139c09f807101aa06e41798bf901063e5c074858719060f8c24487c5106609f436340ad8db600fc260821b0976052c04580ad07c6161c64140ad801e005478a86bd0139022e0568c71011631ca056c0ad19561b8c65f40ad8dba02b2126c0ab047a24cc00784690a42130c0bfc24104961b740bf8cb88497295c65b808916e50906234800f047f3f9c520808916b908f606680bf0da108ce95b821c831b18242d4818d039a149c414422da10206b2114c7630e61044626184bd0221089e1238eaa84470fdc23a4221803a004416c421f8c32188c357421b8436087c66186dd1981087e37186e9198d086e63d8c790db631d20b3c17502cd05de0bb87450dd21b8c67241778e8a326c36d8c9882331dec61a408b8db6319a01ac139006a046486c8739076e0f041dd873d0e0e1cac04581770c923e2210cc3fb0b42199a107c56d02b508262ce89f0821715e4085855f0b25081e13a812a840b228475e41db87a217b49b880ca804b14840128df0833f090c099917c804b00940cf840d03b5067e09f8205212e1c4c383819e840b137c06c80ab08ce046c00c83ab2496049a0cfc20508650096012819e840b119c01b91650f2211fc29892450cfe24fc3ae9372804b10e423390970e1e1ecc27380251da23b3c02385310376076e01d8ec2833f058c01d81ed0c16139c05c91650f22067c32280e909022b640cc8d4d1a923b447678ed3000a2b0429986a10fc214720cfd1650f22191430590970e261c1c38787b309ce3b44761819f229d06f608e82fe826f06f405840f598461dec64b403788ce00dc09b81c9018e119420e8023194e03d408b8ed281eb2ecc58b80f50f962b0c0b784c9189904de01b846508ce329c63681d5162e031c0e440f58f960dec927406180c203d450581d5148d018609980f503ba074458a40378046003c2338465006e031c03041178c7a329a030c2750486329c6368b1703aa0a641048770806f11942338439083e003c0118015194e31b401b8bb300c2076c10c8ac280c32ecc41f8c2b05fa0a8408b8c05071a090c0fd8137196a19846fc8e6f0e261c1c0478061102a477209bcc050486161443881d902b632c465c85e11d9237dc0288ebe822f1bac3718cb510e232e201bcc6d180a0e346538205196a16146588665045a2ecc1378cb70c7a31b40fa820f040e30ac1a682a105fa1f0c3bc89bf0f0a1e8408b82d5026e10c40ed8a49162e2b0c01b918e840b329c5d982051766093c13742058ce232dc636821b0176026c1898204843707d410782cb185508661bd8270840b0d346368c05149232dc65a81dd0f45072660281c918d906ae5ae86e916e5054e41e8a4c8107020c0a9405b8106016a05dc08304b5003e05d800e80df01bc00741a982ea06aa0c2d00f0309042e90e81b081d703ac0b240c1884e)) (q (ReplayFast.packedGroup 6 0x15c38b87750419018e01180151be2007c1e1820f029611c40314057a12e073c76f40478486008c0238df10786015a031cc2318ee325c5208733038d015e011801500021a7c7098b9b24bd011e00a800f00ae00fe7678eb91d563b4429b80468063003c015800101760bcc17a82e905da08bc11a82310156008c018803f00c6021e2328467010b2f345d286e317bd018e02e801500024cc4454800f01760bd4176823105d202ac0c0823505e6047402980e705fe3d440ad846900bf1314283918680bb000420f80c0807f02ac00086ad0c1a00fc2e190811ea207bc96c84bd096e0394040403f887202ac29f80e70c5a136c0b0403184de17442e285cf0d561ab4073852f247e18cc26d808080570c640a080bb001d0006015800106320ecc3ae800f0efe04ac1218023053e02ac00a87710ee6032c388870700ba39bc701801f0072023a015c00f0056008c00a8001048600c46f88ec300a23ae2015c03f0156000403d80590056047c0d28127047901662c2815a80630f0c0188c6d000211a46338c710dca16346374031802a003c0008243004600c201fc00f00021194233805f0b0a056c12180370032008c00a803180ae007e1f48e028033003c00a808a80270bb40c0400d85da0b7c05d4001801e004c01f8001001a00645bb86eb16da11a45b940198dce1ba44528b70801b00fc5af8b610dca2d742348b5a8003004c01f800100be00ac33580ab08ce003401d80bf003e06dc00c811b069e049c252801d002200c430e81b30b2a1704109403180623f7a00fc03f002600ac000805f08ce003405f905d004602ac26f85090a0a032c26684c500ee182c11e82df0106041c081801f07560e04807401f807e22540a38abf0dca2af2006c4670156182c0d24001807e004c015866b0a320034055801502121194234852103d6000407b83330d96064c1248245048e05c40e485990b2e17cc073801f26da233c23b847300b20f0c754840d1d4d016664b8c7f188a224433081570611007e01f8013005611940558521000211a42cb85f301ce15ac2cc80f703d6063c16f82ef0046042400a866b00b2196c3c992a7247e020c10a801e80b300ac199802300b20cf41388b9280b3091c01180f50786021c6f8401f803e3fac8d092e5201e1cd2015c0d308d23e72009c06300b2004c01585212521018e02c8013001e0e947b8843308ca018c01f80cd04961b945b8808914a9018e0a98ca680b300ac0078469007e016423380ab074a182c11e40138056004c0318141007e18342f6808480c7004c0078311060600fc0b288690c121f3c21291c50126018c21c81e10a4e18240b28023002a047c2a5923f0d8a0fc420692f480c7004c304816510d2156413a843903c214c41e68267004600541d9800f1c0637ec1238659168d004e0118015001e00fc00980631c06384c01c85a30c16047c7058599081a1fe2031c013001e177c0118015013e018c08f8f2680c73c5c1f9840d00c5027e01f8e6f0e2e1fec7b685310c16166204ac3d50f6600cc206906f029a4102043c0330bbe00547668ecf1a923ae42d180a907aa08dc38b870f0e261a8c350811f0ff61ecc3d68ec30b72103482081ff0299004e946802b001e00fc009846900b308a402c80ad0112021c04a8a5f0dca297204ac6db0dbe296a043c00f048e09241e6833d07a20c6c04a8f7101060e7c074809f0db61b7c5938c3b18be0ad4344808717c1027e0078247079a0cf404f8c3f0ef6339a04fc00f048e09241e6833d0dca30f46308b290c860adc34280b5010f1de48e2819706561ca202cc00f048e092423483cd067a0f443b2878f0112016404a8f71073e027c043811919b1027e66b877b1865021e1e6833d0db21a0c6188bcf18a6190c15b91c50ef22b4c0cb832a802700ac007803f251a027c0a086c50112004c18d8429010b04ac0d8402b801e00ac234803f0056003404f802b001a00fc04280890d890216006875d0636004a006c0c90a061194006402b8eba0c6c01f8085010e0224050802b019b32dc3728cb480570e8c06480ad00560062056c0ad0db61b9465e40ad99761b7c65f40a18eba0c6c043808919561d7418d8087011207943ae831b010e022436c80a103e21cfa050c75d0636021c04483a3019200ac653801988ce0062043c08714a2293c36c8a1b14a60d445264087810e296c36f8a5714be0d4451140878db61b9452a8a5d06a22882042c03f04520e8c015875d06360f441e68015010a036419982cd25d605642674085838a142c2664071863a1d7201fc03f010e182c056808508ca15f408480ab0a4212f421280cd01ce063c00e8070810b02b401f80850c16035406b800f0a62008c00a83c31be2047c0f7811701421f7473740d78046003c08486690afa07bc08b81630112107c5d28a4103b209bc10b820b064604840a440ad807e0214043860b015a035c08f813f0222043209fc00f002a3ae405c8116821b021401f80870c1602b406b8165021a321408f800f00462e941378109002a19a428d814f0cfe04fc7928f15081a045a09fc1df0315043606a8293021a04462fb8592821b302c3748c1281af182c23281b70be6164a056c03f010a021c305800f002a02ac20e842f0d2a035c0ae832f019a03dc0c984c3047e02b40e440d7807e107444240d583562da2046c18f0056) (ReplayFast.packedGroup 6 0x42402e86d30d161abc32b80290c6a21c40748013000a003c078833d003a00c41bd81910082010c05d82df05f644ac01283c3171623045d34043800222a4084805d0da621c403c82f305da040409881c4808303fc04d80fb02e500c6000875f021e3d9404d8079019500a60008373074a3dc4087401d8e6a0dec38c8b3a8023004c0848005001e03c4000860902ca16a40ec808d003a004403b8079005204d41bd886d0afe01041824029857e005e33582f901760e9439a4013821200140008031008605942d486ab0d5a458c03584730c66004c2b581d88027001400080130062010c00a816500d611cc21c85a903d21ab48b181090d5618cc03e85cf02ea47442fb80df0a5e0524014801680fb16a42b581cc80d700c4002804302ca458c00980010b9e1ab42d4836506ee008c084804500d60ed40fc80dd00fa03ac0be407d82ea042403ad0ab021d01ae0b2817501e2000404691d10bee0f74092817d256214ba022c1750046007400880c302d60d5a021c013004609ba018c01300461854002401382ea001400980310086017c02b8045105216a42be81cc808b001402b805f0cd2008c084800f01e20004454805d0d5e01b40278fcb0d2200dc06280db039a0df40f985850eb205a4022405781e20004233805680bf03c4000802b008e015e03684690609010e018801302120014000868b0d5e1824414804304fe47442bf81ed008314645d280411705010e414816500021a2c33584db119d00c6009817500460014000861b0caa195c32586ad06fa010c02b8333036a009406c801d0202148406d85f70016026c01840578c16011e3788bde808705d4078817d008e02c2009c17500460014000836d002605f4021803f0caa043c18d8063008f007400881128087008c009817d060600041b68175021200143048165105216a435581fd1ee2043c23988ce807f0c0c08480f1000222a4357806d1f961a2c233802b03fa24ca009c30300020d740ba8109000a03ac02e80130c9601c4302401380020014084830306ba05d40e180eb047203c4015801300d900ae23284670681004e00a800126620d740ba81c3047205540a0830306da042419e86350caa004c09d82fb06320c6c0158be317ae2e5453e8b40805700ac01f8a17173201ac5de403f866e1de44df8197102e44fc50a80b3173900ae5c48b91025244fa009c00106ba05d40e1823902aa0db4002800f067a47f4021801d0202057c031877f1ee20bec015803f14262cac5768b8f039603bc009403f807e285c5988af5039603b4009403f866e1de43c081970e6e44fc5778211142900ae5808bc3172a28945a080f30396004e1238e54800b003c01f8001000a1ab4355802b008e017c00a8013011201f41e18075053e1dc4388808300ae00ac023803f0026017c00280010d561ab4044807d078601d414f87710e22020c04087670046209a041c023002a020c703840d01263832041d0971e3101f601180151be2020c35e8eb11d7e41b403e408996ea172c5a04083804637c40e98ed68103146c35e80bd16e901f60498ec880eb2d641b88b2e807f089c015805f000a000435586ad0126091c0f6860d078600fc1b88141109a211201fc33d00022e9411f8377098603d2002c05d002a0004998802b00be008c08480ab0026001423385932552192c01f803700ea15e47a382f305c20bb404080451022020a03ac0012552052c25d804480df01ec33f807c808b09bc50f8089167500fe0a080711266042c1d0812a800b00ac00a80470026011401f802b008e004c022801500024cc40568005015601b432580531152461c019801500024cc4055806d0c96165432b8053015a0174454802302121a7c03d857300c603f4123806f034606b42cd89f11dd901be0a5807b099e12b403e8083074e09bc0f980e306f9018e055806e808b00540009331015a0014055806d0c96014c454805f004604246f880bf230e13142568075048e01ec17c80fd0746018a002c01500024cc4055806d0c96014c05684cf0cfa0c6c0118015000a00fc6f84005800202ac036864b00a6005499883c301fa091c02280bf1dde0f0c000869f022a001477940bf804637ea022c023002a06bc9608eef008a1af46fe40ad815600042348465037a1662009c01500024b64015805f00264cc401d80ac816b00cc10440ad80ba0b842bc867f0b29024e084809280bf00043368669211a087a009c02300264b64137405d90760002009c0cf008e000496c801306e60db41ae875d0852070c065801d0022017401180cf00020804290841d0e76014c1ab405d80020bfc26e820080274b6406780010026192c036846708560092009c05d002a000496c933111520424067802b25521654234846702f601b4029861d0076017c2bc8f470025017696c805c81431dec5d3406f8eba018e21480ca808f00043358fdb0d160a3c17380470c5a187435784390b56057429f84390b96058a023c001051e0bb47ed812700f615e401592d900630054000933110e21652015c00100563f6c147812705da0b7c05d806e805700c418f83130642090c0158063008d027e3068023002a37c41e192d924ba3812031c2e505ba000435586ad0126008c00a800f00c63bbc70a8f1920da3ca2049c20f247a052a031c60d00021ab435582dd05ca0cf437f8063002a))) (q (q (ReplayFast.packedGroup 6 0x60028001086a0ef475a40018022000400280ab0d6a10e408e8fc3001e005400980a50d3e003475c8eff1e2a428c38b87150f821d34376800b00323c62006c0110002001405586b508720474359864b1f86003c009800d1e0a3b340c390a30c1a1c5c38a87750e9a07b42cc85190486078c02882950342081c792400d8002001405586b508720474359864b1f86189c306801706b6000400286b50c1a00440558439023a3f0c009800f00660054052816510521094136856101521c3c38a87b30e9a002c761808b06bd002e0028013014a000405586b5087204747d39051001a07d4359864b079a003c28d81e7026602dc0058a9e802f004c0088001000a02ac35a8439023a1acc3258fc3079a183408f8fdb0b3249741218ed116963c22009c0130002001435a80170a3207b2009c0130002001405586b5087204747e18023003309b44144017800a008c6f884350002005c7ed80670a42061200bc005004637c421a83cd0032005c6334019800a000435a860d000a000405586b5087204748288fc3004637c421a83cd002a323463b83e3013e381a00bc005079a008c6f884351fcd004e000800501561ad421c811d0d66192c8288fa71f86003c0118df1086a0f3400a800d1c060044708851b0c1a07b42c78ab50ac202dc099807f03ce007c705874908860dba008c00500024b6435a400d82ea403c0a280551fe1002e09e8abc800b004c006800503ea0cf4000801106ee0dec00582ff002e00641e18a9f0ef62af200cc00d00460064709800d000a0044011801900020ddc1b2800b0d5e195402280170ca60bfc1bd80130d3e0f0c7d487fd0eee494c914927b048609d470a80ad0bae1f1c080860b0d8202640b34019802e0004006800b0d5e1954002800f0d3e00cc45085db2482337a00bc00d001e008c6f8801503f6000434f88a11d9d002e0068011001e042400a80ab00020d941bd83770046004c34f868f0d16047400c846508ce00dc0058df103f6081400b80b902b6052c25d807b03ee043c0be816f020a15cc037401795762b7c3718ad0801700440558001023a119c1bd801307862aec1e1800d0022004c0558001023a00dc3458019001e00541bd83770046002c00b814b096612ec518810f1bc21f6c740401780021a7c030809d016a007a005c00d002202ac000811d08ce1194009868b00321a34347810906ca0dec10f804f03f2031c06e800b02de42ac0c440118026003400080170cae1abc345801d00ae004200ec001000a007400680170cae1abc347868d00460de416183610552087c05581b708ce2a2c0be92b3009605bc08282248033119423386c0802f001400e91450002005c00c802f1fb5006600c8013004a004c00680010156047417f804708d2014c00b8005003a0874454858302b6461a00bc019001a02ac002801d043a004c00081f5067a005c013811d05fe0f0c0508b8a804f0424000841d08ca119c015819526e6080c19080d1049e48d200bc019001a008c08480ab000a00748a2801300ba000410f88a90d1621c436981270da2005c012c4670855005e8a28127043a009400b831f004e3d9427d81230195005e00b818a804f405c013837d001603643b040278052066426f8122804b08748a2822f04624c6c0d38029026e0df200cc00f004637c400680010d3e00540fd8205004a02ac002801d043a004c00080310d160474013803700b20062018c005003a4514006800105fe009c367802f831e44aa013c00f000a007410e8013008e11a42c1802702b602e200ec00d0002194c357868b0d1a1a3c0098087036d004e006805d0002087c454800506e60db41b8835d01560424009801d005e194c07c841d08ca119c0b79373068200fc2c58feb03b500be8a2821d0efe032a00ec00106e20db400680050d1647ac1194013821202ac000837106da003402e821f115200143ae80710632087432980f90d5e1a2c015400d800200341b6800504ce004c15e914500c5004e2a78004801b4b6405780050a9e099c04b823b158e16ac30680010d561ab4009835b097a130c2f78109087219a483f84b701ca06640be8015001a37c499a8e028027050c049400d800a099c04b854f158e16ac306911d0872003c08480150476000435680af03ea0d6c33484bd098612dc83f85ef01ca11f40be81992056090c2c28741001a3a4475c8f151ad200d473a400d91e62ad438783c30f663b440dd8ec2800b000400280150212008c00680130c1205942d486ab0d5a0ed40e680c501ba00741bb837b0ad6073486781f922c6003c319847308f600bc03a805a803b00740068005002618242d481cd00021ab4414857d00bd0076002800d00260ed406e86090b5205948b1843900021ab4355810906e224cc7b8818d01d614fc80e84770995004e00680050026008c000860b04de00441b98a8a8023000407880470c9601b42328084801b001400a8001001a00449988871002f17dc2f8858e802300343548000801b0044335801300460424002800f01e20004006860902ca023403b8079003a44ac16f801701d6066200ec6090b5207643568165021215ac092400d8022004c0118015000a003c000933110e2182c00e91eb001a44ac014875f08ca05742f9858e80530d9c0968198803b0014305800110e200549544011800a182c00080111152) (ReplayFast.packedGroup 5 0x1f6a00fc00306a500760018ab2800300046c0401980023bc200ac0011e7d001e84b87130f5a1c1c019840d068a0144820819f0f21000e000800300160ecc21a80070032005403d8143029600ec25381bf1e7e04240558439003a1ab4116401d858604dc98740158002008c70b80011e560004001800f002a3c6c20680071e7e002c21a80190586183400e805080330004003800b086a000c0078015003e006478d85551e55007e00080231c2e000401d8f3b02961264253814302123cfc7788439224a1c3c3c6860d15e6047c107851900d212dc7a0803d24c2233c0248ea0800f000400584350006003c00a80191cde1c5c3fd8007003e00840ad856f1e363bc48668f40804300040038f2a803f003c737871700aa0b0c0268009023e006e0008f2a801300047a04007800200540078007081a3c6a003c0010006003c00c8e6f0e261c1c00584350766001c03290211bba0a4c77880331cde1c5c37b801a800f000c00780191cde1c5c37b87750066002c21a83b30012001c13a8299004e006e02a82c30b4622840d482628013000400c8003001610d400781d702f248647958ef11d4206fc0a540078002001c001800f003239bc389870700160eec1e0843501d20024149809103ba11a45d78ac106ea0dec1b18c291956312c34280208013003c73787170eea0a6454b802700aa06a2003c0010006003c00c8e6f0e261c1c019800b086a0eec1d98025003e023c048800703ae002401b84331e76029c00080e917662b0c1ba81910036056c74c4009801e007c00c8e6f0e261c1c019808f00121c5c37b9288803f002c21a8003001e007c013c00101c10096000800f003201946ee8ef10016000c00780191cde1c4c3839021086a007e161801d84860ecc0e4800100160eec00180e9076630ac0638037113e2c5c0b18cb503a2075426192a0803707246158585196a000444f40038006006601180178002385a001c0010022002c0018f3b00270004741803b002d000e00080110016004c79f8e831b0236140c180191e82000c2ce813920de028c795401980023a0c08f8017801e41bc79540138002004c008800b086a04247418d87030626ec3878f6121b23a8400c84d100363d04304822b002e01ca00dc3d520e2000a00cc0010022002c7418183086a05947a08003002e099c3068a8a8027003c008800b002610d200bc00111e61c4c39587071d06005c7784013800205d447987130e561c1c0098e83002f04e400d85e307c64862009c0010026099c7784013800202940cc80491d063bc4306848b0d5a361c83780931e55004600080151e3500360008f3a8017000476940059e16)) (q (ReplayFast.packedGroup 2 0x672000c0230016004420680150886019400080171cde41bc8b2870f0e261bcc32287b30f5a14cc10c8094802b00440118017004200e400a860d25b20034221909700a21c3c38982430f661eb428b90270059008600a801b0c1a047c0f6814b001212dc13e802100324db4121819a8043091c7c940038006) (ReplayFast.packedGroup 1 0xf0046000400d8017023e000c004400180220054000840d00161c340118039002e00640068013000e0ac41618005025e007c193801d02a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27075 : (runProg 6 (evenMask 217) (s27075,get4 s27075 0) p27075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h46 h52 h56 h72 h80 h85 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u22 22),Z4910,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1791,Z5541,Z1791,Z1791⟩,⟨Z2856,(R (R Z6986 u46 46) u110 110),Z2856,Z2856⟩⟩,⟨⟨Z139,Z4170,Z139,Z139⟩,⟨(R u24 Z1158 24),(R Z5091 u22 22),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2126,Z5730,Z2126,Z2126⟩,⟨Z3105,(R (R Z7281 u46 46) u110 110),Z3105,Z3105⟩⟩,⟨⟨Z497,Z4392,Z497,Z497⟩,⟨(R u27 Z1397 27),(R Z5221 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2416,(R Z6026 u128 128),Z2416,Z2416⟩,⟨Z3341,(R (R Z7699 u46 46) u110 110),Z3341,Z3341⟩⟩,⟨⟨Z679,(R (R Z4576 u56 56) u100 100),Z679,Z679⟩,⟨Z1549,(R Z5425 u22 22),Z1549,Z1549⟩,⟨(R u116 Z2678 116),(R (R (R Z6669 u46 46) u110 110) u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,(R Z4963 u22 22),Z933,Z933⟩,⟨(R u101 Z1893 101),Z5601,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2934 121),Z7057,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4232,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5125,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2194 u44 44),Z5752,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3160,(R (R (R Z7387 u46 46) u110 110) u128 128),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z541 91),Z4444,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1429 91),Z5297,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6145 u46 46) u110 110),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3386,Z7766,Z3386,Z3386⟩⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨(R u91 Z1584 91),(R Z5453 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2708 37),Z6743,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4076,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z5008 u56 56),Z985,Z985⟩,⟨(R u101 Z1941 101),(R Z5653 u100 100),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2952 57),(R (R Z7158 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z326 u5 5),Z4286,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1347,(R Z5150 u100 100),Z1347,Z1347⟩,⟨(R u108 Z2265 108),Z5800,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3221,(R (R Z7452 u80 80) u128 128),Z3221,Z3221⟩⟩,⟨⟨(R Z588 u44 44),(R Z4500 u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,(R Z5326 u22 22),Z1503,Z1503⟩,⟨(R u116 Z2570 116),Z6250,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3456,(R (R (R Z7842 u46 46) u110 110) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z771 u80 80),Z4664,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u24 Z1623 24),(R Z5479 u22 22),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2780,Z6839,Z2780,Z2780⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4130 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5058 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z2000 101),Z5706,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7205,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4336 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1380 91),Z5190,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),(R Z5869 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3271,Z7528,Z3271,Z3271⟩⟩,⟨⟨(R Z642 u5 5),Z4534,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1533,Z5371,Z1533,Z1533⟩,⟨Z2594,Z6498,Z2594,Z2594⟩,Z3514⟩,⟨⟨(R Z799 u8 8),(R Z4710 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1712,(R Z5506 u22 22),Z1712,Z1712⟩,⟨Z2824,(R (R Z6911 u46 46) u110 110),Z2824,Z2824⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z914,Z4926,Z914,Z914⟩,⟨(R Z1815 u100 100),(R Z5562 u56 56),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u104 Z2888 104),(R Z7000 u128 128),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z161,Z4178,Z161,Z161⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5096 u22 22),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2141 u44 44),Z5736,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z3118 57),(R (R Z7306 u80 80) u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z504,(R Z4408 u56 56),Z504,Z504⟩,⟨(R u27 Z1401 27),Z5255,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,Z6058,Z2424,Z2424⟩,⟨Z3355,(R (R Z7721 u46 46) u110 110),Z3355,Z3355⟩⟩,⟨⟨Z688,(R Z4586 u100 100),Z688,Z688⟩,⟨Z1553,(R Z5431 u22 22),Z1553,Z1553⟩,⟨(R u116 Z2686 116),Z6702,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z4968,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1897 101),(R Z5610 u100 100),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2940 121),(R Z7072 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4248,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5131,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),(R Z5771 u100 100),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z3183 u46 46),(R Z7402 u80 80),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u91 Z554 91),Z4458,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1455 21),Z5311,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2519 121),Z6158,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3413,(R (R Z7785 u46 46) u110 110),Z3413,Z3413⟩⟩,⟨⟨Z732,(R Z4634 u56 56),Z732,Z732⟩,⟨(R u91 Z1591 91),(R Z5462 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),(R (R Z6758 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1006 24),(R (R Z5017 u56 56) u100 100),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1972 37),Z5662,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2956 57),(R Z7171 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4300 u56 56),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1353,Z5165,Z1353,Z1353⟩,⟨(R u108 Z2272 108),(R Z5819 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3251,(R Z7459 u80 80),Z3251,Z3251⟩⟩,⟨⟨(R u108 Z600 108),Z4510,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1510,Z5337,Z1510,Z1510⟩,⟨Z2577,(R (R (R Z6325 u46 46) u80 80) u110 110),Z2577,Z2577⟩,Z3469⟩,⟨⟨(R Z775 u80 80),Z4672,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5487 u22 22),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2792,Z6851,Z2792,Z2792⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,Z5065,Z1140,Z1140⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z5711 u100 100),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7212,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z459,(R Z4348 u22 22),Z459,Z459⟩,⟨(R u91 Z1384 91),Z5197,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,Z5954,Z2388,Z2388⟩,⟨Z3280,(R Z7538 u128 128),Z3280,Z3280⟩⟩,⟨⟨Z660,(R Z4540 u56 56),Z660,Z660⟩,⟨Z1537,(R Z5399 u56 56),Z1537,Z1537⟩,⟨(R Z2619 u52 52),(R (R Z6545 u46 46) u110 110),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3521⟩,⟨⟨Z830,(R Z4718 u56 56),Z830,Z830⟩,⟨(R Z1737 u38 38),Z5510,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2836,Z6927,Z2836,Z2836⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R Z4952 u22 22),Z921,Z921⟩,⟨(R u37 Z1879 37),Z5579,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2923 57),(R (R Z7022 u46 46) u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z166 u8 8),Z4186,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1199 u88 88),(R Z5101 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2157 108),Z5742,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3138 121),(R (R Z7356 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z509,Z4416,Z509,Z509⟩,⟨(R u91 Z1421 91),(R Z5264 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2431,(R (R Z6080 u46 46) u110 110),Z2431,Z2431⟩,⟨Z3373,Z7739,Z3373,Z3373⟩⟩,⟨⟨Z703,Z4596,Z703,Z703⟩,⟨(R u27 Z1560 27),(R Z5440 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2695 116),(R (R Z6725 u46 46) u110 110),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u91 Z967 91),Z4980,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),Z5635,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2944 121),Z7090,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4260,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1307,Z5136,Z1307,Z1307⟩,⟨(R u108 Z2250 108),(R (R Z5779 u56 56) u100 100),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3206 u128 128),(R Z7409 u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z560,Z4468,Z560,Z560⟩,⟨Z1489,(R Z5318 u22 22),Z1489,Z1489⟩,⟨Z2541,(R Z6174 u80 80),Z2541,Z2541⟩,⟨Z3432,(R Z7790 u128 128),Z3432,Z3432⟩⟩,⟨⟨Z749,Z4644,Z749,Z749⟩,⟨(R u91 Z1598 91),(R (R Z5467 u22 22) u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2740 101),(R Z6783 u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4108 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z5040,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5684,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2976 121),(R (R Z7182 u46 46) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4308,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1357,(R Z5174 u56 56),Z1357,Z1357⟩,⟨Z2276,(R Z5847 u56 56),Z2276,Z2276⟩,⟨(R Z3259 u128 128),(R (R (R Z7477 u46 46) u80 80) u110 110),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u108 Z611 108),Z4518,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1519,Z5341,Z1519,Z1519⟩,⟨(R u116 Z2581 116),(R Z6342 u80 80),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3489⟩,⟨⟨Z783,Z4688,Z783,Z783⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5493 u22 22),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2799,(R (R Z6872 u46 46) u110 110),Z2799,Z2799⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4152 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5073 u22 22),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),(R Z5715 u100 100),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3052,(R (R Z7242 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z475,(R Z4364 u22 22),Z475,Z475⟩,⟨(R u91 Z1389 91),(R Z5211 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2398,Z5990,Z2398,Z2398⟩,⟨Z3319,(R (R (R Z7556 u46 46) u110 110) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z669,Z4548,Z669,Z669⟩,⟨Z1541,(R Z5412 u56 56),Z1541,Z1541⟩,⟨(R u116 Z2627 116),(R (R Z6578 u46 46) u110 110),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3546⟩,⟨⟨(R u65 Z872 65),Z4726,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1762 u100 100),(R Z5528 u56 56),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2841,(R (R (R Z6940 u46 46) u80 80) u110 110),Z2841,Z2841⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R Z4958 u22 22),Z929,Z929⟩,⟨(R u101 Z1889 101),Z5591,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2930 121),Z7029,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 Z178 72),Z4212,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5108,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2170,(R Z5748 u56 56),Z2170,Z2170⟩,⟨(R u121 Z3149 121),(R Z7369 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4426,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),(R Z5276 u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,(R Z6098 u128 128),Z2435,Z2435⟩,⟨Z3380,(R (R Z7757 u46 46) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4608 u56 56),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u27 Z1570 27),(R Z5445 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6734,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3891,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z977 91),Z5000,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5649 u56 56),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 Z2948 57),Z7132,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4272,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1330,Z5142,Z1330,Z1330⟩,⟨(R u108 Z2256 108),(R (R Z5785 u56 56) u100 100),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R (R Z7447 u46 46) u80 80) u110 110),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z576,Z4480,Z576,Z576⟩,⟨(R Z1498 u85 85),(R Z5322 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2562 u52 52),(R (R Z6210 u46 46) u110 110),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3441,(R (R Z7835 u46 46) u110 110),Z3441,Z3441⟩⟩,⟨⟨Z765,Z4656,Z765,Z765⟩,⟨(R u24 Z1615 24),(R (R Z5472 u22 22) u100 100),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6797,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4118,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1035 116),(R Z5053 u56 56),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1996 101),(R Z5702 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2980 121),(R Z7193 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4318 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1374 27),(R Z5183 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2299 u46 46),Z5851,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3265,(R Z7486 u80 80),Z3265,Z3265⟩⟩,⟨⟨Z628,Z4526,Z628,Z628⟩,⟨Z1528,(R Z5363 u100 100),Z1528,Z1528⟩,⟨Z2585,Z6390,Z2585,Z2585⟩,Z3496⟩,⟨⟨Z790,Z4700,Z790,Z790⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5499 u22 22) u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2803,(R Z6900 u128 128),Z2803,Z2803⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5084 u56 56),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u121 Z2106 121),Z5723,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7260,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z485,Z4376,Z485,Z485⟩,⟨(R u91 Z1393 91),(R Z5215 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,(R (R Z6007 u46 46) u110 110),Z2406,Z2406⟩,⟨Z3327,Z7564,Z3327,Z3327⟩⟩,⟨⟨Z673,(R Z4560 u100 100),Z673,Z673⟩,⟨Z1545,Z5416,Z1545,Z1545⟩,⟨Z2646,(R (R Z6654 u46 46) u110 110),Z2646,Z2646⟩,Z3563⟩,⟨⟨Z898,Z4904,Z898,Z898⟩,⟨Z1775,Z5535,Z1775,Z1775⟩,⟨Z2852,(R (R Z6945 u80 80) u128 128),Z2852,Z2852⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z908 u22 22),Z4914,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1812 u100 100),(R Z5544 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2857,(R (R Z6995 u46 46) u110 110),Z2857,Z2857⟩⟩,⟨⟨Z141,Z4172,Z141,Z141⟩,⟨(R u21 Z1164 21),(R (R Z5092 u22 22) u100 100),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2137,Z5732,Z2137,Z2137⟩,⟨(R u57 Z3106 57),(R (R (R Z7282 u46 46) u110 110) u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z498,Z4394,Z498,Z498⟩,⟨(R u27 Z1398 27),(R Z5231 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,Z6030,Z2418,Z2418⟩,⟨Z3351,Z7703,Z3351,Z3351⟩⟩,⟨⟨Z682,(R Z4578 u100 100),Z682,Z682⟩,⟨Z1550,(R (R Z5427 u22 22) u56 56),Z1550,Z1550⟩,⟨(R u116 Z2680 116),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R Z4964 u22 22),Z934,Z934⟩,⟨(R u101 Z1894 101),(R Z5604 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2935 121),Z7058,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4238 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5127,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2195 u44 44),(R Z5760 u100 100),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3169,Z7390,Z3169,Z3169⟩⟩,⟨⟨(R u91 Z544 91),Z4448,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),(R Z5308 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2488,(R (R Z6146 u46 46) u110 110),Z2488,Z2488⟩,⟨Z3388,(R Z7767 u128 128),Z3388,Z3388⟩⟩,⟨⟨Z726,Z4622,Z726,Z726⟩,⟨(R u91 Z1585 91),(R Z5457 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6747 u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4078,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z5010,Z989,Z989⟩,⟨(R u37 Z1969 37),Z5656,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2953 57),(R (R Z7160 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z331 72),Z4288,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1350,(R (R Z5153 u56 56) u100 100),Z1350,Z1350⟩,⟨(R u108 Z2268 108),Z5801,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3233,(R (R (R Z7455 u46 46) u80 80) u110 110),Z3233,Z3233⟩⟩,⟨⟨(R Z589 u44 44),Z4502,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,Z5327,Z1504,Z1504⟩,⟨(R u116 Z2571 116),(R (R Z6270 u46 46) u110 110),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3460⟩,⟨⟨(R Z772 u80 80),Z4666,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 Z1626 24),(R Z5480 u22 22),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2784,(R (R Z6842 u46 46) u110 110),Z2784,Z2784⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4132 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5060,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z5708 u100 100),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7206,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4342 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),Z5191,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R Z5870 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3274,Z7529,Z3274,Z3274⟩⟩,⟨⟨(R Z643 u5 5),Z4536,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1534,Z5372,Z1534,Z1534⟩,⟨Z2606,(R (R Z6510 u46 46) u110 110),Z2606,Z2606⟩,Z3515⟩,⟨⟨(R Z801 u8 8),(R Z4712 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1726,(R Z5507 u22 22),Z1726,Z1726⟩,⟨(R Z2829 u56 56),Z6912,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,(R Z4927 u100 100),Z916,Z916⟩,⟨Z1817,(R Z5568 u56 56),Z1817,Z1817⟩,⟨(R u116 (R u104 Z2891 104) 116),(R (R Z7003 u46 46) u110 110),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R Z162 u8 8),Z4180,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z5098 u22 22) u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5737,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z3132 121),Z7310,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z506,Z4410,Z506,Z506⟩,⟨(R u27 Z1402 27),Z5256,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,Z6062,Z2427,Z2427⟩,⟨Z3357,(R (R (R Z7722 u46 46) u110 110) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z694 u46 46),(R Z4587 u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u27 Z1554 27),(R Z5432 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2688 116),Z6704,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z4972,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),(R (R Z5613 u56 56) u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2941 121),(R (R (R Z7076 u46 46) u80 80) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4250,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5133,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),(R Z5772 u100 100),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3193,(R (R (R Z7405 u46 46) u80 80) u110 110),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z555 91),Z4460,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1470,(R Z5314 u22 22),Z1470,Z1470⟩,⟨(R u121 Z2525 121),Z6162,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3415,(R (R (R Z7786 u46 46) u110 110) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z733,(R Z4636 u56 56),Z733,Z733⟩,⟨(R u91 Z1592 91),(R Z5463 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),(R (R Z6773 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1013 u52 52),(R Z5020 u100 100),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1973 37),(R Z5665 u100 100),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2973 121),(R Z7172 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z352,Z4302,Z352,Z352⟩,⟨Z1354,Z5167,Z1354,Z1354⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5829,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3252,(R (R Z7460 u80 80) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z605,Z4512,Z605,Z605⟩,⟨Z1512,Z5338,Z1512,Z1512⟩,⟨(R u116 Z2578 116),(R (R (R Z6326 u46 46) u80 80) u110 110),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3470⟩,⟨⟨Z778,Z4676,Z778,Z778⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5488 u22 22),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2794,(R Z6855 u128 128),Z2794,Z2794⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4146,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1141,Z5066,Z1141,Z1141⟩,⟨(R u104 (R Z2058 u100 100) 104),(R Z5712 u100 100),(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7213,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z460,(R (R Z4356 u22 22) u56 56),Z460,Z460⟩,⟨(R u91 Z1385 91),(R Z5204 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,Z5958,Z2389,Z2389⟩,⟨Z3283,(R (R Z7552 u46 46) u110 110),Z3283,Z3283⟩⟩,⟨⟨Z665,Z4542,Z665,Z665⟩,⟨Z1538,Z5400,Z1538,Z1538⟩,⟨(R u116 Z2621 116),(R (R Z6546 u46 46) u110 110),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3524⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4720 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1759 u100 100),Z5518,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2837,(R Z6932 u80 80),Z2837,Z2837⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R Z4953 u22 22),Z924,Z924⟩,⟨(R u37 Z1880 37),(R Z5582 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2924 57),(R (R Z7024 u46 46) u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z167 u8 8),Z4188,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1206 24),Z5103,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2158 108),Z5745,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3142 121),Z7357,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z510,Z4418,Z510,Z510⟩,⟨(R u91 Z1422 91),Z5266,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2432,Z6082,Z2432,Z2432⟩,⟨Z3375,(R Z7740 u128 128),Z3375,Z3375⟩⟩,⟨⟨Z705,Z4600,Z705,Z705⟩,⟨(R u27 Z1564 27),(R Z5441 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6730 u128 128),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z970 91),Z4995,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1903 101),Z5636,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2945 121),Z7093,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u72 Z289 72),Z4264,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1324,(R Z5138 u100 100),Z1324,Z1324⟩,⟨(R u108 Z2252 108),(R Z5782 u100 100),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7434 u80 80),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨(R Z1494 u85 85),(R Z5319 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2547,Z6194,Z2547,Z2547⟩,⟨Z3433,(R Z7795 u128 128),Z3433,Z3433⟩⟩,⟨⟨Z761,Z4646,Z761,Z761⟩,⟨Z1606,(R (R (R Z5469 u22 22) u56 56) u100 100),Z1606,Z1606⟩,⟨(R Z2748 u85 85),(R (R (R Z6787 u46 46) u80 80) u110 110),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4110,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,Z5041,Z1029,Z1029⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5690,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2977 121),Z7183,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4312,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1358,Z5175,Z1358,Z1358⟩,⟨(R u37 Z2287 37),(R Z5848 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3260 u128 128),(R (R (R (R Z7478 u46 46) u80 80) u110 110) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4520,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1521 u22 22),Z5350,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u116 Z2582 116),Z6362,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3491⟩,⟨⟨Z784,Z4692,Z784,Z784⟩,⟨Z1659,(R Z5496 u22 22),Z1659,Z1659⟩,⟨Z2800,(R (R (R Z6873 u46 46) u110 110) u128 128),Z2800,Z2800⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z5074,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2096 121),(R Z5716 u100 100),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7243,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z478,(R Z4366 u22 22),Z478,Z478⟩,⟨(R u91 Z1390 91),(R (R Z5212 u22 22) u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2399,Z5993,Z2399,Z2399⟩,⟨Z3322,Z7558,Z3322,Z3322⟩⟩,⟨⟨Z670,Z4550,Z670,Z670⟩,⟨Z1542,(R Z5413 u56 56),Z1542,Z1542⟩,⟨(R u116 Z2630 116),Z6590,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3547⟩,⟨⟨(R Z878 u85 85),Z4728,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1765,Z5529,Z1765,Z1765⟩,⟨Z2843,(R Z6941 u80 80),Z2843,Z2843⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R Z4959 u22 22),Z930,Z930⟩,⟨(R u101 Z1890 101),Z5595,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2931 121),(R Z7036 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z184 72),Z4220,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z5111 u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2188,(R Z5749 u56 56),Z2188,Z2188⟩,⟨(R u121 Z3150 121),(R (R Z7383 u46 46) u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4428,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),(R Z5294 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2445,Z6114,Z2445,Z2445⟩,⟨Z3382,(R (R (R Z7758 u46 46) u110 110) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4610,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u27 Z1571 27),(R Z5448 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2700,Z6737,Z2700,Z2700⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4052,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z979 91),(R Z5002 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5650,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2949 57),Z7135,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4276 u100 100),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1331,(R Z5144 u56 56),Z1331,Z1331⟩,⟨(R u108 Z2259 108),(R Z5786 u100 100),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3211,(R Z7448 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z577,Z4488,Z577,Z577⟩,⟨(R Z1499 u85 85),(R (R Z5323 u22 22) u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2563 u52 52),(R (R Z6211 u46 46) u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3443,(R (R (R Z7836 u46 46) u110 110) u128 128),Z3443,Z3443⟩⟩,⟨⟨Z766,(R Z4658 u56 56),Z766,Z766⟩,⟨(R u24 Z1620 24),(R Z5473 u22 22),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6800 u46 46) u110 110),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3652⟩⟩,⟨⟨⟨Z87,Z4120,Z87,Z87⟩,⟨(R Z1036 u88 88),Z5054,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1997 101),(R Z5703 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2981 121),(R (R (R Z7196 u46 46) u80 80) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4326 u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1377 27),(R Z5187 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),Z5852,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3267,(R (R Z7516 u46 46) u110 110),Z3267,Z3267⟩⟩,⟨⟨Z630,Z4528,Z630,Z630⟩,⟨Z1529,Z5366,Z1529,Z1529⟩,⟨Z2586,Z6394,Z2586,Z2586⟩,Z3508⟩,⟨⟨Z793,Z4704,Z793,Z793⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5503 u22 22) u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2804,(R Z6902 u80 80),Z2804,Z2804⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5088 u22 22),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u121 Z2109 121),Z5724,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7264 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z486,Z4378,Z486,Z486⟩,⟨Z1394,(R Z5216 u22 22),Z1394,Z1394⟩,⟨Z2411,(R (R Z6008 u46 46) u110 110),Z2411,Z2411⟩,⟨Z3331,(R Z7566 u128 128),Z3331,Z3331⟩⟩,⟨⟨Z674,(R Z4564 u100 100),Z674,Z674⟩,⟨Z1546,Z5417,Z1546,Z1546⟩,⟨(R u116 Z2674 116),(R (R Z6656 u46 46) u110 110),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3564⟩,⟨⟨Z903,(R Z4906 u22 22),Z903,Z903⟩,⟨Z1787,Z5537,Z1787,Z1787⟩,⟨Z2853,(R (R Z6953 u46 46) u110 110),Z2853,Z2853⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z909 u22 22),(R Z4917 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1813 u100 100),(R (R Z5547 u56 56) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2858,Z6996,Z2858,Z2858⟩⟩,⟨⟨Z149,(R Z4174 u56 56),Z149,Z149⟩,⟨Z1193,(R Z5093 u22 22),Z1193,Z1193⟩,⟨(R (R Z2139 u44 44) u46 46),(R Z5734 u56 56),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z3112 57),(R Z7286 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z499,Z4396,Z499,Z499⟩,⟨(R u27 Z1399 27),Z5235,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2420,(R Z6042 u80 80),Z2420,Z2420⟩,⟨Z3352,(R (R Z7718 u46 46) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z683,(R Z4580 u100 100),Z683,Z683⟩,⟨Z1551,(R Z5428 u22 22),Z1551,Z1551⟩,⟨(R u116 Z2682 116),(R (R (R Z6671 u46 46) u110 110) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z4965 u22 22),Z935,Z935⟩,⟨(R u101 Z1895 101),Z5605,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2938 121),(R (R Z7062 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z247,(R Z4240 u56 56),Z247,Z247⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5128 u100 100),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2197 108),(R Z5767 u100 100),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3173,Z7395,Z3173,Z3173⟩⟩,⟨⟨(R u91 Z546 91),(R Z4454 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1446,(R Z5309 u56 56),Z1446,Z1446⟩,⟨(R u57 Z2490 57),(R (R Z6147 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3390,(R (R Z7782 u46 46) u110 110),Z3390,Z3390⟩⟩,⟨⟨Z728,Z4624,Z728,Z728⟩,⟨(R u91 Z1586 91),(R (R Z5460 u22 22) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2714 37),Z6754,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z995 24),Z5011,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1970 37),(R Z5659 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2954 57),(R (R Z7161 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u72 Z332 72),Z4292,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1351,(R Z5156 u100 100),Z1351,Z1351⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5812 u56 56),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3234,(R Z7456 u80 80),Z3234,Z3234⟩⟩,⟨⟨(R Z590 u44 44),Z4504,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1506,Z5329,Z1506,Z1506⟩,⟨Z2573,(R Z6310 u80 80),Z2573,Z2573⟩,Z3462⟩,⟨⟨(R Z773 u80 80),Z4668,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1629,(R Z5481 u22 22),Z1629,Z1629⟩,⟨Z2788,Z6845,Z2788,Z2788⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,Z5061,Z1138,Z1138⟩,⟨(R u104 (R u72 Z2052 72) 104),(R Z5709 u100 100),(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7209 u46 46) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4344 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1382 91),Z5192,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2325 u110 110),(R Z5871 u56 56),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3276,(R (R Z7533 u46 46) u110 110),Z3276,Z3276⟩⟩,⟨⟨(R Z644 u5 5),(R Z4538 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1535,(R (R Z5378 u56 56) u100 100),Z1535,Z1535⟩,⟨(R Z2616 u52 52),Z6526,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3517⟩,⟨⟨(R Z802 u8 8),(R Z4714 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1734 u38 38),(R Z5508 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2830 u56 56),Z6922,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z918,Z4930,Z918,Z918⟩,⟨Z1822,Z5569,Z1822,Z1822⟩,⟨(R u116 (R u104 Z2897 104) 116),Z7007,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R Z163 u8 8),Z4182,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5099 u22 22),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2145 108),(R Z5739 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3136 121),(R (R Z7314 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z507,Z4412,Z507,Z507⟩,⟨(R u27 Z1403 27),(R Z5258 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,Z6066,Z2429,Z2429⟩,⟨Z3359,(R (R Z7735 u46 46) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R Z695 u46 46),(R Z4588 u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u27 Z1558 27),(R (R Z5433 u22 22) u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2691 116),(R Z6706 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z4978,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),(R Z5616 u100 100),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2942 121),Z7084,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4254 u22 22),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5134 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2205 108),(R Z5773 u100 100),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3202,(R Z7406 u80 80),Z3202,Z3202⟩⟩,⟨⟨(R u91 Z557 91),Z4464,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1476,(R Z5315 u22 22),Z1476,Z1476⟩,⟨(R u121 Z2529 121),(R Z6166 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3417,Z7788,Z3417,Z3417⟩⟩,⟨⟨Z739,Z4638,Z739,Z739⟩,⟨(R u91 Z1596 91),(R (R Z5465 u22 22) u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),Z6774,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R Z5038 u56 56),Z1018,Z1018⟩,⟨(R u37 Z1974 37),(R (R Z5668 u56 56) u100 100),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2974 121),Z7174,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z380 72),Z4304,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1355,(R Z5168 u56 56),Z1355,Z1355⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5834 u56 56),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3257,(R (R (R Z7474 u46 46) u80 80) u110 110),Z3257,Z3257⟩⟩,⟨⟨(R u108 Z606 108),(R Z4514 u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1513,Z5339,Z1513,Z1513⟩,⟨(R u116 Z2579 116),(R (R (R Z6327 u46 46) u80 80) u110 110),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3472⟩,⟨⟨Z780,(R Z4680 u56 56),Z780,Z780⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5490 u22 22) u56 56),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2795,(R (R Z6869 u46 46) u110 110),Z2795,Z2795⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5069 u56 56),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),(R (R Z5713 u56 56) u100 100),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7238,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z471,(R Z4358 u22 22),Z471,Z471⟩,⟨(R u91 Z1387 91),(R Z5209 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,Z5974,Z2392,Z2392⟩,⟨(R Z3288 u56 56),(R (R Z7554 u46 46) u110 110),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z666,Z4544,Z666,Z666⟩,⟨Z1539,Z5401,Z1539,Z1539⟩,⟨(R u116 Z2623 116),Z6562,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3525⟩,⟨⟨(R u65 Z859 65),Z4722,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1760 u100 100),Z5519,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2839,(R Z6935 u80 80),Z2839,Z2839⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R Z4954 u22 22),Z927,Z927⟩,⟨(R u37 Z1885 37),Z5584,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2925 57),(R (R Z7025 u46 46) u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u72 Z172 72),Z4192,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5104,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u108 Z2159 108),Z5746,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3143 121),(R (R Z7364 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z511,Z4420,Z511,Z511⟩,⟨(R u91 Z1423 91),(R Z5270 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2433,Z6090,Z2433,Z2433⟩,⟨Z3376,(R (R Z7754 u46 46) u110 110),Z3376,Z3376⟩⟩,⟨⟨Z714,Z4604,Z714,Z714⟩,⟨(R u27 Z1565 27),(R Z5442 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6732,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z971 91),Z4997,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1904 101),Z5637,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2946,(R (R Z7122 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z298,Z4268,Z298,Z298⟩,⟨Z1328,Z5139,Z1328,Z1328⟩,⟨(R u108 Z2253 108),(R (R Z5783 u56 56) u100 100),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R (R Z7438 u46 46) u80 80) u110 110),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z566,Z4472,Z566,Z566⟩,⟨(R Z1495 u85 85),(R Z5320 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2558,Z6198,Z2558,Z2558⟩,⟨Z3434,(R Z7796 u128 128),Z3434,Z3434⟩⟩,⟨⟨Z763,Z4648,Z763,Z763⟩,⟨(R u24 Z1608 24),(R (R Z5470 u22 22) u100 100),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2753,(R Z6788 u80 80),Z2753,Z2753⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4112,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1030 116),(R Z5051 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5691,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2978 121),(R Z7188 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4314 u22 22),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1365 27),Z5176,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2290 37),(R Z5849 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3262 u128 128),(R Z7480 u80 80),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z618,Z4522,Z618,Z618⟩,⟨(R Z1524 u22 22),Z5352,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u116 Z2583 116),Z6366,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3493⟩,⟨⟨Z787,(R Z4696 u56 56),Z787,Z787⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5497 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2801,(R Z6882 u128 128),Z2801,Z2801⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5076,Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z5718,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3074 u52 52),(R (R Z7251 u46 46) u110 110),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z480,(R Z4368 u22 22),Z480,Z480⟩,⟨(R u91 Z1391 91),(R Z5213 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,(R (R Z6005 u46 46) u110 110),Z2401,Z2401⟩,⟨Z3325,Z7559,Z3325,Z3325⟩⟩,⟨⟨Z671,Z4552,Z671,Z671⟩,⟨Z1543,(R Z5414 u56 56),Z1543,Z1543⟩,⟨Z2632,Z6594,Z2632,Z2632⟩,Z3550⟩,⟨⟨Z883,Z4730,Z883,Z883⟩,⟨Z1771,Z5530,Z1771,Z1771⟩,⟨Z2847,(R Z6943 u80 80),Z2847,Z2847⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z4960 u22 22),Z931,Z931⟩,⟨(R u101 Z1891 101),Z5596,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2932 121),(R (R Z7047 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z191 u100 100),Z4222,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5115,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R Z2191 u44 44),Z5750,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3155,(R (R Z7385 u46 46) u110 110),Z3155,Z3155⟩⟩,⟨⟨(R u27 Z531 27),(R Z4432 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),Z5295,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2457 u40 40) u44 44) u46 46),Z6126,(R (R (R Z2457 u40 40) u44 44) u46 46),(R (R (R Z2457 u40 40) u44 44) u46 46)⟩,⟨Z3384,Z7760,Z3384,Z3384⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4612,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u27 Z1572 27),(R Z5451 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2703 37),Z6739,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4060,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z5003,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1937 101),Z5651,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2950 57),(R (R Z7139 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4280,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1344,Z5145,Z1344,Z1344⟩,⟨(R u108 Z2261 108),(R Z5787 u100 100),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3219,(R Z7450 u80 80),Z3219,Z3219⟩⟩,⟨⟨Z582,Z4492,Z582,Z582⟩,⟨Z1500,(R Z5324 u22 22),Z1500,Z1500⟩,⟨(R Z2565 u52 52),(R (R Z6212 u46 46) u110 110),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3445,(R (R Z7840 u46 46) u110 110),Z3445,Z3445⟩⟩,⟨⟨Z768,(R Z4660 u56 56),Z768,Z768⟩,⟨(R u24 Z1621 24),(R Z5475 u22 22),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6805 u128 128),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3658⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,⟨(R u21 Z1057 21),Z5055,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1998 101),(R Z5704 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2982 121),(R Z7197 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4328 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1378 91),(R Z5188 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),(R Z5857 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3268,Z7522,Z3268,Z3268⟩⟩,⟨⟨Z634,Z4530,Z634,Z634⟩,⟨Z1530,(R Z5369 u56 56),Z1530,Z1530⟩,⟨Z2587,(R Z6398 u128 128),Z2587,Z2587⟩,Z3509⟩,⟨⟨Z796,Z4706,Z796,Z796⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5504 u22 22) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2805,Z6907,Z2805,Z2805⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5089 u22 22),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2112,Z5725,Z2112,Z2112⟩,⟨(R u108 Z3094 108),(R (R Z7278 u46 46) u110 110),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z488,Z4380,Z488,Z488⟩,⟨(R u27 Z1395 27),(R Z5219 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,Z6018,Z2414,Z2414⟩,⟨Z3337,Z7688,Z3337,Z3337⟩⟩,⟨⟨Z676,(R Z4568 u100 100),Z676,Z676⟩,⟨Z1547,(R Z5420 u22 22),Z1547,Z1547⟩,⟨(R u116 Z2675 116),(R (R Z6662 u46 46) u110 110),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3566⟩,⟨⟨(R Z904 u22 22),Z4908,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1788,(R Z5538 u56 56),Z1788,Z1788⟩,⟨Z2854,Z6954,Z2854,Z2854⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z910,Z4925,Z910,Z910⟩,⟨(R Z1814 u100 100),(R Z5550 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2886 116),Z6999,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z157,(R Z4176 u56 56),Z157,Z157⟩,⟨Z1194,(R Z5095 u22 22),Z1194,Z1194⟩,⟨(R (R Z2140 u44 44) u46 46),Z5735,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z3117 57),(R (R (R Z7301 u46 46) u80 80) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z501,Z4404,Z501,Z501⟩,⟨(R u27 Z1400 27),Z5251,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,Z6046,Z2421,Z2421⟩,⟨Z3353,(R (R Z7720 u46 46) u110 110),Z3353,Z3353⟩⟩,⟨⟨Z685,(R Z4584 u100 100),Z685,Z685⟩,⟨Z1552,(R Z5430 u22 22),Z1552,Z1552⟩,⟨(R u116 Z2684 116),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,Z4967,Z936,Z936⟩,⟨(R u101 Z1896 101),Z5607,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),Z7066,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4244,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5130,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2198 108),(R (R Z5770 u56 56) u100 100),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3181 u46 46),(R Z7401 u80 80),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4456 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1447,Z5310,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R (R Z6148 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3412,(R (R Z7784 u46 46) u110 110),Z3412,Z3412⟩⟩,⟨⟨Z731,Z4628,Z731,Z731⟩,⟨(R u91 Z1590 91),(R Z5461 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6755,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4084 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1001 24),(R Z5014 u100 100),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1971 37),Z5660,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2955 57),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u72 Z334 72),Z4296,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1352,(R Z5161 u56 56),Z1352,Z1352⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5816,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3237,(R Z7458 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u108 Z595 108),Z4508,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1507,Z5333,Z1507,Z1507⟩,⟨Z2574,(R Z6312 u80 80),Z2574,Z2574⟩,Z3463⟩,⟨⟨(R Z774 u80 80),Z4670,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5485 u22 22),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2790,(R (R Z6850 u46 46) u110 110),Z2790,Z2790⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4140,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1139,Z5062,Z1139,Z1139⟩,⟨(R u104 (R u72 Z2053 72) 104),(R Z5710 u100 100),(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7210,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z455,(R Z4346 u22 22),Z455,Z455⟩,⟨(R u91 Z1383 91),(R Z5193 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,Z5872,Z2382,Z2382⟩,⟨Z3277,Z7537,Z3277,Z3277⟩⟩,⟨⟨Z647,(R Z4539 u56 56),Z647,Z647⟩,⟨Z1536,(R Z5381 u100 100),Z1536,Z1536⟩,⟨(R Z2618 u52 52),Z6534,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3519⟩,⟨⟨(R Z803 u8 8),(R Z4716 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1735 u38 38),Z5509,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2834,(R (R Z6926 u46 46) u110 110),Z2834,Z2834⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z920,Z4940,Z920,Z920⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5578,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2917 57),(R Z7008 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z164 u8 8),Z4184,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5100 u22 22),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2147 108),Z5741,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3137 121),(R (R Z7347 u46 46) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z508,Z4414,Z508,Z508⟩,⟨(R u27 Z1404 27),Z5261,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2430,(R (R Z6078 u46 46) u110 110),Z2430,Z2430⟩,⟨Z3372,Z7736,Z3372,Z3372⟩⟩,⟨⟨Z702,Z4592,Z702,Z702⟩,⟨(R u27 Z1559 27),(R Z5434 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6710 u128 128),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),Z4979,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),(R Z5634 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2943 121),(R (R Z7089 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4256 u22 22),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5135,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,(R Z5778 u100 100),Z2222,Z2222⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7408 u80 80),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u91 Z558 91),Z4466,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1483,(R (R Z5317 u22 22) u100 100),Z1483,Z1483⟩,⟨Z2537,(R Z6168 u128 128),Z2537,Z2537⟩,⟨Z3425,Z7789,Z3425,Z3425⟩⟩,⟨⟨Z747,Z4640,Z747,Z747⟩,⟨(R u91 Z1597 91),(R (R Z5466 u22 22) u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2738 101),(R Z6782 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4106 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1019 116),Z5039,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5671 u100 100),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2975 121),Z7178,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4306,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1356,Z5171,Z1356,Z1356⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5842,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R Z3258 u128 128),(R (R (R Z7476 u46 46) u80 80) u110 110),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4516 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1516,Z5340,Z1516,Z1516⟩,⟨(R u116 Z2580 116),(R (R (R Z6328 u46 46) u80 80) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3488⟩,⟨⟨Z781,Z4684,Z781,Z781⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5491 u22 22),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2797,(R (R Z6871 u46 46) u110 110),Z2797,Z2797⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4150 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5072,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u57 Z2076 57),(R Z5714 u100 100),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7239,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z472,(R Z4360 u22 22),Z472,Z472⟩,⟨(R u91 Z1388 91),(R Z5210 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2394,Z5986,Z2394,Z2394⟩,⟨(R Z3290 u56 56),(R (R Z7555 u46 46) u110 110),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z668,Z4546,Z668,Z668⟩,⟨Z1540,Z5402,Z1540,Z1540⟩,⟨(R u116 Z2626 116),Z6564,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3545⟩,⟨⟨(R u65 Z866 65),Z4724,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1761 u100 100),Z5521,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2840,(R Z6936 u80 80),Z2840,Z2840⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R Z4957 u22 22),Z928,Z928⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5590,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 Z2929 57),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u72 Z173 72),Z4200,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R Z5105 u100 100),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R Z2168 u110 110),(R Z5747 u56 56),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z3144 121),Z7368,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z512,Z4424,Z512,Z512⟩,⟨(R u91 Z1424 91),(R (R Z5273 u56 56) u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2434,Z6094,Z2434,Z2434⟩,⟨Z3378,(R (R Z7756 u46 46) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R Z718 u80 80),(R Z4606 u56 56),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1566 27),(R Z5443 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6733 u80 80),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z4999,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z5647 u56 56),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u57 Z2947 57),(R (R Z7131 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z300,Z4270,Z300,Z300⟩,⟨Z1329,Z5141,Z1329,Z1329⟩,⟨(R u108 Z2255 108),(R (R Z5784 u56 56) u100 100),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3209 u110 110),(R Z7444 u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z570,(R Z4476 u100 100),Z570,Z570⟩,⟨Z1496,(R Z5321 u22 22),Z1496,Z1496⟩,⟨Z2560,(R (R Z6209 u46 46) u110 110),Z2560,Z2560⟩,⟨Z3437,(R (R Z7834 u46 46) u110 110),Z3437,Z3437⟩⟩,⟨⟨Z764,Z4652,Z764,Z764⟩,⟨(R u24 Z1614 24),(R (R Z5471 u22 22) u100 100),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2758,(R (R Z6792 u80 80) u128 128),Z2758,Z2758⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1031 116),(R Z5052 u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1995 101),Z5699,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2979 121),(R Z7192 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z406,(R Z4316 u22 22),Z406,Z406⟩,⟨(R u27 Z1372 27),Z5177,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2291 37),Z5850,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3263,(R Z7481 u80 80),Z3263,Z3263⟩⟩,⟨⟨Z621,Z4524,Z621,Z621⟩,⟨Z1527,Z5361,Z1527,Z1527⟩,⟨Z2584,(R (R Z6378 u46 46) u110 110),Z2584,Z2584⟩,Z3495⟩,⟨⟨Z789,Z4698,Z789,Z789⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5498 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2802,(R (R Z6895 u46 46) u110 110),Z2802,Z2802⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4158,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5081,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u121 Z2102 121),(R Z5721 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7259 u46 46) u110 110),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z481,Z4372,Z481,Z481⟩,⟨(R u91 Z1392 91),(R Z5214 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,(R (R Z6006 u46 46) u110 110),Z2404,Z2404⟩,⟨Z3326,(R Z7560 u128 128),Z3326,Z3326⟩⟩,⟨⟨Z672,(R Z4556 u100 100),Z672,Z672⟩,⟨Z1544,Z5415,Z1544,Z1544⟩,⟨Z2639,(R Z6598 u128 128),Z2639,Z2639⟩,Z3551⟩,⟨⟨Z892,Z4732,Z892,Z892⟩,⟨Z1773,(R Z5532 u100 100),Z1773,Z1773⟩,⟨Z2850,(R Z6944 u80 80),Z2850,Z2850⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R (R Z4962 u22 22) u56 56),Z932,Z932⟩,⟨(R u101 Z1892 101),Z5599,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2933 121),Z7054,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4226,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z5116,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2193 u44 44),Z5751,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3158,(R (R Z7386 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z534,Z4436,Z534,Z534⟩,⟨(R u91 Z1428 91),Z5296,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2458 u44 44) u46 46),Z6130,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3385,Z7761,Z3385,Z3385⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4616,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1580 91),(R Z5452 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2706 37),(R (R Z6742 u46 46) u110 110),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4072,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z982 91),Z5005,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1938 101),Z5652,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2951 57),(R Z7144 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4284,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1345,Z5146,Z1345,Z1345⟩,⟨(R u108 Z2262 108),(R Z5788 u100 100),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3220,(R Z7451 u80 80),Z3220,Z3220⟩⟩,⟨⟨Z586,(R Z4498 u56 56),Z586,Z586⟩,⟨Z1501,(R Z5325 u22 22),Z1501,Z1501⟩,⟨(R u116 Z2568 116),Z6214,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3447,(R (R (R Z7841 u46 46) u110 110) u128 128),Z3447,Z3447⟩⟩,⟨⟨Z770,Z4662,Z770,Z770⟩,⟨Z1622,(R Z5478 u22 22),Z1622,Z1622⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6833 u46 46) u110 110),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4126,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5056,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1999 101),Z5705,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2998,(R Z7199 u80 80),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4332 u22 22) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1379 91),(R Z5189 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),Z5862,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3270,(R (R Z7525 u46 46) u110 110),Z3270,Z3270⟩⟩,⟨⟨(R Z640 u5 5),Z4532,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1531,Z5370,Z1531,Z1531⟩,⟨Z2592,Z6494,Z2592,Z2592⟩,Z3512⟩,⟨⟨(R Z798 u8 8),Z4708,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5505 u22 22) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2806,Z6908,Z2806,Z2806⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4168,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1154 24),(R Z5090 u22 22),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2117,(R Z5728 u56 56),Z2117,Z2117⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7280 u46 46) u110 110),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z496,(R Z4384 u100 100),Z496,Z496⟩,⟨(R u27 Z1396 27),(R Z5220 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2415,Z6022,Z2415,Z2415⟩,⟨Z3339,(R (R Z7691 u46 46) u110 110),Z3339,Z3339⟩⟩,⟨⟨Z677,(R Z4572 u100 100),Z677,Z677⟩,⟨Z1548,(R Z5424 u22 22),Z1548,Z1548⟩,⟨(R u116 Z2677 116),(R (R Z6666 u46 46) u110 110),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3568⟩,⟨⟨(R Z905 u22 22),Z4909,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨Z2855,(R Z6958 u128 128),Z2855,Z2855⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27075 ok27075)
