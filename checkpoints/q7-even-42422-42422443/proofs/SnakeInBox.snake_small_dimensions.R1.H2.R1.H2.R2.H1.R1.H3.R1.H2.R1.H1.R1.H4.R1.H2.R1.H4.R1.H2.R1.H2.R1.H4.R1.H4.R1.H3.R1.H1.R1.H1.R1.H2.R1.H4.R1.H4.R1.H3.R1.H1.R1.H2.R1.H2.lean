import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s10947 : Store4 := (node (node (node (node (node (lf 57349) (lf 16913244372) (lf 81367283171340) (lf 57349)) (node (lf 837756402579759250) (lf 2040055) (lf 936856480001851404) (lf 837756402579759250)) (node (lf 1482931) (lf 3293467) (lf 8707746011679214305340) (lf 1482931)) (node (lf 4899528773) (lf 3383707) (lf 4899528773) (lf 4899528773))) (node (node (lf 303109) (lf 7315693637) (lf 936856480001851443) (lf 303109)) (node (lf 10478164998020038606868) (lf 139104664527069) (lf 999920069864292364) (lf 10478164998020038606868)) (node (lf 2023591) (lf 3359031) (lf 8191345268403510935620) (lf 2023591)) (node (lf 1827025) (lf 1144046257217454108) (lf 1827025) (lf 1827025))) (node (node (lf 145140366753796) (lf 7449976939) (lf 1071934784021839884) (lf 145140366753796)) (node (lf 105563720745112) (lf 70927023808577) (lf 8781587005880947834894) (lf 105563720745112)) (node (lf 139101174472891) (lf 3195211) (lf 9445804936808404729936) (lf 139101174472891)) (node (lf 51132995510293) (lf 1144052855092527228) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 29139004497941) (lf 1648386740300103726) (lf 1071941381091704844) (lf 29139004497941)) (node (lf 163834346553390) (lf 3227913) (lf 7305757414586021543962) (lf 163834346553390)) (node (lf 8657575993) (lf 3195245) (lf 8657575993) (lf 8657575993)) (node (lf 1117010369560772760) (lf 1144046258425413678) (lf 1117010369560772760) (lf 1117010369560772760)))) (node (node (node (lf 286727) (lf 1826911) (lf 103358119960588) (lf 286727)) (node (lf 102265185853586) (lf 17114833147) (lf 1071964470836232204) (lf 102265185853586)) (node (lf 33538661720085) (lf 3227941) (lf 8781587031169715273788) (lf 33538661720085)) (node (lf 598087) (lf 16106913859) (lf 598087) (lf 598087))) (node (node (lf 4630618117) (lf 130307497681061) (lf 1112518863486812228) (lf 4630618117)) (node (lf 103914386186389) (lf 2089087) (lf 1071986461069115404) (lf 103914386186389)) (node (lf 4362543129) (lf 3350935) (lf 8191291226307494019142) (lf 4362543129)) (node (lf 1630351) (lf 131954281611328) (lf 1630351) (lf 1630351))) (node (node (lf 17985282052) (lf 1007723) (lf 936830091722391564) (lf 17985282052)) (node (lf 1315079680977813508) (lf 70926889394241) (lf 7674728321559367811092) (lf 1315079680977813508)) (node (lf 106115557073053) (lf 3178833) (lf 106115557073053) (lf 106115557073053)) (node (lf 14832804037) (lf 954868685662224448) (lf 14832804037) (lf 14832804037))) (node (node (lf 7822230220957885309074) (lf 140753663541456) (lf 990882084149297164) (lf 7822230220957885309074)) (node (lf 15839232173) (lf 3244301) (lf 8707745992987516633114) (lf 15839232173)) (node (lf 581699) (lf 3211631) (lf 581699) (lf 581699)) (node (lf 6241869851) (lf 1117024661869101120) (lf 6241869851) (lf 6241869851)))) (node (node (node (lf 548899) (lf 70925010329693) (lf 135802839924748) (lf 548899)) (node (lf 51129237069845) (lf 70926889361469) (lf 1062958370958917644) (lf 51129237069845)) (node (lf 93696104730989123072213014) (lf 3309867) (lf 8191246189211708604484) (lf 93696104730989123072213014)) (node (lf 663625) (lf 92369446502428) (lf 663625) (lf 663625))) (node (node (lf 13221666949) (lf 130307497435301) (lf 1153035862406725683) (lf 13221666949)) (node (lf 14832607389) (lf 9445881521099734106302) (lf 8117261024846317568014) (lf 14832607389)) (node (lf 1531963) (lf 3227973) (lf 8781641079862801956934) (lf 1531963)) (node (lf 1712209) (lf 16107503712) (lf 1712209) (lf 1712209))) (node (node (lf 148436083138566) (lf 200119438647396) (lf 1071938082556772364) (lf 148436083138566)) (node (lf 11342766243) (lf 141304224751809) (lf 8781541973183208931348) (lf 11342766243)) (node (lf 4362592303) (lf 3342673) (lf 4362592303) (lf 4362592303)) (node (lf 16443416725) (lf 1117009267364134996) (lf 16443416725) (lf 16443416725))) (node (node (lf 1677910037) (lf 2007157) (lf 1153011673150554124) (lf 1677910037)) (node (lf 909359) (lf 3162383) (lf 7305793448880598712356) (lf 909359)) (node (lf 125358554284229) (lf 3359091) (lf 125358554284229) (lf 125358554284229)) (node (lf 1810525) (lf 131955757416534) (lf 1810525) (lf 1810525)))) (node (node (node (lf 89070240841860) (lf 126459139874978) (lf 882803943187972116) (lf 89070240841860)) (node (lf 33537050976269) (lf 139105067180221) (lf 999913472794427404) (lf 33537050976269)) (node (lf 1515671) (lf 3244337) (lf 8191291225207982391364) (lf 1515671)) (node (lf 876611) (lf 1144008873822109724) (lf 876611) (lf 876611))) (node (node (lf 581639) (lf 7449927751) (lf 882783596853706764) (lf 581639)) (node (lf 1302685) (lf 70927023841401) (lf 7674728318260832927758) (lf 1302685)) (node (lf 1126004373065261234) (lf 3211591) (lf 8781641085360360095824) (lf 1126004373065261234)) (node (lf 22549364817) (lf 136355549347960) (lf 22549364817) (lf 22549364817))) (node (node (lf 1812111379) (lf 138554573168812) (lf 936833390257324044) (lf 1812111379)) (node (lf 12349415590) (lf 3318163) (lf 8781587009179482718228) (lf 12349415590)) (node (lf 17114325179) (lf 3318163) (lf 17114325179) (lf 17114325179)) (node (lf 16711852233) (lf 139654084264062) (lf 16711852233) (lf 16711852233))) (node (node (lf 1253525) (lf 16712114389) (lf 990895278289027084) (lf 1253525)) (node (lf 20401618990) (lf 3375385) (lf 8781541981979301953572) (lf 20401618990)) (node (lf 1630279) (lf 3187075) (lf 1630279) (lf 1630279)) (node (lf 68725718556701) (lf 1135043461646352504) (lf 68725718556701) (lf 68725718556701))))) (node (node (node (node (lf 155653) (lf 14832795804) (lf 98416222961676) (lf 155653)) (node (lf 86871888846994) (lf 2089207) (lf 990899676335603724) (lf 86871888846994)) (node (lf 1532083) (lf 3326235) (lf 8117459208518689669180) (lf 1532083)) (node (lf 4899528773) (lf 3211649) (lf 4899528773) (lf 4899528773))) (node (node (lf 565253) (lf 7315693605) (lf 936856482619195460) (lf 565253)) (node (lf 10537361557) (lf 139104664527037) (lf 1062970465587003404) (lf 10537361557)) (node (lf 9076653869361316282518) (lf 3408183) (lf 8707854102468317904964) (lf 9076653869361316282518)) (node (lf 1958097) (lf 131952939352094) (lf 1958097) (lf 1958097))) (node (node (lf 145140366901254) (lf 893035) (lf 738671705165299724) (lf 145140366901254)) (node (lf 303139) (lf 70927023611969) (lf 9445732842930482954254) (lf 303139)) (node (lf 139100906021037) (lf 3260747) (lf 8781650099156684619868) (lf 139100906021037)) (node (lf 14295916741) (lf 131953073684526) (lf 14295916741) (lf 14295916741))) (node (node (lf 46732801187861) (lf 132507192107217) (lf 882795691481792524) (lf 46732801187861)) (node (lf 163834346553378) (lf 3326217) (lf 8707709964190497603610) (lf 163834346553378)) (node (lf 17248559293) (lf 3244397) (lf 17248559293) (lf 17248559293)) (node (lf 6376104027) (lf 131953475715124) (lf 6376104027) (lf 6376104027)))) (node (node (node (lf 548871) (lf 69825498701855) (lf 103366105989132) (lf 548871)) (node (lf 1286173) (lf 17114816699) (lf 936857579513495564) (lf 1286173)) (node (lf 93091568025198314593337364) (lf 3326245) (lf 8707854098070271393852) (lf 93091568025198314593337364)) (node (lf 5436416069) (lf 131951596666904) (lf 5436416069) (lf 5436416069))) (node (node (lf 4630683653) (lf 125909316706469) (lf 1062958375723958342) (lf 4630683653)) (node (lf 121508719730843) (lf 70927023824991) (lf 7674512145478718750734) (lf 121508719730843)) (node (lf 12953526441) (lf 3547567) (lf 8707800060372300988486) (lf 12953526441)) (node (lf 1958111) (lf 131954818482248) (lf 1958111) (lf 1958111))) (node (node (lf 17985404941) (lf 1941613) (lf 990873288056143884) (lf 17985404941)) (node (lf 1315106069256880132) (lf 70926620958785) (lf 8707745989688981749780) (lf 1315106069256880132)) (node (lf 139101174472877) (lf 3211601) (lf 139101174472877) (lf 139101174472877)) (node (lf 14832803989) (lf 105564659777600) (lf 14832803989) (lf 14832803989))) (node (node (lf 7822230220957885309060) (lf 111830139851395718072385586) (lf 999889283538255884) (lf 7822230220957885309060)) (node (lf 129754989961380) (lf 3260685) (lf 7674737332057157451802) (lf 129754989961380)) (node (lf 1613893) (lf 3285391) (lf 1613893) (lf 1613893)) (node (lf 6376087635) (lf 1135039060378615872) (lf 6376087635) (lf 6376087635)))) (node (node (node (lf 9518817198302440767492) (lf 70925010329681) (lf 108863664209932) (lf 9518817198302440767492)) (node (lf 33537051025421) (lf 68726792364093) (lf 1071965570347876364) (lf 33537051025421)) (node (lf 1515699) (lf 3326251) (lf 8707755023276515573828) (lf 1515699)) (node (lf 13490512069) (lf 131952670900252) (lf 13490512069) (lf 13490512069))) (node (node (lf 13221798021) (lf 134705543946405) (lf 1153035862407045200) (lf 13221798021)) (node (lf 52228882915343) (lf 9445881521099733975230) (lf 7674692289463813898254) (lf 52228882915343)) (node (lf 4094124059) (lf 3293509) (lf 8781650087062056714310) (lf 4094124059)) (node (lf 184724396580936) (lf 136350717116512) (lf 184724396580936) (lf 184724396580936))) (node (node (lf 148437156880390) (lf 139104127590573) (lf 738675003700232204) (lf 148437156880390)) (node (lf 11342766215) (lf 1157563659344281792) (lf 8117504222524730900500) (lf 11342766215)) (node (lf 4228341791) (lf 3195229) (lf 4228341791) (lf 4228341791)) (node (lf 121510330671253) (lf 16107536480) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 3825410069) (lf 8121131061) (lf 882808885621522444) (lf 3825410069)) (node (lf 7449468967) (lf 3211535) (lf 7674737337554715590692) (lf 7449468967)) (node (lf 116561655931012) (lf 3391859) (lf 116561655931012) (lf 116561655931012)) (node (lf 68725987057749) (lf 136355548954720) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 1089541) (lf 1876069) (lf 882803943590625306) (lf 1089541)) (node (lf 51129237020685) (lf 141304224653533) (lf 1062963868517138444) (lf 51129237020685)) (node (lf 1466535) (lf 3309873) (lf 8707800059272789360708) (lf 1466535)) (node (lf 876635) (lf 131951865102364) (lf 876635) (lf 876635))) (node (node (lf 4764852231) (lf 6912794663) (lf 891790796242665484) (lf 4764852231)) (node (lf 1581215) (lf 70927023841377) (lf 7674737325460087685134) (lf 1581215)) (node (lf 1548349) (lf 3227975) (lf 8707863116264642429008) (lf 1548349)) (node (lf 184724396580936) (lf 139654084231294) (lf 184724396580936) (lf 184724396580936))) (node (node (lf 10403094675) (lf 138554371768492) (lf 990876586591076364) (lf 10403094675)) (node (lf 12349415588) (lf 3383707) (lf 9445669795834234535956) (lf 12349415588)) (node (lf 17114325167) (lf 3514795) (lf 17114325167) (lf 17114325167)) (node (lf 16711852185) (lf 1144050656337707128) (lf 16711852185) (lf 16711852185))) (node (node (lf 32437673631771) (lf 16980549845) (lf 999902477677985804) (lf 32437673631771)) (node (lf 2490432) (lf 3162395) (lf 8117504231320823922724) (lf 2490432)) (node (lf 12027664485213765386246) (lf 3219847) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12839492374438441861204) (lf 1144050660901109880) (lf 12839492374438441861204) (lf 12839492374438441861204))))) (node (node (node (node (lf 286725) (lf 138553297895580) (lf 98416625664012) (lf 286725)) (node (lf 102265185861787) (lf 2039929) (lf 999906875724562444) (lf 102265185861787)) (node (lf 1466531) (lf 3490077) (lf 8707755018878469062716) (lf 1466531)) (node (lf 5436416071) (lf 105564659540032) (lf 5436416071) (lf 5436416071))) (node (node (lf 1409392645) (lf 7852564549) (lf 990899682174271556) (lf 1409392645)) (node (lf 12684861595) (lf 139104127525053) (lf 1071977664975962124) (lf 12684861595)) (node (lf 3825639449) (lf 3522871) (lf 8781650085962545086532) (lf 3825639449)) (node (lf 1827015) (lf 131951999320094) (lf 1827015) (lf 1827015))) (node (node (lf 145140366901252) (lf 8255299691) (lf 882786895388639244) (lf 145140366901252)) (node (lf 11208532131) (lf 70926889590881) (lf 7674539170375017906196) (lf 11208532131)) (node (lf 106115557138605) (lf 3293515) (lf 106115557138605) (lf 106115557138605)) (node (lf 14295916693) (lf 864790096044884020) (lf 14295916693) (lf 14295916693))) (node (node (lf 6641530511650192507012) (lf 132507124990160) (lf 891802890870751244) (lf 6641530511650192507012)) (node (lf 130304812884133) (lf 3178765) (lf 7674728324857902694426) (lf 130304812884133)) (node (lf 1153027620231151800) (lf 3309933) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241869907) (lf 131953878368314) (lf 6241869907) (lf 6241869907)))) (node (node (node (lf 286739) (lf 69825364418591) (lf 107764152565772) (lf 286739)) (node (lf 15944730714125) (lf 2072701) (lf 990900775847247884) (lf 15944730714125)) (node (lf 101716973625493) (lf 3162411) (lf 7674737355146901635140) (lf 101716973625493)) (node (lf 5436416069) (lf 774706007795548188) (lf 5436416069) (lf 5436416069))) (node (node (lf 4630814725) (lf 134706081079493) (lf 1112519963132674118) (lf 4630814725)) (node (lf 12684861589) (lf 70927023726687) (lf 7305604285601620901902) (lf 12684861589)) (node (lf 16711688377) (lf 3178821) (lf 8781587036667273412678) (lf 16711688377)) (node (lf 1826959) (lf 116559507619924) (lf 1826959) (lf 1826959))) (node (node (lf 147336437276676) (lf 200118431989860) (lf 999880487445102604) (lf 147336437276676)) (node (lf 8412526037914533249156) (lf 14167680482238421270592) (lf 7674737328758622568468) (lf 8412526037914533249156)) (node (lf 139101174472861) (lf 3244369) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443416773) (lf 1116998272247857216) (lf 16443416773) (lf 16443416773))) (node (node (lf 5838675991) (lf 2056437) (lf 1062939679260966924) (lf 5838675991)) (node (lf 516143) (lf 3293453) (lf 8117504225823265783834) (lf 516143)) (node (lf 11953868501719538221060) (lf 3309935) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8255168603) (lf 1144046259633373248) (lf 8255168603) (lf 8255168603)))) (node (node (node (lf 1204357) (lf 70925010313297) (lf 129754385448972) (lf 1204357)) (node (lf 51129237069837) (lf 114852675792889672658288700) (lf 1153030364848504844) (lf 51129237069837)) (node (lf 1564857) (lf 3178801) (lf 8781541999571487998020) (lf 1564857)) (node (lf 114362699792580) (lf 1134999475544096796) (lf 114362699792580) (lf 114362699792580))) (node (node (lf 1105927) (lf 1892455) (lf 666610811518697484) (lf 1105927)) (node (lf 10671579279) (lf 9445881518900173848766) (lf 8191201123528620867598) (lf 10671579279)) (node (lf 94905178124558541550665754) (lf 3342661) (lf 8191345275000580702288) (lf 94905178124558541550665754)) (node (lf 184724396580936) (lf 138549740404832) (lf 184724396580936) (lf 184724396580936))) (node (node (lf 1712271) (lf 138554573168868) (lf 882790193923571724) (lf 1712271)) (node (lf 15503532199) (lf 3195139) (lf 8191291198819703324692) (lf 15503532199)) (node (lf 12953575599) (lf 3277149) (lf 12953575599) (lf 12953575599)) (node (lf 1761367) (lf 139649520484448) (lf 1761367) (lf 1761367))) (node (node (lf 1261038683667218452) (lf 8389566565) (lf 891816085010481164) (lf 1261038683667218452)) (node (lf 130854635823270) (lf 3293455) (lf 8117459195324550135844) (lf 130854635823270)) (node (lf 125357748953220) (lf 3539315) (lf 125357748953220) (lf 125357748953220)) (node (lf 53332555767837) (lf 138554572243040) (lf 53332555767837) (lf 53332555767837)))) (node (node (node (lf 106501) (lf 6778806341) (lf 882803944261713956) (lf 106501)) (node (lf 51131384569877) (lf 141304224653501) (lf 1071971067906097164) (lf 51131384569877)) (node (lf 1564839) (lf 3375413) (lf 8781587035567761784900) (lf 1564839)) (node (lf 181426532859970) (lf 1117024659453181980) (lf 181426532859970) (lf 181426532859970))) (node (node (lf 13355835527) (lf 197918938923080) (lf 936826793187459084) (lf 13355835527)) (node (lf 1581213) (lf 70927023841345) (lf 8117459183229922230286) (lf 1581213)) (node (lf 68723839311931) (lf 3293511) (lf 8781650092559614853200) (lf 68723839311931)) (node (lf 1744981) (lf 1135043456814514296) (lf 1744981) (lf 1744981))) (node (node (lf 14161240211) (lf 1648386740300103782) (lf 999883785980035084) (lf 14161240211)) (node (lf 163831125229602) (lf 3178761) (lf 8707854076080038838292) (lf 163831125229602)) (node (lf 1581121) (lf 3309929) (lf 1581121) (lf 1581121)) (node (lf 117661972889752) (lf 1080969475362652206) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 10404368998033204142098) (lf 16980549813) (lf 1062952873400696844) (lf 10404368998033204142098)) (node (lf 434227) (lf 3195163) (lf 8191291207615796346916) (lf 434227)) (node (lf 12027736542807803314182) (lf 3375485) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12839366271999406669852) (lf 1144052859924365436) (lf 12839366271999406669852) (lf 12839366271999406669852))))) (node (node (node (node (lf 155655) (lf 16913244316) (lf 98417296834572) (lf 155655)) (node (lf 102265051635858) (lf 1153058410315284664) (lf 1062957271447273484) (lf 102265051635858)) (node (lf 1466515) (lf 3195173) (lf 8781541995173441486908) (lf 1466515)) (node (lf 5436416071) (lf 136350985551939) (lf 5436416071) (lf 5436416071))) (node (node (lf 2483134469) (lf 6778560549) (lf 999906881429028932) (lf 2483134469)) (node (lf 14832345243) (lf 9445872513900345131228) (lf 1071978764487606284) (lf 14832345243)) (node (lf 8120639541) (lf 3359035) (lf 8117504250012521594950) (lf 8120639541)) (node (lf 1958087) (lf 16107536552) (lf 1958087) (lf 1958087))) (node (node (lf 147336437276676) (lf 909419) (lf 891794094777597964) (lf 147336437276676)) (node (lf 15235063971) (lf 70926889590849) (lf 8707709960891962720276) (lf 15235063971)) (node (lf 139101174472885) (lf 3342667) (lf 139101174472885) (lf 139101174472885)) (node (lf 117112149942421) (lf 1116991675178090548) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 7822122132367603810436) (lf 1153054011731837136) (lf 936838887815544844) (lf 7822122132367603810436)) (node (lf 15839109284) (lf 3195149) (lf 8191237158922709663770) (lf 15839109284)) (node (lf 565315) (lf 3342701) (lf 565315) (lf 565315)) (node (lf 8255152219) (lf 131954281021504) (lf 8255152219) (lf 8255152219)))) (node (node (node (lf 548883) (lf 53332690051153) (lf 107760126033932) (lf 548883)) (node (lf 33537051025429) (lf 70926889492573) (lf 999907975236206604) (lf 33537051025429)) (node (lf 103915996881045) (lf 3195179) (lf 8117459212916736180292) (lf 103915996881045)) (node (lf 598085) (lf 954855490448949276) (lf 598085) (lf 598085))) (node (node (lf 11074183301) (lf 134706081079461) (lf 1062963873282097232) (lf 11074183301)) (node (lf 14832345237) (lf 9445881521099734106334) (lf 7674539167076483022862) (lf 14832345237)) (node (lf 16711622825) (lf 3195205) (lf 9445669823322025230406) (lf 16711622825)) (node (lf 1958031) (lf 1135023665605214292) (lf 1958031) (lf 1958031))) (node (node (lf 1171471) (lf 200119438647402) (lf 1062930883167813644) (lf 1171471)) (node (lf 8412526040113556504708) (lf 141304359002305) (lf 8117459186528457113620) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 3293521) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14295802005) (lf 1144019870012129344) (lf 14295802005) (lf 14295802005))) (node (node (lf 1253401) (lf 9224480056518695862450) (lf 1071946878649925644) (lf 1253401)) (node (lf 385039) (lf 3326221) (lf 8191291202118238208026) (lf 385039)) (node (lf 11953940559313576148996) (lf 3342703) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6376087579) (lf 131954817892424) (lf 6376087579) (lf 6376087579)))) (node (node (node (lf 1335443) (lf 6913040483) (lf 130853897093132) (lf 1335443)) (node (lf 51131384569883) (lf 139105067180253) (lf 990906273405468684) (lf 51131384569883)) (node (lf 1515687) (lf 3211569) (lf 8117504248913009967172) (lf 1515687)) (node (lf 745539) (lf 94568469757980) (lf 745539) (lf 745539))) (node (node (lf 122887) (lf 6913024071) (lf 738668406630367244) (lf 122887)) (node (lf 14966579355) (lf 2105473) (lf 8707709957593427836942) (lf 14966579355)) (node (lf 138001394393243) (lf 3162439) (lf 8707854109065387671632) (lf 138001394393243)) (node (lf 22549241928) (lf 139649252048992) (lf 22549241928) (lf 22549241928))) (node (node (lf 1704078) (lf 1135039063399366828) (lf 891797393312530444) (lf 1704078)) (node (lf 11342758052) (lf 3252619) (lf 8707800032884510294036) (lf 11342758052)) (node (lf 17114341567) (lf 3293533) (lf 17114341567) (lf 17114341567)) (node (lf 16711868617) (lf 136355549380728) (lf 16711868617) (lf 16711868617))) (node (node (lf 12416393365) (lf 16980582645) (lf 936852081955274764) (lf 12416393365)) (node (lf 2490414) (lf 3326223) (lf 8191246171619522560036) (lf 2490414)) (node (lf 125358554259588) (lf 3252619) (lf 125358554259588) (lf 125358554259588)) (node (lf 68725987057693) (lf 139654083887200) (lf 68725987057693) (lf 68725987057693)))) (node (node (node (lf 172037) (lf 7852630117) (lf 882808893070671932) (lf 172037)) (node (lf 51131384569869) (lf 141304224522429) (lf 1153035862406725644) (lf 51131384569869)) (node (lf 1368215) (lf 3506485) (lf 9445669822222513602628) (lf 1368215)) (node (lf 1712327) (lf 1135039057962696732) (lf 1712327) (lf 1712327))) (node (node (lf 13356032135) (lf 197920146882632) (lf 1062927584632881164) (lf 13356032135)) (node (lf 1581209) (lf 70927023808609) (lf 8781541969884674048014) (lf 1581209)) (node (lf 106115557187757) (lf 3162443) (lf 9445732879214366670928) (lf 106115557187757)) (node (lf 46734814781461) (lf 1144050656069271672) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 1220629) (lf 1648378493627318318) (lf 1062934181702746124) (lf 1220629)) (node (lf 163834346455074) (lf 3211529) (lf 7674584209669826576410) (lf 163834346455074)) (node (lf 8657575997) (lf 3178861) (lf 8657575997) (lf 8657575997)) (node (lf 136353804877976) (lf 131953073061934) (lf 136353804877976) (lf 136353804877976))) (node (node (lf 10404369013426366930962) (lf 974951) (lf 891820483057057804) (lf 10404369013426366930962)) (node (lf 483379) (lf 3277083) (lf 8781587017975575740452) (lf 483379)) (node (lf 1646665) (lf 3416479) (lf 1646665) (lf 1646665)) (node (lf 12839492374438441861148) (lf 98415820259340) (lf 12839492374438441861148) (lf 12839492374438441861148))))))
set_option maxRecDepth 524288 in
private def p10947 : Prog := (q (q (ReplayFast.packedGroup 6 0x1fe2ac82fb01c203740cd800d00fd176614f82068baf039412d45d5854a09622bcc2430af1156e0e581dc8097156c025403b81de00ea166c15f05220b3201dc03b06e5174e04f804a8ba3030c1bf45cf8a3606442cd84868b9b16fc02445cb806e0662145c0ef05160cca2dac191036d0dd612385b486c307a42e541ff86c207fa185c30b03650dbe161826086d70dd40be430186260dba171c19105bb00dc0db82e3008106660c881b705c60daa0cbc03903120b742a7400f832e003c0cc85cb02660c04071c31101c5172e099809700fd08be0568163029d08a6117822904dd16962b682328ae7083c0dc42ff838215cc2d542b5804616920cec2430266067415a82ff062201fc00685b882fb00e40be45c981de157208fc11f01b115be2b780468b8f064c0b84017802e03322e2c2e7069602ce0c581b680a302cc02845c3831e010a2dec03302ed016602c80250b7a01fa0b6c19102d91706058829f040916fe173834b036d16f617f82eb009905b60c781890a1900ae0db802b02d90cd6014833480cb00bc03241cd8046073216bc16705ad16ee0f182d48adb15b40dc45b98486038a2dbc03902f505b62b9816c82e700c40b945b581e203822d9c331069a06da144c289056515f60f1857c8b63009c024403b85ee00ea2d7c20f036508f611c823c8b5b00e419d8376847b08f416c833c86770cec1b945ab842a06ca1afc2b106be093a101c0a704050bde17b835086170ac41a4424d8486088c12680cb06160d9a2d4c0210b4d0b8e17183508b4f0dcc2d2c34d0b4704d42a745a18536080219dc33b0699167e00e83730ada01222cec1e905a9166e0db854b8a960d2a2ccc00901bd032e06180ca8b2f032c00480408443090c1104173839e05ca06fc24301bd004e02c80c30025070601581c085bb0b7419b83768b2b07240b9c19302e5164e120824c855f0ba419882ae8b1b073c0b942ef842207ea03ec059011a01f20bac2470aee0bbc1a3406b846205d2034c06b002a01a219ac33502d9161616f856185ce01222abc5570b1515462a885578b1a15da2a5c2e70aed142601982310b210de62a5837e838307040b6405386f2014a259c2e5009911de019823102ed013e02784b3035e11dc284854981e215721bdc1cf02ed0cbe174804c839b063c020832f02d9070e0e181cd04dd0de62a480de85e703bc1bc82f300a50de6187824301de0b5400880de85eb090c16a428b85160bd21a1c1e30685031606280188467026c012804c82b3028c0ac422b845608cc1374077805e01da1bbc23902f90dd612f835906790d6e00e804680a300dc028434581e20a2e2ba80f682b3016c033404f809e015a09cc28b02b204e21a1c16905610d0612180ef00a6002406f433f81de00ea199c0ef00a50ca60b3833285af00a416b416d82ce05b20b7c16702dd05f60b4817c82f705a40bd40838146020a189c32906250c2e194830a86070ca418142f786520bda16ac37b05a9004e1bd8012860f0dec183430586b60c1219dc37706750ac61bc82b084d70dd4135419d8686067216ac34103390ad61a2819c85630cfc0ce401385aa004a110c167031e0884011856085070a0c15842af831e155a091c283055d043614182b480ef048c03b810d00c90cbe19782de86db059c2c2435986b20db22c8c1c902ed163e15682608ac305bc2b0824c85c70ca41714373830e06da191c1c9006605ca088c11104d60dcc191432b86220c02192c11106560c9217ec37b05f907460e281d104dd163616f82e786f60b9a0bac03302e9162e00e854e8b13057c18d4083816a020a1e0c293049d0c6e00e831b00910ef61de83b5057e0f0218dc31b05d9161e03f800d01c51616014822105ad07f60fe836186a60d2a022c36106f60d2a021c0450002010a2c1c1c90401160602c807e8273040c09c457f8322010218dc359063603ea2bec21103fd0bbe19482ee862f07241014315862e03e2186c30d06f20c521a9c37b06a5020e02d80828af7057c07d4333866605ba2b5c01d0ad50dae00e804085ff0dac17f45478a8e01222bcc0470a8f151c1274577803a01222aec01d0ab915d61ac831a8ad300a42b4436586b20d92159c28305650d1e1a3819c8ae70cbc1a54571809215be0da856d85de0ca41a8456b80920ba4170c041026b0ddc17040ff86f60d8203dc0ff00f604d203ec1ef016601f219ac33500910cbe1bd832e8ad3011c0b6833585de0ca419a43818362015a193c381064d159e057820287ab0a0409783d48acb047408a80d8850f0a0409782868ac70a04143410b80f2019207ec0fd02150dc61418289055d0b6e16d837104d50c8616d832102210f5613b82868797090c12742b185120ac20e9c0af03a6080a1aec3cb05820f52199c333047a0b6616c835c8ac30d8c198c3770661157e095816581b2036e08e816481af035c08b80da8abb012407b855b85ce0dec18b454f8312153a2acc3790619155e0b38221004605ba16bc04905d20b5c198816e8aab07fc2a9c2eb06ab0dac1aa431185b20c42187c37b061d15262a4830e8a8b009c2a280488aa300b40c1854f807201021bfc24701e2037a1b9c37f06e50cde1bc83368a9b090c126454b861a0de4172403b8076014a178c37905e10bee1bc82fa8a930dec179454786ca0d64176454581960ba4184c3770611) (q (ReplayFast.packedGroup 6 0xb3c14440b3841e02ca127c2930bee093a169c1b7069603fc17d41f9848e03c42fa858e8377062c2d54163832206ea07ec02500be013203dc0fd063a01ea08fc16305a5046608c811e82ab05a40fc4131831204c2080c2770201024e0ab8154801b024c006411784860d7a06ec0dd06ad036e08b80da85af11642248091092d0b460e485c6856306441d542a387ae0f6415f83d2853b0fa41f382bf07d901fe078807e84f3063c16b422f83c60bca080c2d1025903be13c812c81bf112c2ab84ce80a7090c17682e50622037c158400181de040412180050002014a0e3c29d021e039411740c781ca095a044c299054611dc11881c7018e0222163c2430a8d09761f983f5058e0f9a058c1c9016108e62b685b0811b0da42c7405f811a172402f80550aae067c256406784720974062405f8b920ccc033808d0132017c04584ab009e0c5c15280b1037a0724272818f06690c5e110831709c90cce04d808d00ce13b42e480550961019e0c880668113039404442ef83c60a3c177432786a206da18fc3530af90c4e10783b083fb07f40d9430583160db2181c21b008902a6054804885f7090c1e040cd819a0122096c12d0ac509be1b8825883f3091c1a341f7803a065a022c54d008a0dca0fac3f505720fda0f9c39b05f60e720a9c1f502a607dc0f9838e83eb0ebc1da81f50729054e0fc839080f7054c03d40c7818e09ba0fcc3ad03f20ed217dc2c5073d034e15c83b68033034c00c428b868206e206fc01101bd00660688018840f059c2ee420585360812098c2470261069e01e8366834b072c2b340e3831e15a2059c09b01c501f60b485de808f001c217401b808e006c02a804e808f12dc01bc0370515006e23e801b0a16011c089807d09c6176c065407d8036142c0238113016614040d385db06b5011e0d282068037081c00d81a50225006e103801b00fa06a425b401b88fa0b940598501040e05cc0e48595098e080c00d804709c501f623e80b30a02081c17d81730392131c101807d09c5081e23e859f0a09069e045831706aa06660188079039e0562059c1b1009e088425b80b3006e0c9c1a4411388f6044c2c2417d803a1562098c23901e20daa089c055096a172423d410b8136155411941098536081a083c1c90b4104160988374820303bc1e540cf8442015a065c09506b5028607e80a1060a0c7a044c02f021e033a01ec3030626161a009c33b02f9001e0c8803d0026103401e8013000e019e01285cc800f1064065802f003a012417282e705f60d2c03384250b5e109c044841b020202b420f8361000e15aa080c101020e042a033c10700cd040e0db834b0b9a0c3c066c00506fd032e20e8027804e1732044c103020e0222064c2a5016100f60c58023007a171420b85bf08260b740d483fe807b171401e40c3836202de0d48056807b008c2d381a7082500d601b833305e20d242da4013870202dc0828107003200d420a81990026041408d81130202101c11880cc802704140838019007a00d42098187004205a4061804105be0c1c06480cb0026086c1bd84028027042420585f10026101220ac0b7020a041c00c803d0856167c20a40b78b220e02044c0b7011117c60818107016a029404045918b2200cc2f881af082d17c620385e381860c361bf80f1061a03da2c8c01b0ab315640244561806603942b0456f803e169a066c0d90199158608281010462033a071c0250add0036014804d01c60b9400682fb06c10cf6019859484bb097419e44b384620dea195c0330b21031601c80c486530cac2c04227844e0ca21aac355013612ca12ec35904b913762b68048810f017404344b38132142a1aac4c7013e1372051c09f012613b203bc0a300ed0bae1aa82ea895f178c17641fb83c607ea255c4af011a12aa03bc05b00ed0f2e02482ed05ca0c44178856080ff04cc049807f096501960878064808f0234023437d826601fa060c163014a0302110c1a904410abe05385e080cf01e40e5806684430abc1be82210a5600a41e540a981520bb2157c2af0441091612281ed05610df60c5837c816302c4102437d86fa0882192c13306e901c60388324844317c4110849a8bef01140d945f1831617c22fac2d506d117ce0f782f480cf02bc0334069815a043c03445f1844206dc0d482b5092117be0f482838a8a06da0aac2cf050503d60aa80f48bdb055c08645eb83c60bd22f4c08f0b01179e06382188bcb0ad41b945e386ca09421a1c2430685097e10d854c81530d64054419d83d2025c0ce40a9848e097a032c05b0152019212fc0f104bd16e609985b88bc302d404240e38052024c09980e30099177e0f782b08bbb078c12382b08b8b00a42e28048836b084c0da40ab854a02ac10345db85ce17661a5857286ab0d542be435186260d4202cc08d00b116fe0c885ac801f004400740e385da091c07145b3814e081a0b7c5b302dd166610a81b88ad3059c2b4458d806216320bec18702f90ca611c832886830d24178834b061e0d022b0c5990665151617a834a86fb06dc1a580230ac10b6e06182270a890a5616d837d05290abe01182af00910936010824c8b0b0074024804f0ab306442df43cb8b0a162a1bdc03106f50dde0538316864f0bc419940c583120dda01fc03f01890c76193831c82b702c42ec40e182b6043206ec3650795) (ReplayFast.packedGroup 6 0xa4408380ef009e035c0a48152819b095c11682b704de004c09680ec817f13e411c84928177035c1d8406180ea084c01582ab056e03341b88061056e0384052807b8abe0ec2030c2b701c204ec1f980a5029a051c0a080bb017e0e6c1f183e5074a0e2c030812504e601ea070c3d5076102ae15b83f50056004c15c80ab07e50336109800d00ea0adc1fa802b00260ae415480bb07e60444077812d03ae08b40b840ab825a08b412a402b856e00aa009c2b700260272051c0f1019a0c52015c3f70bda0dc4009c10d04b900360558029001a02ac02b80130106028c242844d031a080c0de802a8027003405580750146004c2428113094e1174192818d064d004e24284a7004606342f1816f08d6086c00940a38156015c2e2800303521442006c0ab001a00a624c80750a9214f2006c057001a02ac03a802901461284041844d031a0bfa051c075015603d4014c525090a067408a400d8156028c28c84ef093214d4014811300ea003429e40298a6a126401480750a7a126404a82b701e2013417685750622174427e80e5078603841ec80f907a504562cc8520814702ac03a80a30942117424284a7042a07a40b3824703160c2a051c0ab00ea028c07ac02900920bb4173857506b20d2c07a824701e2089c0dc40f9858603e207ac1bb0a85028e29084e70b3202541a582e7014502ae08a80f502aa061415682b700ea02ac06d411582aa061415682b700ea045406dc04f02be03c40a780e101b504560c38167030a055415682b700ea03c40fc8115025207bc07284de835704dc27d4187830a061c24040f5830e06140aa84970902078c0b381f881b70fb406d80f101ea0f820c3c08d02a906160aa82b700ea084c0c280e101e20f7a046c24701e20334046418582aa084c15683f682ab05540c28075093a1624027418582aa01d40c284ff0a3a01d416d849c830b055403a8187021e06120c3c0e50ba9061607283d282ab015c03a821302aa061400181a90925061601484dc82ab12242a581b8829f0f842f683dc826f03c408ac247022a1742094c26f07b10456180826082230fdc1d2820d07e1037e1b880a581be0a7416582c307f5021e0528086810b0294042410f8a72084429e410d821a048c08a826d0ac5041e083806a8077158401d4097821e027c04b8456821f11d427080950a05041e0ec847680a305fc02840ed83ea0fca069c3bd05760b141df40a386b6121204ec3f707ea0af41f34077813a013a02dc3bd01a60eca025c04b0af500fe017805b007e01da032c065009d02760518497013a1122051c09f0132134a032c0a300ca125a06fc3f707e60b041f340c7831e0702003c0070b5d02b60c8820f003a15c2044c1ad00ad01d60d78056804f0644013406f8bb616c2003c34b06a6001a036c1e3013a07f2034c2a5016101660f7805880cb025c22c405982660162028c06b02d9000e2cf8002803701e400d40458462004a021c37d05c900ee118808880270a940634003830e0dcc1a483370b6e07541a681350026000c0c381b102f206542b78043026e01bc2ad40138026000c028803303920c0c0bb40138006014428481d30ade113a003c20f03f5000e01d8051036205a4001824b030e011405682210906103c1b9856f00260d2c1a78349069a111411d8575066e04d403c85b7008601b400380650486167422a4045800605e40288033008a0dcc2b785a70696037c002830f00f2073c00d815908f216e422d4045830e0dcc1a483370b6e0d3409a834f0aea004c13f834b00a205a42b782370476010c037806d000e006c20080f701f6011414181e701da04a410f81e50221006e0e78068800f03dc07d8151025201d417c832102aa1022001c051036205a400384a305a606141b9848706960d3401981350ade169c021844f000601bc0e7815908be01a400d4007820e02b400385e5090502b62f28438800f001c2b7813700f206c40bc8195030e01442d383730bca004c001834b069e0d2420882350aea0b6419b85b703aa02b4087821b045208fc0e281e0821f10442f381d1035502b617e808308aa0d8407d847302ba039408780ad0532053a0d5c07903b904de2f28444820f0144118837b020e15bc21a4107835e16fc1b9834905e2041c19f8440820f16fc0d88107044204dc252848903a615bc22841378b7e041c0d882210912014401981070b7e12a40c281690ade114403c81cf02b217bc2304017814a04dc0424015802a005a083c5bf00a217942b7848909661142028c59f0b5216fc23781ab0b52167c02885e508c60dcc1a5846d02d2041c23483770be6114a083c20908da05a412d40518b3e16a42df846f035616a42cf85e508c6092421b81df08d20614083837708e2114c0da82f700a109262cf85a90b7e06bc23741df8b3e16a412481df035706ac23541df8b52167c0c285af056a118c1a483370b6e07541a68135069e0b642a78043003e01bc22181cf06f6086c0ef8285047d09262d4859f030a16b423741e783ce0922179c21b02ed0b560e5820485a7088421f42cf8b7617620f0c28503c1006e0f482fd05ea0d8400d4289865a070201ec0970079096e2f5846a8493092416a422786de03e2044c0e50112096a0cec34b019b0b9c18780cc82ab0614169400f801e0672016c02d044d00f612381e9026600f40aa415782ae))) (q (ReplayFast.packedGroup 6 0x3b404680e90086173c2bb82c7014602a4176805306ca0c440f581ed0b260dd413a8217027a0a52021c01d0b820814027808b014e013402180b080fb01f40744037806e03820a9c037097d053e01b843a829b00dc2204027806e009a0a4c0370985005601b8014828f065c09240678482019a082c18f040e0a2200dc04f003600d207bc01b009d00ee034803a815b026c04a80ac8093178c01a400986220412002c009000a0c32004c0f101ee0c3418c800905c1008601081350612165a008c01d03c605d4024801106f105062a982ee8273178c01d40138412004a09bc1a300e9019613180748007000c0324077800601da094c00305ad013e001804e824b000c24e411f8006126a08cc0030861045e0018432822b000c22c41138006127a088c0030a55043e001853a8217000c26b41038006125a07fc0030a6d03f6001849881f7000c29f40f98006108207ac003084503be001850c81db000c28b40eb80061462074c0030a3d038600184b8819b000c26a40cb80061362064c00309a5030e00184488183000c26d40bf8006147205dc0030a7902de00185388167000c2a040b180061392056c003098902ae00184ee813f000c2754097800614b2047c0030a51020e00184cc80df000c279406d8006122a028c0030a4d011e001852e8077000c27d40358006119a015c00309fd00a60018480804f000c2604015800610f2005c22b0029001e13280008007023c001802902fa001c0618003006a10ea003c17d0322030c0018007036e0d2c01380ff08ca002c12f832a801706440038003018606b424781b7069a04d40138465091a083c0f1802b088e007c2bf800b050500ae246801b033211d404b8046804f0d3409a834b060e008405540078006001c061809e800f001c0d88075011e000c061802b0a2a124c284802709f100ae00380c3010614240564029818606c4014847e800f06c403a80030186014403780070a6614c4107802a800f030c037805100da01ac0bf8477037a08c400184b3016212342478447000e00ec14685d708e902c6035817f020501be028806d00d605fc00180c30966166c223801f05ba06b421d406d836201d400180c300da02c4299853109f201bc24940b1818601b400180b10bc613d427b819d0ae501b60d880750006030c05984930b9606b403640b3818602b600180ad0163178c23240518186023c00181b108fe02c427880510b3502c60d880750006178c28a4083811e06c403a808302fa1222041c191010502b60c88102811f1714047818d036201d400180830925023e0d4808f0b8a008c0d8807505c61102047c18d010706dc1a2834e80fb01d4134800c808f0a4c023406d80ea12fa023c191008d00fe047832503de00fa030c2ad026d015e03a8268805b0604016402b8006124c298802b0b4a1342023c24f033607fc0d94041851e045a01fc133065100ee107806c805706e41a582e7000610b429880bf0ba600ec28340018056033c00085ce805300740b685cc800300ac0678057000200a400181a908fd00a60be8001819e00fc01580290a3e0004240857705ca0104272824300fa06a428640418002029c04180b50bc2132402085c101c2076c06040418902013c04c80e902720e341cb820b073100fe01580290082033c291851b008e083c0b1834b05ce06440018513085202ec1d881190aca121c05980cb099600fc2744041805600a405b804100c202c400180ad0a1d02c6001847e80c3010401480b704420c140b38003091a083c0304041819e00ac05b80290902145c28680b10aed00062408001097100ae05b802b0082000c04fc17d09210186001824305160b3c25e402b808200ac030809e8157088c2cb409f800602dc24a406182fa0102015c0410052018401580d70156000c04f817f036e0d2c173857701ae0c4c2464061805201040158060815707242e080eb074d01860c980d7056100ae05b806106ee0c8c0e4802b0b7a05fc10d81d3000606dc1a5834f05ce03fc17e85750aee111c23a845703de023c2c080fb027a094204fc003013e083c0c883ee80c3000c030809f82fa1232030c20f03c615cc1c485448083010424d80b70aae14aa020c0610082027c055848b03a6112400f8033039205dc10d8201051a09442d1836281570184020809f039215dc1748135006605dc10d858b01d9027e020833d00c1010605b802900c202ac02780ef0526078c020848b003a027c2bc404180ae155c02780ef0082020c00784588083155c02040ab803603bc06480ab091600e406640ab8aae02aa064c1e301ea122c020c4490312007c01c81690192010207ac55d0aae03c40d7852c81df125c2ab852680c3035c03040ed8916074c1018201099a0a3425780fc81c30a7c08f40cd819a125a06dc3d30746082c1ec40cd845e10f2064c2f505bd02c61a182e48157000425d406181ce0e9a014c0570052000c03081a9091d01860be802880570a7c0584013802601d415b8061001a00ac0e484770192080406b804f06e20eec0af807b857e0ea408083b8805701d415b800d01560a94027815f00f60f9a009c07500c2004c156802b04220adc03a8129056e01d406d80e50355004e03a80610a72043c0f18013093a0a3403a810f0a72003408583d309b2094c1bd401380ea0adc01582a9001a0fd4066801301da) (q (ReplayFast.packedGroup 6 0x40c0c981050051001e000802900ea049408180fd020a00b2001c003011204dc003400580ea000400280090a9202da004c089002208cc17481350662162c063801a800b000c0008089000e001405b802b00a2064c0358138800b02242ab80c50119000e00080050012015402780030095001602a8001000a00241468075009e040c0018089004603f401382cd063e0e0a004c001000a0a3415b813b0012003404480550026040c016800f0072024400b8015015a0a9c138827b04fa002c0a1803c80270014146801d058e000402a80090112001414680ff006e043c04d82eb0465003602a8005029600140448157056e040402b82a280130adc004815d0112015403a804300ae004a004c005056e04dc02a80570012022406f4009856e015c004810701120032004c1370011002e00583cf07b60b2c1ae400b811200640b082c1070e0f4400583c6803302241c283c5079a0f24093800b80c6028401b803103c60102004c0550016035c15b805700120012005c005056e02241b84005856e00bc0ae808900aa001409b800a800b000401a82b7011201540128021005e02f4002812b00660364090811b01a2035400c81370bda00ec01c801700ba08ac0644035856e00bc2af8004804b00bc002812b056e00d40128164806b035c002402580aa0adc0728024805f00d402a82b700ae0014044802f00e100d602a82b7007d00be097828701b209b408e82b28047000402a808901fa084408140158112005c0114005802a000402a8089000a0adc0018039002e00bc011c1370245005602a82b700ae001403880bd03e50016000800500aa0adc05c80b50072015c1c94005826e0adc044810d0112015415b80570009002e18d8034800b000402a8137000a057414080bd0046010c009803b01b6000c01c8145027e039c00a8017010e002c040404381fa028c05d402380020adc0068022807f015c002403b856e099c1cd839f05760e82017c0d300b5009e07e82ad0249009602b825880430004011401180620044017400f823e03f406e857c800b001404e82c905860ff2004c3bb07620b0c03d4005813a0fb415d83ea800301540108001067a003a000c055000200240678137001e02fc191817f0aae001404b40018012033c044813700020adc07e8125006a00a415680330b2a019a007c0090002035c07380a88003002402a800f01120002007c0c5004201540e485c1009e0ddc044800f0aae00b407e8115003e010a007c06d001e023c02c809e8043014c004c00900aa008401381c9037a031403280250212022c07180be804f00242d08056804b015402b800880430314010801f00aa00b2010c00900ca0154070400980aa009403a80090112008408980f100690086044802500ea00240f8802700fe02cc01085e3008a00ea01ac11301fa04940308034804f02240048069001900960ad800980aa002410d8027011203f413c805f01d500260138047014e0154027808901fa00c405d801d0132009402680ab05da0024079402780aa011c03a804f004e049401685b3007e0452013c02700bf011c2c1402780ea011c12a821b018a09e405f402180ea08240108119022e02cc013807c808f015414d807500be044c05981f7018a011a02fc01300de013c0af82a10536017c09683d5075101be04480fc80bf01d414d829700be0294044812280bf004c03a809305460224129800d01760b440fb808e80a701540678029018a014a021c54f03de04cc16f82fd0bd1008e06780228077015401d403d816a0212001c00300ed00e6001805e802f02d400b40378006042a018c003019900be00180ca805b000c061402180060302007c08300070694010800f000600b40cc80c500a2044404f824d012a010c07b806e805b033c00dc0c501dd003e01080cf034a047c081802903320454126800f003500860d28003005a05cc259819900da0144037809f003a008404a832e805b01d400180c5012e05b4002402b83ee02da001c003006202c2011c0eb00e600a2000c0570001000e0b580cf004600dc03c802d02d6033c0bc80750306008c015802f0072071c02780af02b2000c0ca81dd03aa05ec19c82e7009a040c08a803d024902be01c81bd039900b605781d3005a033c16a816b019e008c01bc0750112015c0068197016500b601481cb006d00ae01880b100ea00ac2a8802d024901ce0678073006e03b40748577037a0502039c0cf0b9d00c62ab8031039e01cc03a812480e706241798072802b17c400a40f3855e005205ac0b5002903160d4801480e708f4062407184ba01c416482c507d101c61f582cb07f1015602a8015826e0052013c1670aee09e40c7831b0aba0b941748225043a0cd40a880f3048a04d40df85c304d601cc0384015804e152400a4027802a009c2ab819f02a503c6022800c811306840444067824a01b4033811e819303240bb40e1828e01b2064c219038500ae01a81f7005502fe05f81f701dd02c62ab8028815b09dc153405f8252017c05680c881530adc02b83a680ff03ec02a8148804b009403f408d812e004404740218b1a0dec0bf821b0041010e0998042802b02340a68015033e04c40a740a780ca0952046c1a30029010e12182fb03d2069a01bc04301d606b401b40538aae03ba021c037008606bc05f4043803a03d407c80f10022) (ReplayFast.packedGroup 1 0x2a8005000601d409280890002001c0358048800300040168075003e0384092808901fa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10947 : (runProg 5 (evenMask 217) (s10947,get4 s10947 0) p10947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h22 h24 h38 h52 h56 h68 h70 h72 h80 h85 h103 h108 h112
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u52 (R u24 (R u4 Z1008 4) 24) 52)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s10947 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z2376 u102 102) u109 109) u112 112),(R Z6033 u70 70),(R u1 Z3 1)⟩,⟨(R Z665 u69 69),(R u121 (R u91 Z3029 91) 121),(R Z6993 u70 70),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3447,Z7694,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u52 Z1821 52),Z3881,(R u52 Z1821 52),(R u52 Z1821 52)⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),(R u52 Z2553 52),Z6537,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z694 u16 16),Z3201,(R Z7022 u70 70),(R Z694 u16 16)⟩,⟨(R u91 Z1391 91),Z3572,Z7754,(R u91 Z1391 91)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R Z5189 u56 56),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩⟩,⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),(R u37 Z2703 37),(R Z6899 u70 70),(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨(R (R u80 Z826 80) u112 112),Z3271,Z7150,(R (R u80 Z826 80) u112 112)⟩,⟨Z1530,Z3663,Z7817,Z1530⟩,⟨Z2135,(R Z5417 u20 20),Z2135,Z2135⟩⟩,⟨⟨Z471,(R (R Z2830 u39 39) u56 56),(R Z6930 u70 70),Z471⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z3353,Z7344,(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u24 Z1624 24),Z3811,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u108 Z2273 108),(R Z5583 u56 56),(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z2382,(R Z6057 u70 70),(R u1 Z10 1)⟩,⟨(R (R Z670 u69 69) u109 109),(R u121 Z3132 121),(R Z6999 u70 70),(R (R Z670 u69 69) u109 109)⟩,⟨Z1324,Z3491,Z7710,Z1324⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R Z4659 u56 56) u112 112),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩⟩,⟨⟨(R u1 Z42 1),Z2574,Z6560,(R u1 Z42 1)⟩,⟨Z703,Z3211,(R Z7034 u70 70),Z703⟩,⟨(R u27 Z1400 27),Z3613,Z7771,(R u27 Z1400 27)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z5369 u20 20) u56 56),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R u37 (R u21 Z2720 21) 37),(R Z6909 u70 70),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z904 u20 20) u22 22),Z3280,Z7249,(R (R Z904 u20 20) u22 22)⟩,⟨Z1540,Z3689,Z1540,Z1540⟩,⟨(R u108 Z2154 108),(R Z5455 u22 22),(R u108 Z2154 108),(R u108 Z2154 108)⟩⟩,⟨⟨Z508,(R (R Z2910 u88 88) u116 116),(R Z6953 u70 70),Z508⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z3375,Z7359,(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3820,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2285 37),(R Z5747 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z2438,(R Z6064 u70 70),(R u1 Z17 1)⟩,⟨Z678,Z3174,(R Z7006 u70 70),Z678⟩,⟨(R u27 Z1377 27),Z3524,Z7736,(R u27 Z1377 27)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R Z5081 u20 20) u112 112),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩⟩,⟨⟨(R u65 Z70 65),Z2586,Z6625,(R u65 Z70 65)⟩,⟨(R u80 Z713 80),Z3259,Z7062,(R u80 Z713 80)⟩,⟨Z1447,Z3635,Z7785,Z1447⟩,⟨Z2011,(R (R (R Z5399 u20 20) u56 56) u112 112),Z2011,Z2011⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6915 u70 70),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z964 91),Z3303,Z7263,(R u91 Z964 91)⟩,⟨(R u27 Z1558 27),Z3696,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2159 108),(R Z5478 u22 22),(R u108 Z2159 108),(R u108 Z2159 108)⟩⟩,⟨⟨(R u4 Z567 4),Z2946,(R Z6958 u70 70),(R u4 Z567 4)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z3382,Z7522,(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R Z1759 u97 97) u102 102),Z3833,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2329,(R (R Z5819 u56 56) u112 112),Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z2537 u97 97) u117 117),Z6194,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z688,Z3193,(R Z7011 u70 70),Z688⟩,⟨(R u91 Z1381 91),Z3547,Z7743,(R u91 Z1381 91)⟩,⟨(R u37 Z1883 37),(R Z5101 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u52 Z2600 52),(R Z6891 u70 70),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u80 (R u72 Z805 72) 80),Z3265,Z7129,(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1495 u85 85),Z3644,Z7806,(R Z1495 u85 85)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z5412 u20 20) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z2803 u102 102) u117 117),(R Z6924 u70 70),(R u1 Z411 1)⟩,⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z3326,Z7270,(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R u91 Z1592 91),Z3756,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2263 108),(R (R Z5505 u22 22) u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R u121 Z2975 121),(R Z6986 u70 70),(R u108 (R u80 Z604 80) 108)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z3432,Z7537,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z1765,Z3866,Z1765,Z1765⟩,⟨Z2348,(R Z5869 u56 56),Z2348,Z2348⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z2377 u102 102) u109 109) u112 112),(R Z6034 u70 70),(R u1 Z5 1)⟩,⟨(R (R Z666 u69 69) u109 109),(R u121 (R u91 Z3038 91) 121),(R Z6995 u70 70),(R (R Z666 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3449,Z7699,(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u4 Z1822 4),Z3888,(R u4 Z1822 4),(R u4 Z1822 4)⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),(R u52 Z2554 52),Z6539,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u80 Z698 80),Z3202,(R Z7024 u70 70),(R u80 Z698 80)⟩,⟨(R u91 Z1393 91),Z3574,Z7756,(R u91 Z1393 91)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z5218 u22 22) u56 56),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩⟩,⟨⟨(R (R (R u4 Z166 4) u8 8) u20 20),(R u37 (R u21 Z2710 21) 37),(R Z6903 u70 70),(R (R (R u4 Z166 4) u8 8) u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3274,Z7166,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1535,Z3666,Z7835,Z1535⟩,⟨(R u108 Z2145 108),(R (R Z5427 u22 22) u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩⟩,⟨⟨Z478,Z2888,(R Z6949 u70 70),Z478⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z3359,Z7350,(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u80 Z1648 80),Z3813,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u37 Z2278 37),(R (R Z5634 u56 56) u112 112),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z2392,(R Z6058 u70 70),(R u1 Z11 1)⟩,⟨Z671,(R u121 Z3144 121),(R Z7001 u70 70),Z671⟩,⟨Z1330,Z3496,Z7720,Z1330⟩,⟨(R u52 Z1830 52),(R (R Z5038 u56 56) u112 112),(R u52 Z1830 52),(R u52 Z1830 52)⟩⟩,⟨⟨(R u1 Z44 1),Z2577,Z6590,(R u1 Z44 1)⟩,⟨Z707,Z3214,Z7045,Z707⟩,⟨(R u91 Z1425 91),Z3620,Z7773,(R u91 Z1425 91)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z5378 u20 20) u56 56),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z2753,(R Z6911 u70 70),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z906 u20 20) u22 22),Z3283,Z7254,(R (R Z906 u20 20) u22 22)⟩,⟨Z1541,Z3690,Z1541,Z1541⟩,⟨(R u108 Z2156 108),(R (R Z5457 u22 22) u112 112),(R u108 Z2156 108),(R u108 Z2156 108)⟩⟩,⟨⟨Z511,(R u57 Z2929 57),(R Z6954 u70 70),Z511⟩,⟨(R (R Z1147 u70 70) u88 88),Z3376,Z7362,(R (R Z1147 u70 70) u88 88)⟩,⟨Z1712,Z3823,Z1712,Z1712⟩,⟨(R u37 Z2287 37),(R Z5748 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2443,(R Z6066 u70 70),(R (R u1 Z18 1) u5 5)⟩,⟨Z679,Z3178,(R Z7007 u70 70),Z679⟩,⟨(R u91 Z1378 91),Z3525,Z7738,(R u91 Z1378 91)⟩,⟨(R u108 Z1846 108),(R (R Z5084 u20 20) u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩⟩,⟨⟨(R u65 Z71 65),Z2587,Z6627,(R u65 Z71 65)⟩,⟨Z739,Z3260,Z7120,Z739⟩,⟨(R u21 Z1455 21),Z3639,Z7789,(R u21 Z1455 21)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R Z5400 u20 20) u112 112),(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z2797,(R Z6918 u70 70),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z970 91),(R Z3316 u112 112),Z7266,(R u91 Z970 91)⟩,⟨(R u27 Z1565 27),Z3743,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2161,(R (R (R Z5490 u22 22) u56 56) u112 112),Z2161,Z2161⟩⟩,⟨⟨(R u4 Z579 4),(R u57 Z2950 57),(R Z6982 u70 70),(R u4 Z579 4)⟩,⟨(R u24 Z1155 24),Z3384,Z7531,(R u24 Z1155 24)⟩,⟨(R (R Z1760 u97 97) u102 102),Z3835,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2341,(R (R Z5847 u56 56) u112 112),Z2341,Z2341⟩⟩⟩,⟨⟨⟨Z35,Z2541,Z6254,Z35⟩,⟨Z689,Z3198,(R Z7013 u70 70),Z689⟩,⟨(R u91 Z1384 91),Z3550,Z7745,(R u91 Z1384 91)⟩,⟨(R u37 Z1885 37),(R (R Z5174 u56 56) u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R u1 Z101 1),(R u52 Z2604 52),(R Z6892 u70 70),(R u1 Z101 1)⟩,⟨(R u80 (R u72 Z811 72) 80),Z3267,Z7137,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1500,Z3645,Z7809,Z1500⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z5414 u20 20) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2804 u102 102) u117 117),(R Z6926 u70 70),(R u65 Z437 65)⟩,⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z3341,Z7271,(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R u91 Z1597 91),Z3763,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2265 108),(R Z5507 u22 22),(R u108 Z2265 108),(R u108 Z2265 108)⟩⟩,⟨⟨Z621,(R u121 Z2978 121),(R Z6987 u70 70),Z621⟩,⟨(R (R u24 (R (R (R Z1227 u8 8) u20 20) u22 22) 24) u56 56),Z3441,Z7540,(R (R u24 (R (R (R Z1227 u8 8) u20 20) u22 22) 24) u56 56)⟩,⟨(R Z1787 u39 39),Z3868,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2350 u38 38),(R Z5870 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2378 u109 109) u112 112),(R Z6038 u70 70),(R u1 Z6 1)⟩,⟨(R (R Z668 u69 69) u109 109),Z3052,(R Z6996 u70 70),(R (R Z668 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3456,Z7702,(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u52 Z1824 52),(R Z4327 u22 22),(R u52 Z1824 52),(R u52 Z1824 52)⟩⟩,⟨⟨(R u1 Z40 1),(R u52 Z2555 52),Z6546,(R u1 Z40 1)⟩,⟨(R u80 Z700 80),Z3204,(R Z7025 u70 70),(R u80 Z700 80)⟩,⟨(R u27 Z1397 27),Z3579,Z7761,(R u27 Z1397 27)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z5294 u56 56) u112 112),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩⟩,⟨⟨(R (R (R u4 Z167 4) u8 8) u20 20),(R u37 Z2714 37),(R Z6907 u70 70),(R (R (R u4 Z167 4) u8 8) u20 20)⟩,⟨(R u65 Z859 65),Z3276,Z7180,(R u65 Z859 65)⟩,⟨Z1537,Z3668,Z1537,Z1537⟩,⟨(R u108 Z2147 108),(R Z5432 u22 22),(R u108 Z2147 108),(R u108 Z2147 108)⟩⟩,⟨⟨Z506,(R (R Z2908 u88 88) u116 116),(R Z6950 u70 70),Z506⟩,⟨Z1139,Z3372,Z7354,Z1139⟩,⟨(R Z1654 u88 88),Z3816,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u37 Z2281 37),(R (R Z5689 u56 56) u112 112),(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z2401,(R Z6062 u70 70),(R u1 Z15 1)⟩,⟨Z676,Z3158,(R Z7003 u70 70),Z676⟩,⟨Z1347,Z3517,Z7733,Z1347⟩,⟨(R u4 Z1831 4),(R Z5058 u22 22),(R u4 Z1831 4),(R u4 Z1831 4)⟩⟩,⟨⟨(R u1 Z45 1),Z2584,Z6596,(R u1 Z45 1)⟩,⟨(R u80 Z709 80),Z3219,Z7059,(R u80 Z709 80)⟩,⟨(R u91 Z1427 91),Z3632,Z7774,(R u91 Z1427 91)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z5383 u20 20) u112 112),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6912 u70 70),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z933,(R Z3288 u56 56),Z7257,Z933⟩,⟨Z1542,Z3691,Z1542,Z1542⟩,⟨(R u108 Z2157 108),(R Z5461 u22 22),(R u108 Z2157 108),(R u108 Z2157 108)⟩⟩,⟨⟨(R u27 Z522 27),(R u121 Z2931 121),(R Z6956 u70 70),(R u27 Z522 27)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z3378,Z7371,(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z1734 u38 38),Z3824,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2290 37),(R Z5749 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2449,(R Z6090 u70 70),(R u65 Z21 65)⟩,⟨Z680,Z3181,(R Z7008 u70 70),Z680⟩,⟨(R u91 Z1379 91),Z3545,Z7739,(R u91 Z1379 91)⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z5086 u20 20),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩⟩,⟨⟨Z88,Z2594,(R Z6884 u70 70),Z88⟩,⟨(R u80 Z752 80),Z3262,Z7123,(R u80 Z752 80)⟩,⟨Z1470,Z3641,Z7803,Z1470⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R Z5401 u20 20) u112 112),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z2800 u102 102) u117 117),(R Z6922 u70 70),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z971 91),Z3319,Z7267,(R u91 Z971 91)⟩,⟨(R u91 Z1584 91),Z3746,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2170,(R (R Z5493 u22 22) u112 112),Z2170,Z2170⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R u57 Z2951 57),(R Z6983 u70 70),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1196 u85 85) u88 88),Z3388,Z7533,(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z1761 u97 97) u102 102),Z3841,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2342,(R (R Z5848 u56 56) u112 112),Z2342,Z2342⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u52 Z2544 52),Z6362,(R u4 (R u1 Z36 1) 4)⟩,⟨Z690,Z3199,(R Z7014 u70 70),Z690⟩,⟨(R u91 Z1387 91),Z3563,Z7746,(R u91 Z1387 91)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R Z5187 u56 56),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u52 (R Z2670 u20 20) 52) u56 56),(R Z6893 u70 70),(R u65 Z127 65)⟩,⟨(R u80 (R u72 Z817 72) 80),Z3268,Z7139,(R u80 (R u72 Z817 72) 80)⟩,⟨Z1504,Z3649,Z7810,Z1504⟩,⟨Z2117,(R Z5415 u20 20),Z2117,Z2117⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2827 u39 39) u56 56),(R Z6927 u70 70),(R u65 Z450 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z3351,Z7280,(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1606,Z3799,Z1606,Z1606⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5538 u56 56),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩⟩,⟨⟨(R Z640 u5 5),(R u121 Z2979 121),(R Z6989 u70 70),(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3443,Z7541,(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z1788 u39 39),Z3873,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2351 u38 38),(R Z5871 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z2379 u102 102) u109 109) u112 112),(R Z6046 u70 70),(R u1 Z9 1)⟩,⟨(R (R Z669 u69 69) u109 109),(R Z3100 u116 116),(R Z6998 u70 70),(R (R Z669 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3489,Z7703,(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u4 Z1825 4),(R Z4359 u22 22),(R u4 Z1825 4),(R u4 Z1825 4)⟩⟩,⟨⟨(R u1 Z41 1),(R u52 Z2557 52),Z6550,(R u1 Z41 1)⟩,⟨(R u80 Z701 80),Z3205,(R Z7029 u70 70),(R u80 Z701 80)⟩,⟨(R u27 Z1398 27),Z3589,Z7770,(R u27 Z1398 27)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R (R Z5323 u20 20) u22 22) u56 56),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R u37 (R u21 Z2716 21) 37),(R Z6908 u70 70),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u65 Z866 65),Z3277,Z7245,(R u65 Z866 65)⟩,⟨Z1539,Z3670,Z1539,Z1539⟩,⟨Z2152,(R Z5440 u22 22),Z2152,Z2152⟩⟩,⟨⟨Z507,(R Z2909 u88 88),(R Z6951 u70 70),Z507⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z3373,Z7357,(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3817,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2284 37),(R (R Z5734 u56 56) u112 112),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z2437,(R Z6063 u70 70),(R u1 Z16 1)⟩,⟨Z677,Z3172,(R Z7004 u70 70),Z677⟩,⟨Z1350,Z3519,Z7735,Z1350⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5079 u20 20),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩⟩,⟨⟨(R u65 Z69 65),Z2585,Z6618,(R u65 Z69 65)⟩,⟨(R u80 Z710 80),Z3258,Z7060,(R u80 Z710 80)⟩,⟨(R u91 Z1429 91),Z3633,Z7775,(R u91 Z1429 91)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R Z5388 u20 20),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩⟩,⟨⟨Z300,(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6914 u70 70),Z300⟩,⟨Z934,Z3294,Z7259,Z934⟩,⟨Z1552,Z3694,Z1552,Z1552⟩,⟨(R u108 Z2158 108),(R Z5463 u22 22),(R u108 Z2158 108),(R u108 Z2158 108)⟩⟩,⟨⟨Z565,(R u121 Z2945 121),(R Z6957 u70 70),Z565⟩,⟨(R u24 (R u21 Z1151 21) 24),Z3380,Z7372,(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z1735 u38 38),Z3825,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2291 37),(R (R Z5770 u56 56) u112 112),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2490 57),(R Z6094 u70 70),(R u65 Z31 65)⟩,⟨Z681,Z3192,(R Z7010 u70 70),Z681⟩,⟨(R u91 Z1380 91),Z3546,Z7742,(R u91 Z1380 91)⟩,⟨(R u37 Z1882 37),(R (R Z5095 u22 22) u112 112),(R u37 Z1882 37),(R u37 Z1882 37)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u52 Z2597 52),(R Z6887 u70 70),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u80 Z754 80),Z3264,Z7125,(R u80 Z754 80)⟩,⟨Z1483,Z3642,Z7805,Z1483⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R Z5402 u20 20) u112 112),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩⟩,⟨⟨(R (R u72 (R (R Z402 u68 68) u70 70) 72) u88 88),(R Z2801 u117 117),(R Z6923 u70 70),(R (R u72 (R (R Z402 u68 68) u70 70) 72) u88 88)⟩,⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z3322,Z7269,(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨(R u91 Z1586 91),Z3747,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2257 108),(R (R Z5503 u22 22) u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩⟩,⟨⟨(R u80 Z603 80),(R u121 Z2973 121),(R Z6984 u70 70),(R u80 Z603 80)⟩,⟨(R (R u24 (R (R (R Z1224 u8 8) u20 20) u22 22) 24) u56 56),Z3390,Z7534,(R (R u24 (R (R (R Z1224 u8 8) u20 20) u22 22) 24) u56 56)⟩,⟨(R (R Z1763 u97 97) u102 102),Z3854,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2345,(R (R Z5849 u56 56) u112 112),Z2345,Z2345⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u52 Z2552 52),Z6494,(R u4 (R u1 Z37 1) 4)⟩,⟨Z691,Z3200,(R Z7015 u70 70),Z691⟩,⟨(R u91 Z1390 91),Z3569,Z7747,(R u91 Z1390 91)⟩,⟨(R u103 (R u101 Z1985 101) 103),(R Z5188 u56 56),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u52 (R Z2673 u20 20) 52) u56 56),(R Z6898 u70 70),(R u65 Z130 65)⟩,⟨(R u80 (R u72 Z820 72) 80),Z3270,Z7143,(R u80 (R u72 Z820 72) 80)⟩,⟨Z1528,Z3661,Z7811,Z1528⟩,⟨Z2126,(R Z5416 u20 20),Z2126,Z2126⟩⟩,⟨⟨Z459,(R (R Z2829 u39 39) u56 56),(R Z6929 u70 70),Z459⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z3352,Z7312,(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u24 Z1621 24),Z3810,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z5568 u56 56) u112 112),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩⟩,⟨⟨(R Z643 u5 5),(R u57 (R u27 Z3014 27) 57),(R Z6992 u70 70),(R Z643 u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3446,Z7544,(R u57 (R u27 Z1267 27) 57)⟩,⟨Z1818,Z3875,Z1818,Z1818⟩,⟨(R Z2353 u38 38),(R Z6030 u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10947 ok10947)
