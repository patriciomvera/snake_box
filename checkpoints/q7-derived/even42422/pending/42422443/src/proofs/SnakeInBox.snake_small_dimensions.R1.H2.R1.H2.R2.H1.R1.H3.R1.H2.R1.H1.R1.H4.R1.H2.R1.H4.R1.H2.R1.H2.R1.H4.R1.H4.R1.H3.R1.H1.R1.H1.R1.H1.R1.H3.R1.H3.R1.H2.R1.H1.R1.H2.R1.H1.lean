import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s27704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 135805524869228) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465167) (lf 8707854072781503954958) (lf 5436465167) (lf 5436465167)) (lf 132507192107185)) (node (node (lf 1171595) (lf 102265185058846) (lf 1171595) (lf 1171595)) (node (lf 1080969475564880040) (lf 7231763262812585050120) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846135515) (lf 8707655924293503942688) (lf 16846135515) (lf 16846135515)) (lf 1153058410315186360)) (node (node (lf 1269787) (lf 8265105198911463276568) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 846754804666957838) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555735073) (lf 129757271130206) (lf 53332555735073) (lf 53332555735073)) (lf 70927023841345)) (node (node (lf 122606218043535) (lf 1026930678686318650) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728417) (lf 127552744915024) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608659657) (lf 8781713150650979549278) (lf 128108608659657) (lf 128108608659657)) (lf 3326257))) (node (node (node (lf 1138823) (lf 12080734260) (lf 1138823) (lf 1138823)) (node (lf 59927477755949) (lf 1112516662047604768) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 107762474844186) (lf 14430150867) (lf 14430150867)) (lf 2056437)) (node (node (lf 7600842271574514024582) (lf 16107503656) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564857) (lf 87970057289736) (lf 1564857) (lf 1564857)) (node (lf 12839492372788973043740) (lf 1062937480238071840) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68727732019293)) (node (node (lf 51131384569883) (lf 1080958479843557416) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399599773) (lf 999883789067599898) (lf 103916399599773) (lf 103916399599773)) (node (lf 7181492323) (lf 1044931877553176624) (lf 7181492323) (lf 7181492323)) (lf 141304224686305)) (node (node (lf 53330676293657) (lf 8265105231896812109908) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459212463387459588) (lf 1071986463082397804) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8255283307) (lf 3547567))) (node (node (node (lf 1105927) (lf 1008889885857701912) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 1044931877552939056) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206597) (lf 882790194729222170) (lf 134705007206597) (lf 134705007206597)) (lf 8121131061)) (node (node (lf 14295441541) (lf 102266661453876) (lf 14295441541) (lf 14295441541)) (node (lf 3825639449) (lf 7231916385199915925512) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 11811815472) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224653533)) (node (node (lf 103914654638221) (lf 8265105207707556298792) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523341883) (lf 11812306992) (lf 8523341883) (lf 8523341883)) (node (lf 7315693637) (lf 8707863105269526151228) (lf 7315693637) (lf 7315693637)) (lf 3383707)) (node (node (lf 1008911880453062808) (lf 806229004821676040) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 126457663258758) (lf 8707583856803861233678) (lf 126457663258758) (lf 126457663258758)) (lf 132507057873069) (lf 3293521))) (node (node (node (lf 9740061028098481635332) (lf 1144037459983581280) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664227982) (lf 639588122027474952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885273) (lf 8707908122574102265882) (lf 8120885273) (lf 8120885273)) (lf 974951)) (node (node (lf 10671546503) (lf 16107864148) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 1062924286098538504) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 120959433146436) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634747966)) (node (node (lf 52228882882575) (lf 1080969475362652206) (lf 52228882882575) (lf 52228882882575)) (node (lf 70922862567473) (lf 1071953477733564464) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407277777123) (lf 1044956066809086032) (lf 131407277777123) (lf 131407277777123)) (lf 3178785)) (node (node (lf 11745435815) (lf 2023564) (lf 11745435815) (lf 11745435815)) (node (lf 1794255) (lf 8707655914397899292686) (lf 1794255) (lf 1794255)) (lf 13503584176538450182222) (lf 3539303)))) (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 128104447402121) (lf 12013649934) (lf 128104447402121) (lf 128104447402121)) (node (lf 1827023) (lf 8781650056275731136526) (lf 1827023) (lf 1827023)) (lf 141303419347177)) (node (node (lf 918828891447050372) (lf 16107421726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417811) (lf 8707502788712033533960) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 8560136014899087638560) (lf 14967070875) (lf 14967070875)) (lf 8523833435)) (node (node (lf 87421711769747) (lf 900812294920142876) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738221977629) (lf 999877191997833230) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838113) (lf 140753058660456) (lf 8657838113) (lf 8657838113)) (lf 70926889590849)) (node (node (lf 8191210140627843104918) (lf 1026930679088971840) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 999920072951316572) (lf 141300197630113) (lf 141300197630113)) (lf 136904835915945) (lf 3359031))) (node (node (node (lf 1335435) (lf 14228217940) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 12617932860) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 127553684439066) (lf 14698569875) (lf 14698569875)) (lf 2056439)) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 8707583853505326350344) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 8707854082677108604960) (lf 139103322218653) (lf 139103322218653)) (lf 68727329366109)) (node (node (lf 88521223397517) (lf 8264979106917989695528) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472877) (lf 1153006176398475290) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772475619) (lf 8560280138883256778800) (lf 15772475619) (lf 15772475619)) (lf 141303956250817)) (node (node (lf 10625756967207516225560) (lf 1080989269927690336) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 125908377215173) (lf 6493947546356924235790) (lf 125908377215173) (lf 125908377215173)) (lf 16846266603) (lf 3260741))) (node (node (node (lf 1543626759) (lf 1144001176099864606) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 1112519961656279088) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364932) (lf 990876586591518746) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980582645)) (node (node (lf 954848893111255172) (lf 138550545711156) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639513) (lf 8560081958509419560968) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195679) (lf 129754184122416) (lf 123710025195679) (lf 123710025195679)) (lf 139104664527037)) (node (node (lf 14832345229) (lf 9298167911833444024360) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 14765097052) (lf 12953575599) (lf 12953575599)) (node (lf 134706081112293) (lf 1044942872669454404) (lf 134706081112293) (lf 134706081112293)) (lf 3260681)) (node (node (lf 124256760676515) (lf 990890333439754248) (lf 124256760676515) (lf 124256760676515)) (node (lf 13490495625) (lf 107761669537806) (lf 13490495625) (lf 13490495625)) (lf 132507057823917) (lf 3178845))) (node (node (node (lf 1188972293469052932) (lf 123155503644696) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11215908654132681343016) (lf 792710509358350344) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120967193) (lf 107762877497376) (lf 8120967193) (lf 8120967193)) (lf 2023655)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 8707854069482969071624) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329693) (lf 130855037943876) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887647)) (node (node (lf 105014166282395) (lf 1080987067548958766) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268288241712) (lf 1044938477039059004) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911075) (lf 1062971565098647632) (lf 16040911075) (lf 16040911075)) (lf 3293473)) (node (node (lf 15503515811) (lf 107764153155652) (lf 15503515811) (lf 15503515811)) (node (lf 1794187) (lf 8560136005003482988558) (lf 1794187) (lf 1794187)) (lf 132507192090855) (lf 3195245)))) (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 128105521160329) (lf 1112518859862933518) (lf 128105521160329) (lf 128105521160329)) (node (lf 14966972559) (lf 8781713106670514438158) (lf 14966972559) (lf 14966972559)) (lf 1153054011731837160)) (node (node (lf 9961448981879698046982) (lf 95668786282536) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466515) (lf 6493947543058389352456) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 8191237162221244547104) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 6862900449933387776138) (lf 1080959578549895196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311901) (lf 1152999579328708622) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490593) (lf 882802289357127728) (lf 141302345490593) (lf 141302345490593)) (lf 14167680481138641207360)) (node (node (lf 1318945) (lf 9371954901322555981888) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 1153042460282191964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 136904835670185) (lf 3391803))) (node (node (node (lf 4630585349) (lf 15436177510) (lf 4630585349) (lf 4630585349)) (node (lf 129754184654988) (lf 2023504) (lf 129754184654988) (lf 129754184654988)) (node (lf 5704933445) (lf 792718202181648410) (lf 5704933445) (lf 5704933445)) (lf 2056419)) (node (node (lf 12147957907) (lf 13423181868) (lf 12147957907) (lf 12147957907)) (node (lf 1564823) (lf 107761266884616) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 8707863089876363362336) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224768237)) (node (node (lf 12684861595) (lf 9371810772940340330536) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401632412) (lf 882793497290637344) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 8707908134668730171440) (lf 1876069) (lf 1876069)) (lf 9482770506747171700928)) (node (node (lf 123705863954585) (lf 9298276029010826690656) (lf 123705863954585) (lf 123705863954585)) (node (lf 1026937276696404100) (lf 8781343811501069385742) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1941613) (lf 3195211))) (node (node (node (lf 11208302727) (lf 1144019867797536832) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 1112516664463523908) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134423) (lf 1071941381092147226) (lf 14430134423) (lf 14430134423)) (lf 16980549861)) (node (node (lf 954862087519273092) (lf 138550948364346) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622837) (lf 882780299124572168) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 12617121852) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131196)) (node (node (lf 1302559) (lf 9372062974519473537064) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 15973056622) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611234) (lf 8191345268403510935620) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3211535)) (node (node (lf 10773132750418941853700) (lf 135799216635918) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 745551) (lf 127552879132686) (lf 745551) (lf 745551)) (lf 9298240007368016167116) (lf 3293533))) (node (node (node (lf 900803497552822404) (lf 94568469331996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524526761) (lf 990868892963012616) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376104027) (lf 127554087092256) (lf 6376104027) (lf 6376104027)) (lf 8658034793)) (node (node (lf 10805780631) (lf 16644964472) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998078618) (lf 9445732839631948070920) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338081) (lf 15570108496) (lf 6510338081) (lf 6510338081)) (lf 9445881521099734106334)) (node (node (lf 105014166282383) (lf 8265006135112823734324) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691323553) (lf 990899679557025860) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 8560289170271767347292) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 1384489) (lf 120958292688988) (lf 1384489) (lf 1384489)) (node (lf 15906480325) (lf 8191237152325639897102) (lf 15906480325) (lf 15906480325)) (lf 9372026984762366017742) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 10201686040) (lf 1106053) (lf 1106053)) (node (lf 1044936280432255112) (lf 990890334647713818) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 22549241934) (lf 8560009910810986151962) (lf 22549241934) (lf 22549241934)) (lf 1153054011597586608)) (node (node (lf 783713206178758790) (lf 13423149096) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675520925874) (lf 8191047997842755108872) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718556701) (lf 9445615759235775758368) (lf 68725718556701) (lf 68725718556701)) (lf 17114816699)) (node (node (lf 8043618172539877081226) (lf 1026930676673052700) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570745373) (lf 846761401736724506) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 8707746005082144538672) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358904033)) (node (node (lf 53328528793625) (lf 131956429357152) (lf 53328528793625) (lf 53328528793625)) (node (lf 680003) (lf 1153043559793819742) (lf 680003) (lf 680003)) (lf 9150666052578913616040) (lf 3375425))) (node (node (node (lf 13221568645) (lf 16644137080) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 15570722920) (lf 1433647) (lf 1433647)) (node (lf 7852433477) (lf 7231970438291049119770) (lf 7852433477) (lf 7852433477)) (lf 1859763)) (node (node (lf 14295670931) (lf 138550008840236) (lf 14295670931) (lf 14295670931)) (node (lf 2023575) (lf 127552476479496) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 8781695102167609573408) (lf 1826911) (lf 1826911)) (lf 139105067049149)) (node (node (lf 121508719730843) (lf 1135017068535447592) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592303) (lf 1044923083876270112) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971973) (lf 8781532987974186729532) (lf 59930430971973) (lf 59930430971973)) (lf 9482761497348356702400)) (node (node (lf 1008894837821505688) (lf 1144050660901109880) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15503794311) (lf 720654011073822734) (lf 15503794311) (lf 15503794311)) (lf 1639378441399517228) (lf 3178833))) (node (node (node (lf 1171591) (lf 16107765899) (lf 1171591) (lf 1171591)) (node (lf 1071961176731410598) (lf 1062970470351863900) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120885333) (lf 8781641055673546145818) (lf 8120885333) (lf 8120885333)) (lf 16443547829)) (node (node (lf 10268893319) (lf 138551351017536) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 9445615746041636225032) (lf 12416524441) (lf 12416524441)) (node (lf 140202699579551) (lf 129754989428796) (lf 140202699579551) (lf 140202699579551)) (lf 9445872510601273245884)) (node (node (lf 52229017165851) (lf 1080966176693501996) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 990888684440748080) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8560289157077627813956) (lf 1892455) (lf 1892455)) (lf 3391763)) (node (node (lf 10773348927599370633220) (lf 135800424595488) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1695949) (lf 7231916388498450808846) (lf 1695949) (lf 1695949)) (lf 9298226494919463764140) (lf 3318163))) (node (node (node (lf 900812294652502148) (lf 138548935098396) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 106114751766697) (lf 5682236760618164142088) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255168603) (lf 7231916398394055458848) (lf 8255168603) (lf 8255168603)) (lf 1153058410315284712)) (node (node (lf 12416458905) (lf 131954818351128) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026781) (lf 693632417336082446) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321745) (lf 122060555403356) (lf 6510321745) (lf 6510321745)) (lf 9408965512754617893054)) (node (node (lf 122606218076311) (lf 9298167918430513791028) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557171361) (lf 1071964472849842244) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621361843598311464) (lf 8707908158857985982556) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3211569)) (node (node (lf 7046832169) (lf 127552744914995) (lf 7046832169) (lf 7046832169)) (node (lf 15906480269) (lf 9445615749340171108366) (lf 15906480269) (lf 15906480269)) (lf 9372026984762097385646) (lf 3391859))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 89464347826477860678582280) (lf 130851279921262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449862223) (lf 8781641049076476379150) (lf 7449862223) (lf 7449862223)) (lf 141303419363561)) (node (node (lf 1269899) (lf 13423067166) (lf 1269899) (lf 1269899)) (node (lf 1080969475564863656) (lf 8117206978352254140424) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832853147) (lf 8781442900588476366880) (lf 14832853147) (lf 14832853147)) (lf 2056315)) (node (node (lf 32437673631771) (lf 9150548914451132366872) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 882783601685987342) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313249) (lf 130856782774366) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808609)) (node (node (lf 122608365592719) (lf 9298167921729048674362) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115288670369) (lf 129751768203344) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608659625) (lf 9445795937305731367006) (lf 128108608659625) (lf 128108608659625)) (lf 3375413))) (node (node (node (lf 1204359) (lf 12483387450) (lf 1204359) (lf 1204359)) (node (lf 7315365933) (lf 1112518861070893088) (lf 7315365933) (lf 7315365933)) (node (lf 14698586323) (lf 10335420442) (lf 14698586323) (lf 14698586323)) (lf 2007267)) (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (node (lf 1515687) (lf 6936696422425988169736) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 1153009474127659040) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889492573)) (node (node (lf 51131384602653) (lf 7084360464600666636328) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021021) (lf 1044919785341386778) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 1062946276331094064) (lf 15504023779) (lf 15504023779)) (lf 141304224686273)) (node (node (lf 10625612834976808796184) (lf 9150548947436481200212) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1459221259480481796) (lf 1153051256375214188) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8255299691) (lf 3178821))) (node (node (node (lf 1006706695) (lf 109961632899100) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585039) (lf 1044931878560006192) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832804037) (lf 8191237158922709663770) (lf 14832804037) (lf 14832804037)) (lf 8389566517)) (node (node (lf 14295670937) (lf 105565196386356) (lf 14295670937) (lf 14295670937)) (node (lf 4362543145) (lf 792708306576998408) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664121374) (lf 120958090969136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653501)) (node (node (lf 121506840682637) (lf 9150548923247225389096) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228243487) (lf 12617613372) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132963) (lf 8781695117560772362300) (lf 130307766132963) (lf 130307766132963)) (lf 3178761)) (node (node (lf 1335331) (lf 12013600776) (lf 1335331) (lf 1335331)) (node (lf 126458200129670) (lf 8781370833098833657870) (lf 126458200129670) (lf 126458200129670)) (lf 139104127639781) (lf 3342673))) (node (node (node (lf 1188963496369373188) (lf 136355548954691) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450033) (lf 693631317556019208) (lf 1450033) (lf 1450033)) (node (lf 8120967253) (lf 8781713113267584204826) (lf 8120967253) (lf 8120967253)) (lf 974935)) (node (node (lf 14429708439) (lf 16107880534) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751533025091634) (lf 1071931485487497224) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1843297) (lf 122058944790596) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894)) (node (node (lf 52231030431759) (lf 1026930677881012270) (lf 52231030431759) (lf 52231030431759)) (node (lf 70922862567457) (lf 882808890453426236) (lf 70922862567457) (lf 70922862567457)) (node (lf 15638257891) (lf 1062970465587003472) (lf 15638257891) (lf 15638257891)) (lf 3211553)) (node (node (lf 11342766215) (lf 135801498337328) (lf 11342766215) (lf 11342766215)) (node (lf 1925327) (lf 8781442890692871716878) (lf 1925327) (lf 1925327)) (lf 13503516619794991923246) (lf 3211625)))) (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 101716705222793) (lf 16577052686) (lf 101716705222793) (lf 101716705222793)) (node (lf 1958095) (lf 8707908115977032499214) (lf 1958095) (lf 1958095)) (lf 132507057856689)) (node (node (lf 918828892453707914) (lf 136350046027806) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482931) (lf 8781289765007005958152) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 8781496943784004911136) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 102815008792731) (lf 8264898035527627112476) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 1044913188271620110) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 130857722298476) (lf 70925010214945) (lf 70925010214945)) (lf 70926889394241)) (node (node (lf 8191210140627843104910) (lf 131954818678848) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7121298999747529801888) (lf 1044956069225103452) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 136904835899593) (lf 3408183))) (node (node (node (lf 1335443) (lf 14362435670) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 16577429564) (lf 130304812884109) (lf 130304812884109)) (node (lf 981902380739747986) (lf 129752707727386) (lf 981902380739747986) (lf 981902380739747986)) (lf 2023651)) (node (node (lf 1728659) (lf 98967589650476) (lf 1728659) (lf 1728659)) (node (lf 1466535) (lf 9445453616455050592264) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 8781641058972081029152) (lf 139103053717661) (lf 139103053717661)) (lf 68726792364093)) (node (node (lf 103914654638235) (lf 900825489865179176) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 10738565152) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504007331) (lf 8781641067768174051376) (lf 15504007331) (lf 15504007331)) (lf 141303956119745)) (node (node (lf 10625756967207516209176) (lf 1117024664016584800) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1026937276964864197) (lf 7231817309306648477710) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040943843) (lf 3293509))) (node (node (node (lf 2617368583) (lf 131952939196460) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 990895284127760444) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 999883785980477466) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 954862087519273106) (lf 105565599039546) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953526453) (lf 7231970428395444469768) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 130853695766576) (lf 140202833862871) (lf 140202833862871)) (lf 139104664395965)) (node (node (lf 14832607389) (lf 9371954888128416448552) (lf 14832607389) (lf 14832607389)) (node (lf 12953575583) (lf 14899314782) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132933) (lf 1062957271447371844) (lf 130307766132933) (lf 130307766132933)) (lf 3293449)) (node (node (lf 6778331171) (lf 1071931485487259656) (lf 6778331171) (lf 6778331171)) (node (lf 15638012041) (lf 9530114062) (lf 15638012041) (lf 15638012041)) (lf 139104396091565) (lf 3195229))) (node (node (node (lf 110512261111941) (lf 125354526933016) (lf 110512261111941) (lf 110512261111941)) (node (lf 1369121227842879528) (lf 846753704886894600) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1549291054145634328) (lf 10738073632) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2023639)) (node (node (lf 1677910025) (lf 16107995236) (lf 1677910025) (lf 1677910025)) (node (lf 1126004373065261234) (lf 9445723832432693313544) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051105) (lf 140750642741316) (lf 53332690051105) (lf 53332690051105)) (lf 141304358887615)) (node (node (lf 122606352326811) (lf 1144046258425413678) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228421268288241696) (lf 1062952875548573756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504007335) (lf 1153043558988234832) (lf 15504007335) (lf 15504007335)) (lf 3326241)) (node (node (lf 11745419399) (lf 135802840514628) (lf 11745419399) (lf 11745419399)) (node (lf 1925259) (lf 8781496933888400261134) (lf 1925259) (lf 1925259)) (lf 132507192058031) (lf 3244397)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 828759099802173576) (lf 12013748250) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16040714383) (lf 87971265249306) (lf 16040714383) (lf 16040714383)) (lf 1085498367919587504)) (node (node (lf 9961593097067773902854) (lf 98967321215016) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482805) (lf 6936669400828223897608) (lf 1482805) (lf 1482805)) (node (lf 51133398294557) (lf 8560172043696106668064) (lf 51133398294557) (lf 51133398294557)) (lf 16980598971)) (node (node (lf 8043492070650799079562) (lf 1080962877084827676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33538661785629) (lf 720660612170121242) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474209) (lf 8117450194722365145136) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002337)) (node (node (lf 35736342749213) (lf 1117024661869101120) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933327044768) (lf 1044957168736731230) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9150666052579048063144) (lf 3522875))) (node (node (node (lf 565253) (lf 1966091) (lf 565253) (lf 565253)) (node (lf 1062952877965025420) (lf 14764703795) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 51132995625029) (lf 8117360110635189665818) (lf 51132995625029) (lf 51132995625029)) (lf 2056403)) (node (node (lf 14295441555) (lf 123156845821996) (lf 14295441555) (lf 14295441555)) (node (lf 2023615) (lf 9127460872) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811278492) (lf 8781650066171335786528) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768189)) (node (node (lf 14832345243) (lf 954873083440300072) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808193998979228) (lf 87970326118432) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430972003) (lf 8781695110963702595632) (lf 59930430972003) (lf 59930430972003)) (lf 9482770506747171569856)) (node (node (lf 106113677893785) (lf 9372063005305799114848) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276964839556) (lf 87970459942926) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 68726792478821) (lf 3244363))) (node (node (node (lf 1122439) (lf 123158724870155) (lf 1122439) (lf 1122439)) (node (lf 131403384938639) (lf 120958292295760) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038103) (lf 8191345245313766752282) (lf 14967038103) (lf 14967038103)) (lf 16980549845)) (node (node (lf 2080579607) (lf 123158187999296) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 8117450172732132589576) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 120958896275516) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345000124)) (node (node (lf 18144022454295) (lf 9372080988917983051816) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325179) (lf 17181016192) (lf 17114325179) (lf 17114325179)) (node (lf 1062977070778040516) (lf 8560280149878373056580) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3244303)) (node (node (lf 10773348927599370633250) (lf 98416626597914) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 876623) (lf 129751902421006) (lf 876623) (lf 876623)) (lf 9298240007368016167084) (lf 3342685))) (node (node (node (lf 900812293645844612) (lf 102265050841116) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751783085) (lf 999876092217769992) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255152219) (lf 129753110380576) (lf 8255152219) (lf 8255152219)) (lf 141303956283625)) (node (node (lf 10268893321) (lf 16913399932) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 8781695088973470040072) (lf 1548349) (lf 1548349)) (node (lf 70925010329681) (lf 15838576720) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106302)) (node (node (lf 122606352326799) (lf 1080969475765305396) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197744817) (lf 999906878811783236) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 8707863122861712195676) (lf 66527500755045) (lf 66527500755045)) (lf 3375401)) (node (node (lf 2751782921) (lf 122055186694195) (lf 2751782921) (lf 2751782921)) (node (lf 13758931085) (lf 8560172033800502018062) (lf 13758931085) (lf 13758931085)) (lf 9372026984762366017710) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 10470121500) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1062947928685772826) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 8707583863400931000346) (lf 184724396580942) (lf 184724396580942)) (lf 1007715)) (node (node (lf 927828394254614662) (lf 123156577386536) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 516135) (lf 8559982879317617229832) (lf 516135) (lf 516135)) (node (lf 12839492374438441861204) (lf 990879885126402080) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846250171)) (node (node (lf 1286173) (lf 1135039057962696732) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919622172) (lf 882790198755754010) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140752589668512) (lf 8781532981377116962864) (lf 140752589668512) (lf 140752589668512)) (lf 141304224751857)) (node (node (lf 53330676293663) (lf 1135030264822464608) (lf 53330676293663) (lf 53330676293663)) (node (lf 811075) (lf 1062977064804384872) (lf 811075) (lf 811075)) (lf 1925227) (lf 3408193))) (node (node (node (lf 1155205) (lf 16912572540) (lf 1155205) (lf 1155205)) (node (lf 61026184060967) (lf 15839158380) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330785989) (lf 8117414153830718210074) (lf 121510330785989) (lf 121510330785989)) (lf 1728691)) (node (node (lf 10537345157) (lf 13423198254) (lf 10537345157) (lf 10537345157)) (node (lf 9076653869361316282518) (lf 129751499767816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690034719) (lf 8781713116566119088160) (lf 53332690034719) (lf 53332690034719)) (lf 141304224719085)) (node (node (lf 10805813389) (lf 7896161319033439420456) (lf 10805813389) (lf 10805813389)) (node (lf 4362592287) (lf 1062937482385784864) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 9445615774628938547260) (lf 7315726437) (lf 7315726437)) (lf 3195139)) (node (node (lf 8265006124671624773784) (lf 1144052859924365436) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503908999) (lf 8117288046444081840142) (lf 15503908999) (lf 15503908999)) (lf 13429788191944845590572) (lf 3211601))) (node (node (node (lf 1237127) (lf 131956428505099) (lf 1237127) (lf 1237127)) (node (lf 1071953480082833550) (lf 1112518865097424988) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167513) (lf 8560289133987883630618) (lf 5839167513) (lf 5839167513)) (lf 16443416757)) (node (node (lf 14429659287) (lf 15034024032) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 990866690986868744) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194702) (lf 130854501072956) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2089087)) (node (node (lf 18144022421519) (lf 1008916279237279788) (lf 18144022421519) (lf 18144022421519)) (node (lf 1581121) (lf 999895883695505456) (lf 1581121) (lf 1581121)) (node (lf 13208400238713586335782) (lf 8707863109667572662340) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3162395)) (node (node (lf 1368103) (lf 1146931) (lf 1368103) (lf 1368103)) (node (lf 1794253) (lf 8117360104038119899150) (lf 1794253) (lf 1794253)) (lf 9298240007367613317292) (lf 3342687))) (node (node (node (lf 122891) (lf 92369580261406) (lf 122891) (lf 122891)) (node (lf 132503030833321) (lf 78074452492296) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 792721500716531744) (lf 6376087579) (lf 6376087579)) (lf 9445854497302812360888)) (node (node (lf 12416393353) (lf 7896161310237346398232) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311931) (lf 720654015100354574) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838173) (lf 129757136912476) (lf 8657838173) (lf 8657838173)) (lf 2105473)) (node (node (lf 105014032031887) (lf 1135039059573309492) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197728441) (lf 1153029266142658628) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621361843598295080) (lf 8781695135152958406748) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3244337)) (node (node (lf 3825541129) (lf 127552745037928) (lf 3825541129) (lf 3825541129)) (node (lf 1062970472097415308) (lf 990869989521752078) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9372022478413690945710) (lf 3539315))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 97318121824393) (lf 135805659086958) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989263) (lf 8560289127390813863950) (lf 6375989263) (lf 6375989263)) (lf 132507192074417)) (node (node (lf 774704907278172292) (lf 123155906297886) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 434227) (lf 8190993954647226564616) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 7231970441589584003104) (lf 14967070931) (lf 14967070931)) (lf 8523849851)) (node (node (lf 85232590831888008332066826) (lf 9150593950447406153752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860061) (lf 78074721468430) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838161) (lf 129757942218856) (lf 8657838161) (lf 8657838161)) (lf 70927023808577)) (node (node (lf 7010483411371519295630) (lf 1135039059975962682) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197695665) (lf 130851279847504) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789404873) (lf 9445795942803289505896) (lf 132506789404873) (lf 132506789404873)) (lf 3391797))) (node (node (node (lf 1335431) (lf 12886040640) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 1112519960582537248) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 120956614574106) (lf 14698602707) (lf 14698602707)) (lf 2007251)) (node (node (lf 10109185075051814371347) (lf 138549740404776) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1515671) (lf 720650712538939400) (lf 1515671) (lf 1515671)) (node (lf 139103053766869) (lf 8191345248612301635616) (lf 139103053766869) (lf 139103053766869)) (lf 70926889492541)) (node (node (lf 10478164998020239958042) (lf 7084387486198430908456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139101174472885) (lf 1062934183850901530) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772459235) (lf 1071953475720052784) (lf 15772459235) (lf 15772459235)) (lf 141304224555201)) (node (node (lf 10625756950164884652056) (lf 9150593983432754987092) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11953940565910645915652) (lf 1153052355886841966) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040960235) (lf 3195205))) (node (node (node (lf 1543577607) (lf 1116979578335592478) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567662002214) (lf 1071953475719815216) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 8560172040397571784730) (lf 16443482325) (lf 16443482325)) (lf 7852564533)) (node (node (lf 14295670941) (lf 123157382692916) (lf 14295670941) (lf 14295670941)) (node (lf 4362543129) (lf 8117360100739585015816) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424395685918) (lf 122057602613296) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224522429)) (node (node (lf 121508719763613) (lf 1080987067146305576) (lf 121508719763613) (lf 121508719763613)) (node (lf 8523341871) (lf 13154484292) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425541) (lf 990899676335702084) (lf 128108474425541) (lf 128108474425541)) (lf 3211529)) (node (node (lf 319523) (lf 74772159815688) (lf 319523) (lf 319523)) (node (lf 126458200178822) (lf 96766553096206) (lf 126458200178822) (lf 126458200178822)) (lf 139104127639725) (lf 3424599))) (node (node (node (lf 1188972292462395396) (lf 1144050654123114616) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941189365801) (lf 720652915320291336) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510256153) (lf 96767761055776) (lf 6510256153) (lf 6510256153)) (lf 2040055)) (node (node (lf 14429642887) (lf 125359358771296) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 8191345235418162102280) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338141) (lf 127556503011396) (lf 6510338141) (lf 6510338141)) (lf 115457138711701987074490430)) (node (node (lf 88521357615255) (lf 131954818531374) (lf 88521357615255) (lf 88521357615255)) (node (lf 70922862534705) (lf 990895281510514748) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040927463) (lf 1071977664975962192) (lf 16040927463) (lf 16040927463)) (lf 3244321)) (node (node (lf 15503532199) (lf 103363488743475) (lf 15503532199) (lf 15503532199)) (node (lf 1695883) (lf 7231970431693979353102) (lf 1695883) (lf 1695883)) (lf 13503584176538449985582) (lf 3309929)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 128105521225897) (lf 882783596854009870) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695887) (lf 8781695092272004923406) (lf 1695887) (lf 1695887)) (lf 141303419347121)) (node (node (lf 7527046286980775231620) (lf 138549069316126) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1532083) (lf 9445372551661757775880) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 882793493264105504) (lf 16846119067) (lf 16846119067)) (lf 17114833147)) (node (node (lf 120407194837147) (lf 1080958479038251036) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221912093) (lf 1062927586781134862) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490653) (lf 140753327095916) (lf 141302345490653) (lf 141302345490653)) (lf 70926620958785)) (node (node (lf 8191210140627843072142) (lf 1080987068756918336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445602264933595545776) (lf 1062970467734618204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136905372803273) (lf 3424567))) (node (node (node (lf 729663413244969092) (lf 15033524320) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 103365905588364) (lf 13154803780) (lf 103365905588364) (lf 103365905588364)) (node (lf 1744981) (lf 130852219371546) (lf 1744981) (lf 1744981)) (lf 2023635)) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 96766150443016) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 9445723845626832846880) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672658419772)) (node (node (lf 121506840682651) (lf 8265006128515753967656) (lf 121506840682651) (lf 121506840682651)) (node (lf 7084401006900703232156) (lf 792721504743063584) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772442787) (lf 8560289146082511536176) (lf 15772442787) (lf 15772442787)) (lf 141303419248833)) (node (node (lf 123705863954589) (lf 1135039062526099552) (lf 123705863954589) (lf 123705863954589)) (node (lf 954875284611965060) (lf 8559982882616152113166) (lf 954875284611965060) (lf 954875284611965060)) (lf 16846282987) (lf 3342661))) (node (node (node (lf 9597689991) (lf 1008911878976176192) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155279) (lf 107764152664132) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104422856248672278) (lf 1044919782925271066) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114389)) (node (node (lf 954862087250788484) (lf 123157785346106) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416622761) (lf 8560136001704948105224) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 140749300564016) (lf 123710025162911) (lf 123710025162911)) (lf 139104127525053)) (node (node (lf 121508719730829) (lf 1080989266169593896) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114341567) (lf 15570403432) (lf 17114341567) (lf 17114341567)) (node (lf 134705812644037) (lf 1071964470836330564) (lf 134705812644037) (lf 134705812644037)) (lf 3326217)) (node (node (lf 6778363945) (lf 1071931486091722760) (lf 6778363945) (lf 6778363945)) (node (lf 128106595131529) (lf 120955809267726) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590573) (lf 3244381))) (node (node (node (lf 110512261243017) (lf 16107372568) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474381430828) (lf 882782501905924104) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1549304248956272664) (lf 120957017227296) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2039929)) (node (node (lf 2214797321) (lf 138553766936676) (lf 2214797321) (lf 2214797321)) (node (lf 9224227824150620029082) (lf 8707863076682223829000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338129) (lf 14764703824) (lf 6510338129) (lf 6510338129)) (lf 141304358756543)) (node (node (lf 88521357582479) (lf 8264979113515059462196) (lf 88521357582479) (lf 88521357582479)) (node (lf 96718788228421268019740704) (lf 1071960074803331132) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 1062977062656868432) (lf 16040911015) (lf 16040911015)) (lf 3195173)) (node (node (lf 15503581351) (lf 12013633616) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398220938) (lf 882783597659455502) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 131407411994799) (lf 3260781)))) (node (node (node (node (lf 548883) (lf 3277185) (lf 548883) (lf 548883)) (node (lf 1044936280432255142) (lf 846775146571595802) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 184724396580942) (lf 7231844337501482516506) (lf 184724396580942) (lf 184724396580942)) (lf 1153054011731837104)) (node (node (lf 9961593105863866925062) (lf 102265856147496) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11363716799950966136882) (lf 7231817306008113594376) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718605853) (lf 8707745996286051516448) (lf 68725718605853) (lf 68725718605853)) (lf 17114816747)) (node (node (lf 8043618172539944263818) (lf 1080966175619760156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810925) (lf 10335911962) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589668572) (lf 8191237171017337569328) (lf 140752589668572) (lf 140752589668572)) (lf 141304359002305)) (node (node (lf 53328528793629) (lf 1135039060378615872) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602263833815416992) (lf 1062971567246245982) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8855486620552901755048) (lf 3277117))) (node (node (node (lf 9463472261) (lf 1966219) (lf 9463472261) (lf 9463472261)) (node (lf 129754989961356) (lf 14765416540) (lf 129754989961356) (lf 129754989961356)) (node (lf 6241820741) (lf 8191147086930162090010) (lf 6241820741) (lf 6241820741)) (lf 2056371)) (node (node (lf 12147990675) (lf 125355869110316) (lf 12147990675) (lf 12147990675)) (node (lf 1368215) (lf 120955406614536) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 9445732852826087604256) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139105067180253)) (node (node (lf 103914386186381) (lf 1026930677478359080) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 990879888347725856) (lf 1564735) (lf 1564735)) (node (lf 7315693667) (lf 8117450201319434911804) (lf 7315693667) (lf 7315693667)) (lf 9482770506746634698944)) (node (node (lf 123708011454621) (lf 9372081019704308629600) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503843529) (lf 6493974567954688507918) (lf 15503843529) (lf 15503843529)) (lf 1639378441399517284) (lf 3293515))) (node (node (node (lf 10134610055) (lf 123158725222496) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 129754385449040) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951382) (lf 8560280126788628873242) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549813)) (node (node (lf 10268893331) (lf 125357211287616) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 8191237149027105013768) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 122058407919676) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513899808129212)) (node (node (lf 18144022454287) (lf 1080959579623637036) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819226783) (lf 882802293383659568) (lf 12819226783) (lf 12819226783)) (node (lf 1099005867797004484) (lf 8707854102468317904964) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3260687)) (node (node (lf 10773348923201055637508) (lf 135800021942298) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 876635) (lf 130851414065166) (lf 876635) (lf 876635)) (lf 8855504637150434525356) (lf 3162463))) (node (node (node (lf 7379454317793297612932) (lf 105563585773596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030849709) (lf 1044912088491556872) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869851) (lf 130852622024736) (lf 6241869851) (lf 6241869851)) (lf 136905641238713)) (node (node (lf 88520954929289) (lf 17047617662) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026805) (lf 9445777875628221857800) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332689952801) (lf 15972810832) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099733975230)) (node (node (lf 122608365609119) (lf 1026930678283665460) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197744801) (lf 1044942875085570116) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500738601) (lf 8781650099156684619868) (lf 66527500738601) (lf 66527500738601)) (lf 3440943)) (node (node (lf 57727112241161) (lf 122057804316766) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611405) (lf 8707745986390446866446) (lf 15906611405) (lf 15906611405)) (lf 8855513644349823500462) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 10604339230) (lf 1204357) (lf 1204357)) (node (lf 4094042157) (lf 12013797408) (lf 4094042157) (lf 4094042157)) (node (lf 184724396580942) (lf 96767358402586) (lf 184724396580942) (lf 184724396580942)) (lf 111830139851395718072385586)) (node (node (lf 927837190347636870) (lf 125355600674856) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93696104730989123072213014) (lf 8707556831907562078216) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 999887084515360800) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16846119099)) (node (node (lf 33537319477275) (lf 8265006123018195828766) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399665325) (lf 84671791235098) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589652128) (lf 990888681219424304) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751841)) (node (node (lf 35736342732825) (lf 1135032463845720164) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 1071984264059142248) (lf 1613893) (lf 1613893)) (lf 7449976939) (lf 3440961))) (node (node (node (lf 13221601413) (lf 17046790270) (lf 13221601413) (lf 13221601413)) (node (lf 61027123601455) (lf 15972810803) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832804051) (lf 8560136011600552755226) (lf 14832804051) (lf 14832804051)) (lf 9224480056518695862450)) (node (node (lf 12147990681) (lf 123156980039726) (lf 12147990681) (lf 12147990681)) (node (lf 1515577) (lf 130851011411976) (lf 1515577) (lf 1515577)) (node (lf 69825364451359) (lf 103365904662576) (lf 69825364451359) (lf 69825364451359)) (lf 141304224719069)) (node (node (lf 12684894365) (lf 8265096200508301541416) (lf 12684894365) (lf 12684894365)) (node (lf 8523358271) (lf 1071944681640542240) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 8560280145480326545468) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 1008911880453079196) (lf 98415687041032) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126458200178888) (lf 8191075022739054264334) (lf 126458200178888) (lf 126458200178888)) (lf 1639378441399468076) (lf 3244369))) (node (node (node (lf 1368199) (lf 131956428505155) (lf 1368199) (lf 1368199)) (node (lf 1071961176731410574) (lf 1062971569863491678) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120967255) (lf 8707863086577828479002) (lf 8120967255) (lf 8120967255)) (lf 991351)) (node (node (lf 10671546515) (lf 15302459492) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 999873890375827464) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 140750105870396) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023726687)) (node (node (lf 52229017165839) (lf 131954818514988) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222010401) (lf 1044931879969292336) (lf 35738222010401) (lf 35738222010401)) (node (lf 13208400242012188368934) (lf 8781650085962545086532) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3195163)) (node (node (lf 3154452519) (lf 1466508) (lf 3154452519) (lf 3154452519)) (node (lf 1925325) (lf 8191147080333092323342) (lf 1925325) (lf 1925325)) (lf 1957999) (lf 3359079))) (node (node (node (lf 221195) (lf 94568603549726) (lf 221195) (lf 221195)) (node (lf 8855301943827497320616) (lf 6493893499862860808200) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967087323) (lf 8117360113933724549152) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284664)) (node (node (lf 101715631349897) (lf 8265096191712208519192) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064504365) (lf 9530605582) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321697) (lf 130856648556636) (lf 6510321697) (lf 6510321697)) (lf 70927023841401)) (node (node (lf 122606218076303) (lf 8265006138411358617658) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557105825) (lf 120955675050064) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789404901) (lf 8781713149551467921500) (lf 132506789404901) (lf 132506789404901)) (lf 3260721)) (node (node (lf 7046766601) (lf 129751768203315) (lf 7046766601) (lf 7046766601)) (node (lf 6376005711) (lf 8191345238716696985614) (lf 6376005711) (lf 6376005711)) (lf 132507192107241) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 128104984289447) (lf 806229005224329230) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731087) (lf 8707863079980758712334) (lf 7449731087) (lf 7449731087)) (lf 141303419363505)) (node (node (lf 918820095354028164) (lf 125354929586206) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 483379) (lf 8559928836122088685576) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 8117414157129253093408) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 85232590957988797898440714) (lf 7084306414808068325404) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221977645) (lf 990869992743075854) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510223393) (lf 130857453863016) (lf 6510223393) (lf 6510223393)) (lf 70927023611969)) (node (node (lf 8191075032088930599054) (lf 1008916280579457088) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695649) (lf 140746884644944) (lf 141300197695649) (lf 141300197695649)) (lf 132506789404841) (lf 3522869))) (node (node (node (lf 1204363) (lf 1638539) (lf 1204363) (lf 1204363)) (node (lf 130304812916909) (lf 12013928496) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 122056126218266) (lf 14430134419) (lf 14430134419)) (lf 2007219)) (node (node (lf 1237139) (lf 139649252048936) (lf 1237139) (lf 1237139)) (node (lf 2023609) (lf 8191075019440519381000) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 8560280130087163756576) (lf 139103322218709) (lf 139103322218709)) (lf 70926889361469)) (node (node (lf 10805813403) (lf 900822191330246696) (lf 10805813403) (lf 10805813403)) (node (lf 106115557073053) (lf 1071941383105658906) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789603) (lf 8191345257408394657840) (lf 15369789603) (lf 15369789603)) (lf 141303956250849)) (node (node (lf 10625756967207516225564) (lf 9150593984532266614870) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 117111747322053) (lf 84671925010446) (lf 117111747322053) (lf 117111747322053)) (lf 15906726115) (lf 3227973))) (node (node (node (lf 2617319431) (lf 1134993976845107230) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 1071953476324278320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416773) (lf 8781532969282489057306) (lf 16443416773) (lf 16443416773)) (lf 7852433461)) (node (node (lf 810733705035399300) (lf 16107601972) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120705081) (lf 8191147077034557440008) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195735) (lf 127555160834096) (lf 123710025195735) (lf 123710025195735)) (lf 139104664527069)) (node (node (lf 12684861581) (lf 9150593959243499175976) (lf 12684861581) (lf 12684861581)) (node (lf 12953575611) (lf 1146960) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681093) (lf 999906875724660804) (lf 130307497681093) (lf 130307497681093)) (lf 3227913)) (node (node (lf 15235080355) (lf 74774777298952) (lf 15235080355) (lf 15235080355)) (node (lf 15638012101) (lf 103363622961166) (lf 15638012101) (lf 15638012101)) (lf 139104396091621) (lf 3227993))) (node (node (node (lf 1188972293469052934) (lf 13423018008) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 35737416622121) (lf 9396355080) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120868889) (lf 103364830920736) (lf 8120868889) (lf 8120868889)) (lf 2089207)) (node (node (lf 7895918115861830975622) (lf 16107962464) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001394393243) (lf 8560280116893024223240) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690051153) (lf 129755526299716) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985967)) (node (node (lf 88521357615247) (lf 1080980470479093806) (lf 88521357615247) (lf 88521357615247)) (node (lf 70922862469153) (lf 999902480765272124) (lf 70922862469153) (lf 70922862469153)) (node (lf 15638257831) (lf 1153042459476590672) (lf 15638257831) (lf 15638257831)) (lf 3277089)) (node (node (lf 11745419427) (lf 103363489226812) (lf 11745419427) (lf 11745419427)) (node (lf 1925339) (lf 8117414147233648443406) (lf 1925339) (lf 1925339)) (lf 13503584176538181550126) (lf 3178861)))) (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (node (lf 128104984289417) (lf 882783600276701198) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040845519) (lf 9445777878926756741134) (lf 16040845519) (lf 16040845519)) (lf 141303419314353)) (node (node (lf 1171471) (lf 94569274638376) (lf 1171471) (lf 1171471)) (node (lf 1466531) (lf 84671522357256) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675162) (lf 8117450185926272122912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599019)) (node (node (lf 120407194820755) (lf 8264925057125391384604) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311917) (lf 1071934786035892238) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212065) (lf 7231970450385677025328) (lf 123710025212065) (lf 123710025212065)) (lf 14167680482238421467232)) (node (node (lf 8191210140077751713934) (lf 9298167925027583557696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9445602264933595545760) (lf 1071977666989375580) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132506789159081) (lf 3522871))) (node (node (node (lf 73733) (lf 15033172035) (lf 73733) (lf 73733)) (node (lf 129754989985965) (lf 1466448) (lf 129754989985965) (lf 129754989985965)) (node (lf 6241820755) (lf 7231916395095520575514) (lf 6241820755) (lf 6241820755)) (lf 2023603)) (node (node (lf 10537345171) (lf 105564659515436) (lf 10537345171) (lf 10537345171)) (node (lf 1564839) (lf 103363220307976) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 8560289137286418513952) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792889672658288700)) (node (node (lf 10537361549) (lf 9150449844055423057960) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808194401697948) (lf 846764700271607840) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1053968771944571042) (lf 8781650074967428808752) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9482770506747171700960)) (node (node (lf 106113677910169) (lf 1144046261780856928) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026932878649892996) (lf 8707556835206096961550) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1126030764565946594) (lf 3162443))) (node (node (node (lf 10134560903) (lf 1116998270033264704) (lf 10134560903) (lf 10134560903)) (node (lf 131404458762415) (lf 135802840023108) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038163) (lf 1062934181703188506) (lf 14967038163) (lf 14967038163)) (lf 16712114357)) (node (node (lf 954862087519223940) (lf 16107651130) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622745) (lf 8781496930589865377800) (lf 12416622745) (lf 12416622745)) (node (lf 123710025097375) (lf 107764756545596) (lf 123710025097375) (lf 123710025097375)) (lf 9445872513900345131228)) (node (node (lf 8117414157133615939724) (lf 9298275998224501112872) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 15838838892) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079493) (lf 1153029265336959044) (lf 134706081079493) (lf 134706081079493)) (lf 3162383)) (node (node (lf 6778429481) (lf 98415821291534) (lf 6778429481) (lf 6778429481)) (node (lf 127556839309448) (lf 122055320911886) (lf 127556839309448) (lf 127556839309448)) (lf 130307497500845) (lf 3277149))) (node (node (node (lf 756688309476966532) (lf 92369446043676) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474381414440) (lf 76974941405192) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1794139) (lf 122056528871456) (lf 1794139) (lf 1794139)) (lf 8121131113)) (node (node (lf 3825410057) (lf 139653278580836) (lf 3825410057) (lf 3825410057)) (node (lf 1126003273486450842) (lf 8781650052977196253192) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838175) (lf 14898937936) (lf 8657838175) (lf 8657838175)) (lf 140204578824415)) (node (node (lf 122606352326807) (lf 1080966177230372916) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691421857) (lf 107761535418436) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 1071986461069115472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227941)) (node (node (lf 15503515783) (lf 16577036368) (lf 15503515783) (lf 15503515783)) (node (lf 14832738501) (lf 8117450176030667472910) (lf 14832738501) (lf 14832738501)) (lf 140203773452463) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309953) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957384) (lf 882803943590625306) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 184724396580942) (lf 720660608143589402) (lf 184724396580942) (lf 184724396580942)) (lf 1153054011731804336)) (node (node (lf 9961593105864873598986) (lf 105564391079976) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685090997) (lf 693629114774667272) (lf 12685090997) (lf 12685090997)) (node (lf 68725987057749) (lf 8781532972581023940640) (lf 68725987057749) (lf 68725987057749)) (lf 17114816731)) (node (node (lf 8043618171440365453450) (lf 9297996768450533867548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 792718206208180250) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709958095008) (lf 8560172052492199690288) (lf 123709958095008) (lf 123709958095008)) (lf 141304358969585)) (node (node (lf 35736342749209) (lf 1144046259633373248) (lf 35736342749209) (lf 35736342749209)) (node (lf 565315) (lf 1071978766501003358) (lf 565315) (lf 565315)) (lf 9150666052579047833768) (lf 3350935))) (node (node (node (lf 1122437) (lf 1966147) (lf 1122437) (lf 1122437)) (node (lf 1062952877965025420) (lf 16577691740) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7852499029) (lf 8560081968405024210970) (lf 7852499029) (lf 7852499029)) (lf 1859795)) (node (node (lf 14295474323) (lf 16107536428) (lf 14295474323) (lf 14295474323)) (node (lf 2023591) (lf 122054918258696) (lf 2023591) (lf 2023591)) (node (lf 9298167940976408625308) (lf 8707908125872637149216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139105067180221)) (node (node (lf 121506572230797) (lf 131954818482216) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592315) (lf 999887087602483232) (lf 4362592315) (lf 4362592315)) (node (lf 6778806341) (lf 8560172059089269456956) (lf 6778806341) (lf 6778806341)) (lf 9482770504547611443392)) (node (node (lf 864779649745649816) (lf 1135043461646352504) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 14430052487) (lf 7231844330904412749838) (lf 14430052487) (lf 14430052487)) (lf 1639370194860933164) (lf 3342667))) (node (node (node (lf 11208351879) (lf 123158724870211) (lf 11208351879) (lf 11208351879)) (node (lf 855780697969049742) (lf 999920075568562268) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510272597) (lf 8707854079378573721626) (lf 6510272597) (lf 6510272597)) (lf 16443547861)) (node (node (lf 10671562903) (lf 16107700288) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 8560172030501967134728) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612319) (lf 127555966140476) (lf 140202699612319) (lf 140202699612319)) (lf 9335178535360133824700)) (node (node (lf 34636831121435) (lf 1080962878158569516) (lf 34636831121435) (lf 34636831121435)) (node (lf 17114325167) (lf 96766419140656) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611204) (lf 8781641078763290329156) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3326223)) (node (node (lf 10773348927599370584068) (lf 87970325880864) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 12175328519692063621130) (lf 140747018862606) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 9298240007368015970476) (lf 3211615))) (node (node (node (lf 900812294652502150) (lf 123155772080156) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030849705) (lf 1071933686255829000) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087635) (lf 140748226822176) (lf 6376087635) (lf 6376087635)) (lf 141303956185273)) (node (node (lf 10805780617) (lf 1080958478769815576) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026797) (lf 8781713103371979554824) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329633) (lf 17180917840) (lf 70925010329633) (lf 70925010329633)) (lf 9445881518900173848766)) (node (node (lf 87421577519247) (lf 131954818580532) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557171377) (lf 1062957273595084868) (lf 106115557171377) (lf 106115557171377)) (node (lf 1621353597059760168) (lf 9445732885811436437596) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3178801)) (node (node (lf 3288670217) (lf 135804585345118) (lf 3288670217) (lf 3288670217)) (node (lf 14832738445) (lf 8781532962685419290638) (lf 14832738445) (lf 14832738445)) (lf 9372026984762365821102) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 11275427880) (lf 1335429) (lf 1335429)) (node (lf 7315267629) (lf 1112510064977739808) (lf 7315267629) (lf 7315267629)) (node (lf 22549364817) (lf 103364428267546) (lf 22549364817) (lf 22549364817)) (lf 2023669)) (node (node (lf 927837191354310794) (lf 126455112319016) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1515699) (lf 9445426594857286320136) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861148) (lf 1044923081460154400) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2072701)) (node (node (lf 51129505521691) (lf 1008916278297755678) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021045) (lf 990876589812842522) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040483) (lf 999895880608383024) (lf 6913040483) (lf 6913040483)) (lf 141304224751809)) (node (node (lf 53330676293661) (lf 136355549610104) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459221260487139394) (lf 1153049057351958632) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7315742819) (lf 3522881))) (node (node (node (lf 1613957) (lf 1008889885857349643) (lf 1613957) (lf 1613957)) (node (lf 61026184060943) (lf 135801497845808) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916741) (lf 8781496940485470027802) (lf 14295916741) (lf 14295916741)) (lf 8121131093)) (node (node (lf 14295474329) (lf 16107552814) (lf 14295474329) (lf 14295474329)) (node (lf 4362543157) (lf 140746616209416) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664186958) (lf 107763951239216) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719037)) (node (node (lf 14832378013) (lf 9150539916047970631720) (lf 14832378013) (lf 14832378013)) (node (lf 4228341791) (lf 1153009474933358624) (lf 4228341791) (lf 4228341791)) (node (lf 7852630117) (lf 8781641074365243818044) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 1008911880453079192) (lf 806222407751811080) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117661570236550) (lf 8560009904213916385294) (lf 117661570236550) (lf 117661570236550)) (lf 139104396091627) (lf 3260753))) (node (node (node (lf 1122313) (lf 1117015862219309152) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 1112518865231642718) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510272537) (lf 8781650062872800903194) (lf 6510272537) (lf 6510272537)) (lf 1040503)) (node (node (lf 14429642899) (lf 1966280) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 1044909887320621064) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161129118) (lf 13153992772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 115457138711704186634747998)) (node (node (lf 52228882915343) (lf 1080989266438029356) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221944865) (lf 1062946278478807088) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400242012121219110) (lf 999920069864292432) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391773)) (node (node (lf 11342766243) (lf 1146999) (lf 11342766243) (lf 11342766243)) (node (lf 1679499) (lf 8560081961807954444302) (lf 1679499) (lf 1679499)) (lf 69826438324271) (lf 3408231))) (node (node (node (lf 1155211) (lf 98966650126366) (lf 1155211) (lf 1155211)) (node (lf 1080969475564880044) (lf 6936615357632695353352) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832853203) (lf 8191147090228696973344) (lf 14832853203) (lf 14832853203)) (lf 1121531563521933496)) (node (node (lf 828750302635278472) (lf 9150539907251877609496) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504349) (lf 792711609138413582) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313297) (lf 127558247841886) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841377)) (node (node (lf 122608365592731) (lf 1080969476167958586) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197728433) (lf 122055186694224) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835916005) (lf 9445795936206219739228) (lf 136904835916005) (lf 136904835916005)) (lf 3309873)) (node (node (lf 57727649128457) (lf 129751768293484) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 8560280120191559106574) (lf 7449747535) (lf 7449747535)) (lf 141303419363565) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p27704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa205fc0d5032202fc231819303160644041808107d2061c1f284db01c606141a88335097220b4412883d1046067c0d0865f0d16206c40c86e3102637346ee418b8df6065c0c54193833220ec0c980bf010606440408187099a118c06a819d199a1c7441c880f1031067637d8851032f19946d1419381aa20f405f81910106020406b818506a2208c345865f033220ec19a82b3030e12e40c98ccd0dc614344058791101a206c3cc8ddc83271bec16e8850817f035405f8825199a06641f483e503262ea4270883d0e0a19ac0cb883905ba20ea0c9c849108e1c14422866505ba065a05fc0d507d20f940ce8825032e1bec0cc8191010601fc33e881d032620ec286833b029e0c8c38e80bf017a0bcc411883910522084163863f1b0e0e4e6c8828481ab06640c880d51ba620ec38981910952147216ec2dd1b45067626f867c8337020c040834b01c6061206ac0d5104906660ce882d03360e4c0cc88188727191c05f83928cfb06440418081030e37920ccc0810322020c0cc881d06960614071845f1055191e0ce869f092f0fa41ef881b09661e421c9c19d105a1a7c1f483df095a20a424b85071a39066e0ce8191105a209438580d5033606840cf88191bce206a0cec393033a20921c9c3e90e5606443238393069a0acc666869f07be20d408d8791096a111433e88390dfa20f241ac72b03220e4428e814b1035191e3958ccd05ae0b543238ba91072206437e883d0996203e230882a8c8f191c40e472b833a1cac4124791810601fc6f48b168e571cb441a4647833a06440418081030e1334323882b104a0d2c39581851072035c23088188c8f06440ce82e51049118e0418081054a0a840c242e5810602046ed419d83220674666870105ca374c41e42e58c8e20720cec6fb0c8e118c0c8808300fe020440e8dd3030e12e441e865f0d0a0b9419e86e31032202c0ce82c5101a206c3cc814f05e60da2172c83d0d0a197c04181910102061c25c807f01ae061419a83511046379c371828705f6206c40788070f220b946f4c11f16b1379e041808101ae061419a8187097220f46ee865f0d0a1b8c3cc8de3901a202a323c46306b60644041807f02a20cec6f186fb032e064c0a782f3017a02fc4108829057e191c1428d9106d1378e23181910a39118e6f18de70a1a33340cb87010e1220d441e88390cce118c2c688269bcf378c6f2c81d1753020c0408ba9186a05545ee4ba9810602040ac815d1751378e0c880830102374c0c3850d199a1c0441e4de18cca0b6c33d4ddf88f6057c0824ddd8106020406b80bd030a20841a8834b1046361c41247a590061e926edc34b07260a940c2485f8b22217a6ecc7d510021ee23cfc79f0f42202206ac191010600a400d802107ca02040cd818709b20d640c280d5105a068440c419b903a066c4164197903a065c40c4dd786aa095a254c4a90327206c0c9881c9ba3020c040807f166e2c4c0af8afa90a3209441c87051079213e2a1863c8f0f0d5c2fa418b909e062c428473f86a6374214ac73f0f0d0a1614282949bab199c34686f08327064c4124925810602040c3807f16262c8457c815d103906d625481b5010601fc4924dd38106020426881869ba3020c146869905e121865958b49023e2c52428c8510e1a2182426c6510da5062e38187051099061e0c382b10315373e40187628d9f18c4367492386b2248a6e6c73f0f3d248e041808101c6248a6c8c79b0f0b201c3c247898d321bd23a0c7410f120a723eec80d0fb92496195814e924713640c7425d851a0972343c28b05310b8e343828705c5097634c8d9084b7096c157825c8db3120c08946d58db2188436a4907920e248c17f89249b970a3434982ee9b9319ac06d842108a9365e32886d70c621542498c28d05d1155e32986d686db0ce41b6829d1b2e1e6222ec66508b9154e33481e90a5615ba1cac5530c46155a1c8c39505420e42497c931125a1c0c49749b7932626dc38089b89b8f04fc22184ae9b8b04ec6c5c07f0076021a4a1c0ff02ea0aea1b9c38506e60aea3f2c7ab0aee1cf639e87e492831fac3d3c7fd0f4d24fe157838c927b0fdc01d8149010d24ee16b8680920b00f46c54247848e0a743ba87ff0f19219603f803d07e6022242fc2db0d01213e432885f0e0e213a481c6210c66112210cc0db01fd085e10b82a30431240616d867e81ab035c06a84dd11ff0fa401648fd91fa23fc48184571209118e16e868088bb0b7433f445988b2250c4a38457127d116622e894108b224f222ec45d08c624ea47ec8fb1202116447e48fb88ba118c47d4dc3810202726e0c1ed0a4615ba6dfc64b0cf136f6040809b013a01cc03880e306aa0b640f24dbb872e14e401883a29b7314e42db4db78fea1f3a6dac3970a8200cc1d14db3805e07f40324db18b4a0fb26d7c0f7018d36b601983970746075c6d5c7ab0ee31f643b84da9890a18f26d3c23f0129369624483ec9b47192433e409580f602526d0c03303f214f40ea4d9f841e01ca6cec2d90429366e40387f89b331db440187449b2f20343c44d9590021d3a07ac0f50575364e400875a8edf1ff43b740bb8a7616da057c0af017600b20f2c66903ca0aea6c8c35305e1363e1a9869905d9363620980a09b170fcc1d74d8983ca15ba106c0db08a9081e10682070575361e15f82f506d1) (q (ReplayFast.packedGroup 6 0xbaa47dc15f0fea205e0068092902b167411f85e4900f15941e0480580b21d3a401c20504160aea400c40d00b2026a3eac7df0faa1aba3f2c3970fc91ffe06b89428ffb01346de47fb84422d0a3fcc4131c5d1a2e01b868a8feb01f46ef47f388d223ea2adc6610ab51576330855c8abf19842af43a1872e0e821d2c39707490e7e1cb839e87470e5c1d1444d8cc61132371c65f0dc51b9632f86e48dbf197c36f46e18cbe1b82083c07d020d041603e8104812f01ec04b409180f60242049c07b01250cde19b8d868f430a346fd4797882238e23a7c40b0e9d1e4e3d08792853b1ffc14e47578f2e1d5a3c6c8030f19005e40180168edb200c3b647d9900e1fe2052c80701491f5640388048ebf201c3af47c78fb2205a3dac7f510291ece3fe87c68eb320043ac47b190021fca3d7c8010fa918763fd861c87af1ecc1eb478d8f620f5a3c5c7b507ad1d663d783d6853b1e3414e473b8f160a72052c7590149005e39d80168e5304a404383db0225163601c83ae85bb199416e449780fe16320cac7290329109e21384968db3020c36c4dbf8cca36fa49dc6651275240633289009b1b19a46e0411581060452088c0830221045e04181168233020c08c4099810202626c4c0811b19028604080a08de3199c37842f1851a0bc2177c28d05dd1be633386f88de7199c37941138106044a045c07f0115023603f808c810b01fc042467f8cca19fa33dc6650cf519e633286788def199c37b46398cd236222b7c6690add072614781c88137020404d408980fe0222043c07f010d0836335820c88ab19ac22a409d88260272317c62f0c71397e338857a9cbb1e943a24e5b88160fb2721c4811c85396633888f09caf0f641f084ae9cab092415d47f78fb21fda2a6c5450a9a18f2729c6dd0bc9394628983891c99393e29d85bc9c9b04fc07b81c09c9703dc725405180f61d143a88063012603a40a881b8809f013c02882ba9c97392c064485180fe0fdc4284e4b804601ba724c9410b6d1d3603f83f7028600d404340798f2e1d3203bc077003201e2368c6510da1391e355849e835703b427e81aa9b370a7430e8d9b0f150276040805704a60272722c1770575390e23f863c9c8313c47024e3f9c0e17c270fc21105751e3e14e87a10f1d1d76401875c9b9f019c3b3ce1f0ecd305e6e781210246305a6e7cc9b023a31223e5cdcf0f9519ce33987389c730204244817d1c7138f65978b19023e2d9271dc1ff00cd34ee1b38cdc9a6b34d43518d3a9b1f0a346c747cf8f9e1fd43d44e398226008c04d4e37971204845904e358d2e0f924a9c6ab0b71253e4a789490e06254a719c04d1c6300dc0374e2f8dd609542fb4e29869638a40c642ed851a0d441764e2d81da018a589cb13023a048c58f4b13966a04845894de587a60f443558de49c57140c24f4e29854a0e2a713c35f04d91e063cb87809c4b108431e4e2381f601ba6f2cde50b711fe63fc861c9c4300ec09780a9019d387e3fa87489c3b13f424e4e1b83fe386607680669c2f05642788e1581da0692709c49d0fd337bc3dd40698fd2200c3dd406780d2000403347478e8e1ff43bd4e11807e0eca707c7350e5e0b5c1c5475b8eb620043d147c58ffe1f12706c1e104b10bae14682ea9c171d6c400876085cb11f4172493d80fe24f23b5c7970ed538261f68e078b5a16ac31e409f8102027a702c35f034d380e27d849a9c0304fc2574dff8dd217da6fec50f1b8f0fbc6e34dfb8d260baa6fcc4f11bef03b40d542d585aa0e2a6fac0f700e11e563fa87949be701346e14df18fea1d9a6f7c8030f9537b609084f9093d37ae040885f0032026a6f4c507083d379e3f48803107537963f68db7093d377627f841e9bb7142c20f4dd38ca61b425d4c07f17513736091849e9b47020c05486d89b2302045d4c04d0135217e1fb808110a3050c043484983ee211e20f884584de20f639587c090771eec20f48398cd6199c27048358cd6199c26d4639855618e42b7482d87ba0f642b286050be91f963f283a2905705140e046758cea18f2414c6070bed20962838b309043141c647481989f22c1a409c03900e9203e02983c90781203612b85fa901715942f847ef8b721f4631f87d08f6f0dd41c382ba8f330f7c3c8c291051e00b23c4c4f90a0e32923bfc4f917111d3e2b283c707811cae3ec877e8e3b1f0c3e98715882e0f4424e46f589de1bd427684f91aed1bd62778d6709ca35aa277c4ef0a0a13ec6af468b842203ec03a4681807e0fbc22183ac8cfb05b40b882ba8c8f140420f463f8fb21fba2c6c3f3011912a61f183e709b9125e06f845488c7199c1a9878887cb199c37a4299851a0c7414c433b815200b20cfc28d033d0cd603183238e9e20043a142e9854a0a840c742e58a1e12ca163c7b707ad06d63d287ba833f0d44174419d8cca217a0cdc06503331ff43a341958cca0b5c2c686808327199434040bf833220ec0ca80bf03220cac0c98390832b065405f8191033e066c0c9c19d017e064438a81930cf9067e24b819d833220ec0ca80bf03221c940cdc2e51039065605f81990322006c0138ba90336206c0ca8791107620b428684a707220c94067419b975202fc0cc819b0322064c41d832b0e2a0e420cdc0bf033206d441d419387d20f9426f819b09b502fe0cc80bf1075062e3a880d59006) (ReplayFast.packedGroup 6 0x3dc01b837106fa0e0c779804f014e3b5a803c0fb052e031a802c4f9086a105c801c1b507413a5e01a8e971be53d361fc8f4c8bb7104c6f945918b2224022e9c5d307ba176a800c5eb1fff07b42b74ffd891204527fdc02d0f22079c15d468f8d1e1a441f64ff9868a1b827fbc25502e2027a7fac3cb00a6201a7f9c3ef07d93fc61fb8143095d3fbe39b87350c9224027f6c059081a370a7f5c701067a0daa176c10b05d93fa61fe8fe7882a376425f4fe587a61ef420c4fe3880210647d780949fc316942eb468d8d1a0f927efc47d081e0fb27eec601082617d2379c3ff0831136e27f841489530f8c25484db06b21bca7a8cf511cd53f6e1f385d49fb30f9c2574fd78a1a3aca6cdc2bf1b353f5601d814901193f4e7d784169fa3111c73f4fcf89123f360978e6a9f97141c7168fc9814a105a7e3c1431e093f1624181169d67103c7594ead9d5a1d0a7e1c12702d639aa77ac5db0baa1a3c77a4fbb825a3eea7e0c41102e6026a7dfc6c10a2612cc1f385d09f7b18dc2d74fbb82d606f27dcc5a90b4e110421d863c9f6f0e241414fb59d5a1ee27d9c50102aa3ec62008fab082d3ebe3ab87c29f5b1d643dc4fab8f72365471c4fa982aa024a7d3c501082d3e963dc8414814b01e43e14017802e029439d4fa38d8212b27d0c7e909453e7e23a878c9f3b36543bb4f9b8a4e148c01683c3078210242134f998e5609ba7cbc56705753e5620483c09f2712240c64f9180623a027c7c7a507413e362d285f69f1710ec22a4e9b807a3a6a7c4c6590d0d3e1e1d187ab0f5a1dc403c81d51f0b003c03247d78fae13027acc033086a3d627c1c0e901993dfe10f8f7e9b3336640ea4f8180663dea6d0c0331b413dfe2ce878b1e853df66d581d49ef710d47bcce1d0f9e0e827bbc07900c93dd672a8f738302026a7b8c5230c793dbe24384851e911e2e31f878a9edb079c0e44f6b806615041d24f698ada17ea7b3ce1d0f921f346c987a7020a00141d04e9b81523a6c7104f2181da3c827b2c52303d20722781c3cd1e053d8e5d483551be53d86208818317513d7e2058e089ebb08fc04b4f599eb20e823fec40d00a60f043fe83be9b4f101c6d34f5b87ee04dc0434f598f9e03f27abc2b504b13d5625984af0ca61a3c31e4f5382a238e27a8c351022d3d3e208817d17513d3611480889e9712342458f489e530fcc03f817d0912026c04f83ed0046093479481189e93151c2a7863c9e8f1d5c3e94f4582aa38e2790c0431e41387621a8e1c8a5707a429581c89e87150479d4f4187921a0279ec04d1caa200c79e4f3f85763cf607d8e329e7716742db4e1f8412387a79cc17708a9395604d8e551b853cde21e8ef69e6b116c0d24f338302060c15d4e5586aa395207ec4eb01f93cc611c8dc29e5f04cc796c0a9022d3c4606781771e213cae1f681171e531a6c17547938156113c215461d8f261872793c15908f60412792c05500ae0aea722c17b1c89382e77b83ec8ee711d40aa81051c160692101c7410ee6080a703ce071b493c8e0a880929e4305742788f1f9e321d560d28df10ea93c760998dbc9e37017415d4f19880a05740494f1787ea1b1c22284b49e2b16946d2c0831b493c4e1a887a09e230b3c07f4f0f81da39b2403c40b100d3c362a589049e1700d40434f0987f237126d0cda10ee21eac75f4f078b4a396a782c3f90452022a781c3f10a961632780c2d304293bfe202815f012d196e063865b01913bf60b984111b213bee209809d0cfa364277cc5130965399e2098e669def16a477ac5a70c793bce06380c90cb61a1a778c69f09353bbe39e857a9ddb390c31e85a907d93bae2a58e688faf1e343eb4ee987e20fb2773c56f1dcb18dc22a4e618b4a102c2fe8e6080c33a3c19180609db7101476d40d183a20a4c065c0d1003a032a771c1670141170e1f885470a9e0ea472184b50b860fb2770c48b0c793b7e1fa85d11dbb1b1c72183ec9db7057c0494ed988262ea275ac0391d693b5e401806e9dab1aec31e4ed387ea3b4636085d09d9f00e407b8eb49d9b08a443246998e721cdc34686f886a70d4c34c86f8909f15244274ecb8a4615ba764c23904d53b1e04d805505753b1634f84a09d87108422a4ec18b4a18042ea4e8f880e3a3a083c475020d03f6238849c81eb03f407a40e788a6039a751c4711d453afe29e83a29d7b07341d14ebb87e2153c2ec865307653ae632986d29d6f00ec0674eb58792014c0384eb38dd2136a758c2bb1d5f0374070802c9d5b36540494eab87e63712754c6a30b793a9e2b283bc9d4b14ec2bb4ea389ca12726d2c40f1b493a8632b85509d3f014c0164e9d9cba0e8a74dc0c90cb23a6616786869bd7104c6f54e9787b2021a74ac04f00dd3a4e1f9803d010d3a4609d80849d1f010c6d34e8d87ce17c2745c7d90fbd3a260938e6a9d0f083c1404e85849a0baa741c40d00b208e40504e81886a0e8273fc43f0c7939f62dc8e7b87aa127a73cc1271b7939de37487349ceb00e402983c900e539be6c984751cde0412739c29d102139c66c98475020e39be00a87589cdb010c0314e6b8152044a718c0f71c6139a61f7803f08860eca733c2511b8539961e386809cc7102c730c5650be938e602180929c5f03c407c82ba9bf7102c1df4ddf808602526e0c40d013d36f605480c89b0f137c4a1c69906a6))) (q (q (ReplayFast.packedGroup 6 0x401a7eec2511fb945060198ebea27f00bc75f40e780b6039a88dc3f9223542ae01b90aa96d7102c5b5504f8a26413a80cc3f720313fde2098ff69c9339241d14fd587ee3f5238fc3250e3d420601e9080a0ff0fcc83f44278cd6109a89ec401227744d420c50e387ea438a89cc37d050544de2418e5aa26b06d41d1433b81060cea899c483025a12ca12fc34904bd44c62839068a25f1b3488e512d874644ae0da86f2a25311c426050c18d3616ba2efc47109ce177c81a8dd99bb2130a228c42d0511036e06d845121810a2601b80f71cf1041e1448287020d1e1e3c385f0a24f148c2c18638a24b143c25751238802401224bc03d092d368e0998da2a2430f242c6511f89023d227a1c21f1e85447624181390969446e1158088a233051c7854df5806e37d288bc1711c3d367e01c83cd1b3d44563dd9110a22700dc72551118802407a887c22f10c9443620483eca217409c7d2510982260f8404d405180860142883c207050541be1fe906ea20b010c78c510383fe3ddc6dd51018062401238ad0990f521e9c6db87bd0e2943fe097879688c321b423088e2a1fb193433c50fb801e07527e1c4891f8543e61f88e10a1ef06643de901ea1eb12741fe907b9b6e41ea879c03907920eb2878c1fd005e42ea7d5c4011f563e9a7becf7d074543be0548118a1db10047d350eb880a024a7bbcf770f5943a60268e669e3f14c473445f982ba3c7a2f9c5f907c617ca7f5c3f901191ab605481108d0b1a143568fea850b19141424e3d810601fc589cb131c7909861aa8260831f038c0c74809869e095a2c8c64d0b211e7e32182848d5b1e7c356471f85960b5e32a8686832f1c7c16b81968f37192433c478586ae1bda371c34f05e11abe0b781751dad0dae08f8090852b1a1419e87830f0a0a546f1879b10121b8c1b584eb0d5d193e7d78efe85a3193c16850e7a1ce0412024c04900960a72168c2d10cfd1dd6168864f0d0d091614e87750489439e1e88092a1cb183436185d6a1c71b342eb50e18f4e0f5a394c16702521ca4043802307b2026a3edc7570fb53e7604b8f9d04d942ce01a90b2a1bf09ac161826ca1bb0874713407180e2163c03746cb8d9618f23a0c0450e81436e02c802ca1b304bc6c550d7843a427286ace8f047e434a833c40520cd434e7ce826aa1a30d7c09181aaa19f1ef46f450cd814a107a391c7230381432e0e4802ca15301643e090a90fee0f542f050c980a601ca863c44b078943161ff84ff0d4e136c861c7e9093d3ab61288fec9d1301240ad809280c73ab403146d981523a2424586d92183196c22480c8a17f00942a983c0a17b014c1e050bb8802010c20c80a500c9091e19c8246a17304f40e0482b86fa20aa85bc141044a021285ac3f7026e3c2a048c155034e1d8c3b0875d1b2a025c04883d1001a0412056c0ad02ca044a859c141010942c60918e04a15f016440350ad82621e5a855c0a701e60332854c40d0f821ee43fb87af098612fc0a8844b01420f1411c85590bcd06b60d68800a06b139c81a50a787020df430b4fdb87b63f6a3c7c03907610cfe143833f0f1d147e28f855a86530ca436a50a5882601642b483c0a1470ffc20d50a18a0e03b47e4504b8b4a0fd47ef8e3507d9204640886e2a06340c4825509f87f208ac045509d86be09ba84dc475023e0412723c12309d611c4723509980620e8284bc3cd0b1916fe1fa83e70b7e12d284ac1f700c9424e72184aca1230e843e7849aa11f038c22a508d82ce2002845c50720ef03b483b841ea11307dc033508782e62002842c7cd0f4e0e7a841c6c30ba53e8e23e850d1f453c6e02d8f1aa1030fcc1d6441d8a0a107283fc03d07651d060238740a0fb37c483dc7bf082d414e02184011c720c8c82950798f060a1283bc0a500cd41d602c840d077d3a9e2058ea6a0e70ac415080fe9f93010c2008fc900c541c61f783b2a0df13d420b506d85ee230a835c4e320d3100420b506782be38e2832c3f70286022a831c14b0195418626883590ded2fd65fa853d0a82302a5facbf50a762fca7cac3f7029a0232060cf9508a902ce06080b30059417e46388d705ea233a82ec0431d5a019282dc4ed082d41662b285f504ae016422a83c48ce71af43395057828a0cc274ec0311d3a414a82ac1b5082d414e0188062a0a3100404a43358802010c19a80949d6f0a2c1488eb6a09f0514362c6c5096125360fc894ca09b150429d8b7491f7364c6ca840511f5412e29c83a2a09317fc7f04dab9b560762823c5431c85411606f802ca08715842fa4b6b8ad20f123fdc7fb043a2daa820c0dd005940fe2a08b9aa07b1af432b84b0a077099c0ee836ca073100404b503789da40d61fe841ca067100420c5031836a1062817c419205b06d41cf502b87ce0f6c2ff85d0a05319a433385f0934f00bc4d2c04300c9268e02d83c091fb23f43f989a19342117c22d89a49343268c23289a68fe7119c3f984611341409e2ce83ff0eb120a63748828898b054422584c49f5b3eb420d5025902e0412811c47107fa1e3225bc23f0bc512c625883db096d40861aa8258a03f13e420b40e181c2035c038501d9b6e128a7a6c0351e99406e36e84c2a0330534112808aa02f0df413f501580720f243fe501381ea3b5a808c4131b21403e3e784a0a01b03e41c181c0a0170e843e7849ca013) (ReplayFast.packedGroup 6 0x47ee2828998a3f31aac090849ea3ef10d427c8397206e1eec3d291b70742000c81151f58f7a40da8f9c4ed169547c627688e6a3df078410a438d86920e328f6c3cb1be9478681b8b949c330d2412c41a1834238648f08cc0a3d70e8c8f4c9410b75479e1b08ca2a3cb05446d151e38842083406351e195663e1467945818b020f127c2c0311b6a150410f81f70f5a1bfc03c8f84a3bf37c43be434d869a1bda70cc1a11c323e0a8d6d1ab083138668ef8e19235a319280ed01d0f51477e70c8cc8a3bb0efc1e28565079d476e2b683c4a3b310d427c915e9c333f9470c51d7815206228e7c7bb23931e947c84e1998e647248eb8fe503ee473c3d680791c31086621380cf01920b3c10c51d7a39237a401887bb0f7a1db43d28199213210b40fb806700ca03a40078fd50292086c06851d5845e3f528e9cf8503a1474610d8fd4a343468485851cf9f2233ea8e3c07d238d473627c841e954f139c55351c99fca2aea8e2c5650789470635591bf8b3a16e273ec2210d56048c73e51b787aa1e946f785b3873e16cc24d50ab87ee052425a4f2d825e3cb27c1cb411fca2d3a711c4cd0a3507c63d290988147028c7c141a1a2f6068466081a1239247340f88ba999ea1d6e2ce8e4883e30e740f8875b08263d8c04e8ed9006a0134040893d17521e6485591c51c3e388a855c035054a037485590ca975300d48db475b945e07c404e8ed9082600d43ad812f015239140429007045d1d6e5d491bf228907c66358f4f08263d8c04e8ed9006a24f40c08151009a28bc15d80fb00de07c46118ced043e470423a811f002604143ad8db4a39b06845a351cb800a364c84d51c9834233ca7bcc43508ea047c7bc51c788ea409a855c6370c4611248558e27028e1a1a8e2c03503120aec09787991e153d5e1588f56a3871eac31f85bca383150437f5055a0aa36d28d4c541235146de8db808888c311844784e498066150410f8e48a37f37cc5d481e1054a08528dec59d199546ee148828b019946e62808d2697533d8c0c48ba8a36f446411751b5806640128d9c419235f20f413551a7828e0212713c03701e6029c0644db9836a45026d0c2af03111b8673986e091ab368c59247d59b462c5a3b8c131022d190606b82ba8b3f0884713457b806640c2134c17d166d07160ac919e83430134040840d235e00d46f987910ffa0f2c0e28cc9081a37cc0268081006a1e443fe83cb038a068465b80330a7a0e8c3d387bd083e13e449e8ca883430e741ca8d05006607e429e889d074601b40f0821505a61e9c43588d50f7a068420f41c5838a319401a8cc70a0e36d43d587a90f4e18fc6db87bd082a0f441e98db904360214044811b07ee387466141c5847246b463885391b6a00cc10f91a703f21eac3d38e491b4218fc39587710e7a1ef41e9859f0b4216740e285bd04d207642bd84150abe1c24185864109f21f528d7d1af169d46c67228da2a19f00cc29e90cf074546be7f28b2d235b37a48d5c1b51b693f966da80330a82087c3d38fe51c9146a62ce8e48a34f00cc3f2c1f90fc93d9e21a8475023e3d9a8d2c1b5206d468e216839e9f2f0f2c3458f970781433e3d390ce869f0d3c12c51a184da3a0e0a88e82a33f0474702517b881a45ea4a9c22112a54676213802ca33711d48cd518d84723fb2754c367231a3aa28cdc11f0939466612a81831b113dfe1cb8f7ea32f01f423a8fa7204e1ee28cacfa71cde1ee28c9c4830969464631f85baa31f056423d84c0a31b463413747ef9c8e1aac3f7518d81aa1de28c5c0a9025e032208ac48302291f5e23884eb0fad45b603e916ca1df122487751898a82087c2db51879eaa0fb2810c80120423fb28c2c0d51e8544de1fb91369fbb16947ee4f2f89063cba8c1c363034d3dce877814e80ab01547b951818cce19ac0b984e086670df4199517f87b60f9c2eb4e5580ae39528bec059100205b472a517b8cd219ac02c83c4a2f30fd42e985bf0bb145de2108448883b0ffc20e5175849a05c404c4a9988ea11c454c517387fe0ff46ba50e989ce13fc578504186fa0e2466e4f3d81ee38ca65ac2270c5f1b342e9420b89ce13fc65a406b80d63fb41268249100210340268081006e4514719879101f63cf48a581e58cd20f12035cfed049a200420690e9009a083c105904100d60f041df862f01c60792820c20b041e3fb4126824910021034874804d01021e443fe914b078a19a42a990409ddb0fd4776517187ea17441f384aca2df44d4837516d88f61d628b5c47508e2312a8b4c50109ea33e28b3c291051a045a6bbc4f50a1635da8b2c09b02ee39528b1c41102fa026a770c48d1dc145860be8da2a2bf0e848aec1b5083d456e1fe9004a2b30f6c1f385d8a2af1eec81a5155879e0f0204fc41102e6027a8a9c4110141454631086310aa93b1e33e8ec6a29f18e41e2514d8f7a40d28a5c66b01c60aea7eec5651fb944b629e912ca2930fd4366814505c9451e3d887b89ca7100c7295041809a0204401806b208145160798e32a0771b7447a4f7d8746177e0da903481bf0f4c2ef40db81be036a37fc0331ef91a1638086848db3049c36c42958dfe0a527cdc2c3207518ae3158f9a8ee7047c3b94e7180fa39c2737c07d1cdd3efe1fa8fbe9d373a6c83f44db87fe136a8a1c0311c593ca62088f288fe703a43f95007806e)) (q (ReplayFast.packedGroup 6 0x13ac6b54f1d8f82407a788c0a91b4604cc7888f1ca4f311bc77451a38a62468a823c549208d49de1f8814b0d9a1a042218e690b8649d61f084b4a2af00ec8d35023a046455a939c22510c93e962808fa4a3af140435591d708293dd62088f74a4e31a3c31e526f89b601a490f511f88fe447a936c54b075549ae1fc822924d300ec044526782fa43ba932cb430d562d22715c475023e38aa931c6ab19b9498635584a29ce701ac533435d86ba39ca92fc53b1e75497605b802ca4b704bc749525980721e4292bc53b11d53b962a981c91dca0f122d7c5250b5e18842a8525580d23cea8d3c225234d494e11c8df280ab104402a512d806644b2928c5070d8944ae8958db4a35300cc8d4524f8f4645024f0c9e113ba0aea926c50109ce2cda8a2c3ff07fa2e5a6d5d1410a7a36aa79fd1451e7d267e233899e8d97133422a46b98d721b2a6bbc5011aed140e2818d5ea49710f405580c89c030fd470052498cae112431b85548a130d8c28481a6902f055440b909a836b06d48a050e99fea302274ccffb03d60aea575c0cf05bb3a64064419785ba065c0e04ae5a1d22b942798aeaa48f3fd45ea512588fa04fc8924cb5827a0df40e0435187ea3cbc6d18351196a0bac3d085a90ba149162e8924387ce12d2884c3ff18111c7e38f9108a4831014031523f8152049c063523d879601d218fc31f019d48ee1e583bea47303dc01b805300dd06d60da9068a2bb45741d152378f5a01e471652358d9a0fd42ec41bd89c606f2316c62d089140ce3d387bd206530ae8f28c2aa037101c23d815f203518be305862ea2f31b348bc522b849648aa919c151022148c60988e6aa45f1e9c916c7bd226148ae12782ba9e27046c3cb49019b463cbc7898ef08df31a647f789010c421be2914c48f07d9489e35291bea3d715048f5522589e61052911c5651d4e268c2f8878708aa18cc1f25221880a1d6290fc6a3237d48760a2832ea437014c1e152199e36114c1e252178b3a16d2031c04300c5485633385f2a42311c424d52018b6e0f4c20a4e4b806e392a8fec3d50935392e09f8e4aa38715048e18db4a3bb083c7c751d78f7603548df51938f4e1ef420e51738cca199c39b50c98796014c6fa45978c1e102c2b28597134645cc10340ad815a081a2cbc60f0b2d400e8018418837b05440de4f8f87964322403c7bb085a3e3a2cbc40b0aca201c2cb89a300ba19dc15d9173849e1bac2f9510982a206ea7c1c059077d38ae3518e2a9e6b197c33085e09de304cc8c946c5a28206d485140d1801e034222bc4571e6904b60a586c4822b04b408a4d73814e475a692c13f0961168e11888b488f3168c23c87588fa30ffc3e84c5d828a12c237fc53d0dfd2ea611888b094bb0ff46c04a5b80b210341e087999fda07b48104715852e032a0d0c7990e2a068452e8c230e534424394479994ba00ec3cc880090bf10d4692479998ba068438a817310be2ea43cc485f83421c5452e8c5d10be05cc676843508ea104c080839d027602141178db50f5236dc5188a2f19de296c2728ef09a8308bc7484d25a01e3e4262ec71519e530d6201916c94bb1c545a34799872e347c69284030f3128de208817301411f462ce85e28eb71f442de471583423e0c38a875a8f3301f423d859d24011c5601d803123b21e6438a8c3514b91e6601891d910be29741fe84190f761e9484c842d0276021475b809d1fee104c51b8ec71c5e1e640654a5da10e217c67c4a5b9fee02747638e2f052e0de40658a59865e240c178471580761c541fe8a5914b6139c81a87b900b21ebc8b94a5b90be33ea52cc71507fa00c4802809d1fee104c38a83fd0972217c02f839d14b6296427684170f761e9484c805923ba10b4213813b23f91c5642f80310e2a35cc8438d8107fe401238ac85f0e52017c1ce84131fee02746b9908714be297462e84f9086a3b1c38a811b0242350402c91dd1c5e0a5c21380c69ae7421c6b95209885a426261ac3fd08321ee41cb872910be30d467e859d22da30928e7c151100146de3dc9034a213006400e8167025244228b9c40d10023fb4810815103da431c894510b8276070261ad1cf2069309e04d8023018e0b2c0db4799852e08ba3adc1a11f0600ec90887990eb630d46134d27a3ee2ada61ac729241246da613c85f24221e6455a875b872e3bf401a874d0e521d6c61391f7186a34bc619c4f92429309e6939173186634ac276807d08f6442a3adc0350e521d6c77e839723ee13e46138d03242b471c909c3ff1f491d6e901874d1dfa1d6c6ba521195761d3477e8cfb1a02483621a90350f761e94740c03307411e663cc8cc9155a1d3474091f719853a0677e8cc48f331e64740920d00323f049018ab6a41b3a0402c920ca36f0e5c54784f9086a01f423a84150f7646dc3c6520f80d21052906c85f241a47dc55a520d9f822ada740ce8124070ff427690549d033a041e98e489d033bf43a68cf909f241523cccabb009a00d43a68ed902da1e6490683fd2406139c20a87bb0f4a00cc740520d9dfa3402901c04d1dfa02747fb8a5b1ae603d415d806f0422480c6bc520b872a23aa904c3ff07fa421c577520784421aac2de5205885a12c23ccc7991b89480e8a087a7229a33ea03bc40d078220042b3817102da387c07a8076a40343846da51ffa00a2d228fece2f0191) (ReplayFast.packedGroup 6 0x287409b811890af01fc440418580fe00f43c841199412046403f8881139e36544de8185080227044e4804310ae38e24e0c185023226f44e9812f030a04644de89d3143627045038a17007a140414f82ad21da1eec6f78147142a03fc716926093a726fc50c89c11d26281c50b49cf8f7226f408c8185139e04bc4df49cfa1da28624dec93d0233061414689d302323cbc041840113e214047e989f10802024c71c8041000226f492c912313d1061620089f5030a27c4446c9cf10ff1ee4876418585520ab4080818510fd220601a83d690ff01fc0aa84010c6a189c147828d05160a4451a8035110221fc0168041012636543dc90ed234e1b5c4468a4a946b0554200803b14262724280811f08ea273c3b087c9034a12740748e2c942705542008e391b2a1ee4898488d860222324fac93d13c1273e6ca8d93102d04de09b89e0823305441468291139e274c0ae8119091227d24dfc2a9055a0a3414881111f26459a09bca27143a29b4146829104523d344df8a0914ae284c09b8a351f5604bc9194a579f663f5451a48579e32054442b4a078a0200c450390ed1f9200ec3dd80e90f4a48248dd49bf937e10047ea89c921da1eec3dc803b0eba36547f58817025e270242bc28d0522286442b8a569d0b36543dc901e9ce700c48914e2d885a46ea711c03f005936ee1f883c724d929b653689e096cf0fd478349e185560aa414f82ad13c129b6040828f0522016401d802c94c7094420985a50c0217d21ebc28f05223a7a09bc13707ad219e0a48eb68763014c1d84393809a496219bc2bf05ea0e4c19b485789120462429c0ff018d1dc61158fea87af120c8b343b1806e1e421c7c0c9059e033a13ec3f51dea1b1c2e9417d80b210340408f830782109c2b390ca825b152477640159ce600541d88b47025a09f428390a30f7a06640be919d0a0e428c3de81990f722e2c23a802f186a38b20bec03f02fa141c85187bd03324674591417d8a0e428c3de87b30f821fdc3dd80d500b210342ce85dd010202a4856817d005a37042a98239078a1f449328b4d089603b423685730b6909f60408059168e0ec400a812d007e1e44206917b07fe16742d885dd088639a41f7847d107e1e4c2988ff3083214943dd927101aa18442da8f3b0d3e086c256827d078a388c400427d9b1a449c765827d05460abc1c7412d8b62177409683fb1d0a141c85187bb0f4a0f5c4298b711b762e2a096c059081a0ffc2d885dd00d602048b083cf1f060f0485f855908321eec3e087a50fee1f4411c8dc1099a0f5c895850701da49f44cc8867023a1844059812d16c50f5e58d8dbb164500561d88b4707fe16742ee806b14da141c5b3841514e61eec3dc8def002a145c5388e4714d60f5c8608a6287af11c401f8059081a01ac04080a907ae04c401680e90aa603241e2842d10ae03f200aca730bba00fc22187711e2229ac531811d00292d9e2ee83b1168e29b401f88410a0e016420683ff00d6020485187bb0f821ee43de8def0fee1ebc0cc8f270a2e2d9c8398f39085a10fc1d38fbd078a15642a987d1005a08e40538dc103120abc2b785290c6248a27dec44b10ae463c07e8b1e9e7300fc5b38f391f7941ce8ce8b929f7b141c85187c10fee016420685dd00d602041e285590aa61f440168239014e37040c482af054241cc2b786230cfe23f279cc50721461f0c3b588571c29210602c840d010221025b3c06b1e4e177401f8059081a0204054802d0aa60f145b38131043210fc79c880096cf141c85187bd03321eec06a8def07fe3ef45c48b670446475a7decfbd16d24676076919583fa019a7dece470446497c5c54f278bba141c85187bd03321eec06a87b9007e110c73487711e2214c479d8fbd1e4e088c5b34f2787fe167423d8f2722d93ef61118b1894db01ac7de8a6d14e646ac8374fbd87fe01ac37987bb0f821e9439e8fbca183047c00a4fbd80b210341e783c10ab23ef45ba904d03fa15da7dec5b1006240c481f83a290af046c01f806b043210fc22a80e3100121067c190bf2339124e10683c487632d1c0358841078e1a041d89283092629c4531885387fe16748e7885289270164283840d078215647c1844b07fe167485187c10f7a1f0c3fb87b30ed61f442f082391b820544266849310a603b423681a913321c143078b9090a7047c8ca44938a0e428c3e1876b0f7a1ecc3dc8b1f01da069442b846b10a6124c81343b1968e21041e3868124f6016420683c7078215647c18681007e428c3e087f70fa208e46e080e30a2e115421f83b10afa2662793cc35001238b2742d0ad02fa43bc8608dc10c623a12420c841168d30d60058011204d21068958b44907f110c73483ef029611f43c98ff3096a149435c43d7815204c40168553078a112c10c842d1b9211ac420883f0f660f5a3b8c03f00b2103404084431cd2052c10c83c50aa63ef200acd93186a005479342e781520b9c3b852618246498270ac80102a23852941c05922c54a0601f8059081a02041e38f830782109c2b38563219549fe0a78876a4e311f428684ad0d7a49c2860c40d010212240be90ef21820fb2376c7390e6a19dc37682ba9f7b3b2c6c6802d055e35cc6e046339fe611543198fbca4fb428c3e087c30ed61fdc0d28e830fa149ee28084f5171135ae76184b48a5314a42b74d679ace)))) (q (q (q (ReplayFast.packedGroup 6 0x3364091812118351e262768788a5573364654811d18ad30566678ce10246048460a52a9997a048458b44df87b20f6c26f4e379c6e33528edc05d0816476a953c06b16154a965918b6902422e2a921c3dd248538f633286670e5d34d671e8d3519b138f635386a51aa9306660c8c89187a047c69e4c199c7a30640908ca69c7b048c08e8c54908738f442141e58cd607920f1c34705d5077e0f181dea5473ffc1e24e9f82be3ec26dccdb9206d1b6607b86d880e73a7c03952a18b5a0fb294fc03322454a7666a9123253700048c052998fa61dac0d25255a4aa1bca855cf491cd11b4623e83f700fe052473484431ee212bc855850d0d1e1b42909c15f242549060ae9240a52f1e1c34646498cf236fc32485d090ff024c6ca887ea52b00d4044529382ba3d72948c3c71431077e0ef802c8a4f149c01651d38d2a1bc27ecc14b22f10a3621a828d200936c604084131b613e862808fa11f4d07661ee8fd883a700bc3bc877b0eda06648e9400783b2001c0e94ae7a52234a40fb8ae6a52307e40fe8ac4a51f150429d8d52a51b45046bc4c95992a324a945c44720fd263e29381c892f325e417a898e8c6318dc318848e8b7737bc06a85baa4530e742a08c95196d421621a9085094547ae01991ea8a5b072431b86310a5a48a2944c6370c461122943c15d02aa316a64ac53b0a7a32521ddc427077600b2942c93105d602a42468f2aa2070abc15082129c17057c82e47738062440a3b3cf6f1c15001608f877302aa00140d287671e1d4a0e7b78fda911b1004446527d8002448a93dc5a5081e3ba2938c11f1c2d3f2e0088fcaa4db0fc4879521389da3ec2813d027242549961f085c2a39704fc2e18e68a27f49548514d8984aa362281fc9a50e8a1e9489f49bb87f24362166c28b059a0aea4dbd03f136e26ec4cb40ff85460ad407f407380a60f2401c8eb500e63724893921a9f0700e47c151819e323ebc837407580720f240298074a26f07dc0fc8acca07f1b6c81f4fbd8e0a3ef277cc3f51df118be113862e943b020c89b420b8a02082a4d0d17b14391fce3f989a09d3704bc74d47fd851e1ff240ac4071029405628792649ea302a47a84793890a1e4a1c9c393202919363269176a18310448c050a981c6430252ac9f114a9416620590589e57020c795505b880642a27aac3e71ea938760aa84fd086a11d470e900b23961f226cfc3f300fe014c01c8d9f1f0539e61fe8dc78f72416a0d8c483007e110c6d18dc7036239e2932c47d1fe1498e054812f091205440894e8d8dd23acc2078e8ca4bf101403d8d950eb2004478c4f9780a63e5a91bc59d0806178a414c40f105148ce3dd91cca0f741ec24e5209883610b47094eb78f763adc3dc51ef9b7210628ebc0330a7a457284ac02f212947260ff908a825b150c09651bb807a22028d3c5691475269e0fb89a6a2fb07dc8455167847e3f8a736c419014a39b28b0c3c70b2d3af601881990f4e3af44d25153805e42826ccc02f1b32269288ec74f003222023c5c59d0f163cea2a8c6370aa1446610f81d4a21b1e1c12b4e358be21e1c71a50eb9d1e47243a850db807e2202869c3e30ba1432e6df90fd1c213d762038f5c9e473c8c6d149a393463b0a860c4cd1d85427e35192628cfb0a2c166867ca0e703dc09e81b6a0931b6c25f503f936e40fc4ddc705137540fe37e899493771c244dd4fbd8dfa1c0c4c74fa38a7a40fa7c9d0d3012909de13b91ee8db300dc36c45ed8bda07b429442e7891a0b9a7c1d1210792014c3158a6c863f0c7c88e4ef98d823be27b9c53120fd3dc683f84970b9a12d23edc0950fb612fa79cd17f09653cbe01890a08a4b00e42c683ad0cae14942a84f27881e17ec2fa86e90c3128e62d483e300a643cc51c8421077d3c467b98ffc9deb1224041910c9bfb11f46fe4ecb84563e5275bc75d1b2a205a750cfb91fe53a7e2048e8580a60f0489380729cfb051c6c54e7b8b3a254a73bc5111ced38b6242848707ce103c37485ff209217542f886bb1ee1377e7c88031008648da6d7c5011f4e1eec6f780d51cf93176361904894db448475090f294af0ffc80f4a4b87ea3e8a316c04d22a516ee73d85ba863f052c054831f1e5d187e30f862c81b3035c06c809a9477169c2974a399e92448251acda71f5e107a516cdc306aa026a514c3f50d82412250ec40d22f9286e02190ea9433016420683c08c771d740824627807624f409d86270c760a2c1488449019d285e2008dde942b00dc6d74a09881e37fa503c13b1e0927d63668c5c93e328ec4f08f09023127a60a0909e93a71bcc7d78e8e939f16941fa8fde9393085403749c380d606824e0ce85012926f609d849691b31724450488187e22202147c28f0522020486d48818a960f1c1d7439381020e4a434c4352335214e076886885530fc42a585d0823304644f0428d87a2402a08cc85705520a3408c89c3145a3e1451d86358076446a154c11904c60aa414f838b143a28a41af8880851b0a341f99119051a00f414f82ad05160a440a38852851b28a44de8119143a098c154829f071618d4313835f051a04dc36b428d851a0a2c461c8c311960c0446c49bd8232287413182a9053e0e2c1558a2906be22047818215147207e444b488184c60aac14f8213138607dc44b486786160bec4b741378886219a08cca2714da) (ReplayFast.packedGroup 6 0x49961b0826ea41f1a0422181491cd249947b84edf814a40d21a1c5a5082602041fa931f1dbd091635585b91bca483a032c4f922223f243dc87bd01de03ac6ca819901260254032834303e6091296fc043080200bc96f4ed58c4a123a422cddd06c22112711c6b11da91ed60548e228d5b049c356477d8f6a1df2999c5a71dd24a22712c6571c494a4e0a48fd50906031a3adc6ab0eb544be28b88e68fd3106c14cc7e90935035e72e8db4818f02a401d8f2d02263d440c6931101ae196c14c80c69b9f03b46e781aa9f5f3ebc949425f87ea44bc48041ef927e097a0f4c1e903de00b21abc3571d312bce0fc8af2a2ab01647f6840d047245541e2479f83ee07f469642bf857e1e7a97bc22325ed01262ce80490b6d190e68787d0866f190c19b5331806239b2574ca9d15d22aa44468a88a65f305c6684135826a1dc24a0cf6b12824622996c22118e5199e33286670e614cae660823f17951e7e185879ea433035c9825009966a1aac59744a987ce12a2145c28b201145e6156921881e7029c07949178612245a115c22b22f14b4e30392d2a1cb089c872532980d62aba794d30b1e51462e01d918aa11f109484752e388164b8a376d1730dd920fe204883ea447102c9114c2781f2309a51cc3dd147138b61ed8e2c9b5700cc6d55219854a48627aac3dd1ea9367e1148d9e9c3b047c70e4f7187de3dc200ac191002911e62018478a647057c6094d0f97924c8c65f4367a652343c1b38c84a6530d841b18c78927f0a8c49f480d96c608745aa42b78cd20acc15b866710194c9e20880812543121c950476787e21d9a079c0f301cd48ee029923a922f0bd418589168a4b0f7429253258106120c5b352258a1e3932809cef508a93bbe2388eee9e4b11c427490909e370ff49124951a4f60fc41d746d7849e20a2365c3c71d4d067e16c819e8d271a4c36b455798fa13e463d429f85420a8c14f82a7054a404a255c65f0cba2542224c42308910c8607186ca85ab12ac2ab42d38642042a0d9c1b305a909e6169827907150cfe78d83c481433c9405042c185821e7a069c0d3067d4a3e2f881ed0bed0b0e1f883ac8407100475b841a83bb0ce40ee82c3040538262d285fd0be110f621e84451c1135569478d54a64708fc6745321a57e2d3a327c64f20691d6e23a812104461d6c24f531fa08e36c2777c4e9086a42420cfc1e1033d0e9677783a4a63b4bb4921531b89021a3c25a531982e606ea98ac7c1083d18ae4d589ad0e122632220cef90c124c521ebc3ef21e610ec220912100a60f2401c83e107d212041de83d70c5618f287ecdbf21fa41c298bc3811ced4c568238fbea22f05b488b51879b2a16743ac80111b4d447e8ac84b2936b390c8c343bd8cd619a41de49b3a23e45621d5c3ef08fe12042a683ab08820f841f38e430ac614bc01283c0932326cc4da870913214c4e3008fe0a6230a94150818ca1c71b34871431f807e0fbc221831ea4f73dbc93d530f806244ea986c3d50b693e1e0188f86864707dc0178322a2f305348bc530b826a4c2611284969ba71a3c6e953078a624572847c4d5211d4c161a5818ca6070d8410e826c8bcf1b7472985e707aa156425f844b243521fe200887ea60308a47f54fb58802448c80f80011f694bfe1fb8dc4a5fb122408952fb8a1613fc64350f589ce11c487a52f980fe0fcc7c1523d80a648f2039c03900e54bde10f8cbca5eb087c979c1f721a94bc61e790a4a5df1094269848e81c303840c652ed87ce3c5c79b4ebd80863af43a99050a5d701fc01a83baa5d307fc86a52e7880a08fc36e85e6a5cb28b40c4477380861dca971c05d0ada0f02751c4f920f50c462388ea30622126a80ec6ab1f2210d480e4323808626941918da6809308fc3f387f10c7e01243d887810f822054136870721454b8635591c2a5bf42ec7f184191cda07cc0fd87b91b2a024c1a180d3048940fe0fe903ea5bb19c4777ceef0f554b6e8918bb4a5b311d4805522187e200fc95887930ecd41161e790749bff103c2ff8dfe9d6301ec910464186aa3ac20cfc3550c81042e085819e81cb039482252d7806a47727b9c42d1ee53ce6115814d0d9a3ce296ac40107fe2c3a969c3891ced14260a88508858f167420382c6a353088c8d452d18d564212967c85713d945562ac87d0a1bf14c40034291852228ba50ac63519a1253e02c840d22a9189e51781190522189c4f0429185220462497c92f129e1c04384870b136522a62759128902308fc45d433d846222a2148ceab13c101261ff859d0fce1ec479a87f10f02365411f88151b4e025c13690df067a30d425e80490d122042145c28b05222852966c4f9227d4b2e1f98e7c93bb215c4ee489fa59604622b9c8a3113e15cc44e52cb9d56189a964c1411d254b1e3de8199134d23460a0822e9193232417a88d0a58b141466652ad8e9e00641e38ea707ba16b41d683af084215323b3c54f0ecd31fe63f92ad18f94b0e35189aca583263c01650e3a486438a95fc21f16814af601a8084a5770d2c1a4809883bf077c10a4e6d880239b268cc1a11a314ae610f8b8ca56f00d47ca52b587be0fa425a52b396464acc5c54e55856e3952959c11f167129a653481fd16b94ac61f883b280af015c04d4099809a0262957c72507214ab627584e718f54aae1fc85d0a4eb0f6493a4c1ba556)) (q (ReplayFast.packedGroup 6 0x2c1c57c81f909f2087423a8daa88a32d545ba8b71101a2d8c5bd81f90e210c462d285ff062211449de86e90be2156427045ef824211d421a8ea289c300cc1258b0b15fe14f43f2445187fa48348f78b8a86232c0c5aa8b7516e220345b18b1b080207e40909383203e4b643e08a090e563b2207acfc301e9092e019816f9fde448c5c540f581ea05bc5c9877f23ad05be1fe803701ee48fc144833b052610b40e1803302de4e4c1d0821d0f4e45345ac416f806636b41d0853d0f4e45345c540f596aa2dd45b8880d16c62dcc81b81f909ce1eec3e08def0e5609bc228831081cf16c44f8840b0b4a18048149083044e405c89c93b10496200c07a80e71fea3b3c7138cb481cf102c2d2902922f205bc22985690bde039c270802707b645fc3648da8996b145465a5083a106424c1e883fd08022c245808b07086a13e401990910d3e1a9c9698b10a77b38dc96c5093806647fa6d5c033086a4a5c84892a5062e36aa841cecf1689389e1139083249204f471345d3845a174a7f7c40123dd0b0e76885ff2126144c360854f1fde0b0a9ddd2e3277337249dbc075042a0a9422a53b587923ad473a92e31b394ece09093829d2b104c040822d1a4103660268a2d054a036410a8e94a763093c1b8827ea75f1eec6f791f89daf174434f91f89c5b07e453a46418b4a103c71683ec86b303dc01b8601051606dc32083591dad4b665b9877f17122c8421a803325b14c5e2ff86c3262d1fd609087f4a75b08e42fd4691809a00dc34853ab87ea120c6d8535399363c646af518389ee460a348c79126a5160e2fe85a507da10a434886970ba2160c2f842b9806a1d3403f804d0f220ae2991c15d26454ea61168a28a74f0e4444b4e11a74e3842356c1670d594e9e3478fd09b534a846d453a58282334275dc28b036d34861f885a51d7617542ec85ff1a414e8e2728310911f085c4475151a2a24e82214c48f0a5a10a401653a18c62123c3128554a73f14c401983a2a4cb02ac054848e908718c41f6477d829e210a389c7130d191c461b086a709f619c4932877d0e21443688685f49b9f07fc091835f1b9d3b563478ed50da54e760418f4b07d94e6e1f99295259608ba89bd1371979479e6688d3b23ce31ea6c4c3f920fe4aac3298d218d1e1b4a1f2cd21156505ee78a83e502f6362401181109eef14f47bb526987f249a2690c1f703fa3482534c1f714d13dde0188f77074521de28b8876a6e7345c0d08bde9e6f05443ea461591b6185446f4445888a3cda7f4c15102aa2352331c5a50bfe17c232fc65f0cc63fa2768c3f50bfe3b42849c5ff2125484629c902d886a40b28fcc4e724211f6623a91f88b5316a49b94437886e10bc3ec4f319e6209aa872cb031dfa2dca849c3f50d823b442899092a1c705449b450938a9e151c1d49092a02329dc0358b0e8ccf059c808437f8d9a0fc4306837f21ca438c3338fb89fdf10ec7a486e70e5e1cd41c3867e9f6f3fbc7db50838bfe420a9abc51511cd487e9ab921e809f401c0275225827e0a2c9125017844e405a8f8c51323e14e668028b8893ef27dc5cc9397827e11029cad005171d4e4e8028b64a7234014583538f827e3be2824c44b209137fe2d28dfe8b670f542d9538d88e2139c8619034a71714f48b74d19806240fa5f0cd1917c1236646c8864a7131b0c30b5387a65229fa9c2d2c9045d443e964910ea7074ce481a538183ee30da98ac72b09ea4c529b1c50f26c54dfe9b68bc6a6fb1cac86b537b83f2435a9bcc46f07d94dde0d08a7aa6eb048470945b389f210d42d94ded88ea37b28fec42d1d3537b63558dec92a71aac8fe8952a543103c9505373890e0fb21acc3591f194dc601890baa6df1dac868536da61a4cf67b99260a63f182428e530d8d564c346e64a6388260fd42d285fd14c636c4814931f208e4cf230ac50d0c294dae12f8b14a6d3368c593536791b6237c304851aa6cb142c27a8b98a41f01fc90746d19f2a1b429b1c40f08fa20d41fb807f1fbe052421e81d89da31694768536183422f4a605c1a118153dc60a484431ee14d7e1c88d3b130d4d760fb90d69a7734ec666836319794d6e1518e98a63b171498e4279a57609e29acd0cd21294d5e35181cd242d4d5611186ab024616ea7a7cce31e9e2f229a9ce1f1e7d4d4667389c317a54d3e8958cfca69b01a48e0c223238137363558dcca69704bc9a4c0a91e573d447954e7fa0fe4a2c73f53479e9a2d122b0c56114754d1631a8b488e2b389c15d80fb0e2934ee1af8d3a9b53103c8148da907d94d0e4468c2ea68314ac0164977839e25da16bc123023e2a4a167d18b1c420b3c16b4f9f80fa3e7a99fc0e923154cf636685d08d6f180411386b71fc132b61058caca63f17f41fa8db1208e4c7a99dd00f073d0d0e35584f906854c0e2799303107a106a709c4f91c26444299cc8fb0f71272635384ff0687430c83442b9a16a104c7b1804d006a3b6404e807f139e062415282b901b20d0c4e453379db20fe46d8810d1e150bbe34e82eea66b11c4273849ea52f10d427c900aa49b182476943438b4a0fe46d885fd082601fc4e78343208e15849558ed3252e3822597c223165d485633492149f2b08947ca4a638b4a182c2098a63205215841a15043a49a2cd272bc4af03b2395c8218e4281433ccc0504fd788fa3f5a98fc22d1fb5) (ReplayFast.packedGroup 6 0x340158c6a801b3fd401580f500fe3d3401a800d01fa043c76589cf053e2f440da80330a7a3afc0fc916f0f564df466a429f977e36e45de410f81fa00342d280f507f201fc72d846f1fea00ac087829f17fe00cc4138bad023e4a5a413cff5006616941fc807f1cb611bc1ac8be902464a5a14fc02b001a03f4867810e840714048eb41b5996a2f72087c9d9177503f600680f500fe00d47a68ff50056100408793251d96273c0c381b501fa4a1c14f8203104d24763b187610eba3654812482780fe273c9928ff518b600d47658cd50a0e137e83e919e840700cc4e784f522de14c47688d3b0722080a14fd325186e34b414f8cbc8407146c48e41b5805600347f78ff518e1043e00680f51e9a3fd40158203036a00cc08791231a5231540aa850722621f0c31a876b1832381469e410f9fea06d410180f507f23c5426f8d7109ea41a410180f507f23c547fa81b509be35c427a83590b4a01fc72d80351e9a102c029802b0f7236543d7810e89bf4a7c00641b5840606d4006410f8a2e043a101c401001a3fd401580fd236a329a07ec40123de003206dc5090a560f1406d9012801b169407a83f900fe396c01a8f4d1fea00ac00680fd264a3b2c4e783d717562f945f88bf3176e2f6410e84f502b207e484e91df233d03f67a685b113e23fd46ce8bf3176e2fbc5ec81f901fa041631a8be481fb435c39587c10c8d00362d280f507f201fc72d80351e9a3fd401580fd264a3b2c4e783d718d2003468b8c451a6e3564943811d09ea23ec3b0919e801b16941fc807f1cb60f5c4e780351d964c94200846f0406137c0aa8de90f761ee43ae8d951f520034082811d199d137e62193151871080e2d283f900fe396c1eb89cf006a3b2c9928f4d1a2a32f414f8c2e81fb03d42d889f11fea00ac6ce882709be354c28080fd0406311207ec5011fea29447a68d1707f216c44f8840b0b4a04041ac8f1501fa34dc0ae81231c0a37c43df90ec89bf03d431a802b01ea209c2d889f11b3a16941fc807f1cb611bc7a68dab182a10046f487bb0f821ee43ae872b1b2a389c61c815509be041261cd37b1871389e9a18d129b5703d47a6802b0b6227c46ce882707f2169403f8e5b006a102c0298daa9b5b10040ae84f5098136ae1fc8f150a2e45a420f87c10f721cac6ca87af021e33549bd8d14821f1004237807f0b4a057481c84c304721b6c7c685ff0bf634ec1c8891d021e4d02413c5b113e236747fa88271925367603f803512a23672413c63500fe00d47a685b113e2209c4a88c8f18f2321410e81f922221f04395826b0e2208e46ff8c9892a3102c1e483bd12a1209e4138c131b3a323c60a9383192136762d283f900fe396c7a68ff500a643cc1e48423277637ea413c5a507f201fc72d85b113e2102c63484e1a2420f241de8f4a81eb2bf407a8ff500562cac0da8b4c89bf00347d440f581ea137c5a289cf0792209a26fc0f509c2137c9928f4116362dcc14f8b6289c303d40158f4118d103d627080f5160e276601991d88aab00cc2ef44e181ea16c44f884e10d6e2f22270c4e101ea16c44f8802b13b22f22270c0f509c22c0a07acff50aaa03d494f81b5171532d6019938a8a1300dc19d40f581ea137e2d889f10d6e2d1226ec52b078903d601580f509ba2dc42d889f113b1137601585b113e2155407a89d90802102c0298b632222048c3dc87c31d6e36543b58b1b091232d426e8a091e2a169426f815109b24eb481c44df8912137c4a18f1089bb3acc26e850916f532d6200855522223adc58d840b00a600ac28e86e90cc6282601b8a0893b3102c2d283f100720f2477a83bd1626053c40d895090ab00a429640f581ea1554015851722d216c44f8885516e103f66ac845718b503d62aa802b0a2e140420085b113e244443dd87b90f8637bc3d7876b10aa2d8c5b9812302ba03d407e485587922154406455588023fd401585550efb4a7c8f78ca68aab16c44f8802b0aaa31a435bcff50816014c1f890f322420f242a38dfb25c60ef471286b71d6a367473a45558aaa00ac2d889f10816169459889d907e244841e484570efa49ea504c52b067522a67fa840b00a60fc487991210792151c6fd92e3077a108471286b72771203620580530b4a0fc401c90f322420f247748dfb077a108c7a58427041a11540a787e5854a3bca2aac02b0aaa4a7c59a46eb80662cdc59c85df8bbe3afa2aac02b18d2138602983f121e60f246fd8dc91d69115e1f8939d2241114694d916e86b300d409a429f823a23ec73c41b58a0e06d207ac457115100ae784802a81cf10a4247842523b500ae0158b46814f08e46ff402b9fea014c76780e7014e00ac8a480f50409092e8d28ebe840b2c2c5818b09162200cc0ddc53d226a3c6a015c0a701ce3fd47678b0b160614f48a087ab0e7a00ac9d48aff1622063e0fc8e5e81eb1b340a29149264a3b442ff8513070240f439a87390aaa11743758b6b031e06ea053cff51d9e2d147f78b4c805716c44f880e708161694300902900a600dc07b813f1c620a7c1028ef3004e00ac053835881cf039c7678ff501ea2d141258b0b15fe2c4429e914103f24b720b7d08f078903d607a8ecf262e05bc5a2431182be3ed20b7c03302de2c248ad8b0682df00cc7fa816e81eb039c7678ff50816014c07a831108a2092c5858aff1602))) (q (q (ReplayFast.packedGroup 6 0x17dc6e08b9309ae13647749044839704740cf800d0ae207f47568217039612e427390350f821cac15c83f11682092c11c826b043608745a18c5d053e2d4a125c40b04950a7e28a90cb053d0f5e82483c485b7112c25f42b9823a072c01785df1689072e27c819f01021694205800d023a07f47568571042e072c5a28ee907e245ec02c85b113e2080c5a5927b1fda08e415c841f0f821cac135821b043a175432085d9168617ac5a986c9078a19c433c84c7128d0ae61f893270b6227c4040917b24f601642d2840b1dd215c401f90f91d2a111c7e893170cf22dac66684c7053f19c44a3424b80b2370a101c8011136132428b41cb89f2475a0cfc00d033e0474017820304962c2c2fe911d23b2072a125c203005e010c12582b905b617f414f42db96ba2e7c27f93588573092c01785ff053f448c0e5424ba23a03f45ae42038ae207f410b90f1114217fc58884ff23ae2c0c1f886712196228a0cfc601023a067c0e58e7315f907ce017903f15f9072e2d28b030802010c8788b751cc6071611c89c0833f0474300819f038a447420585a5205216c44f88b0b1726010c88887b91b2a414411c85f50bee15a43778fd10f263d2487c41c595fa07f4017840121ee26920dacb0b220a2ce20cfc47109ce0ff488e83f1023a00bc20585a50c0240a42d889f1206a1eec3dc8def1b2a1ebc0cf8b0b00863f248338095164608e49ce85f70ba21b6c34f84bf08b647e20cfd0350f7a066401781fd02c7269457e41618d4e4e3208ec00d14cd03f620092c7203d03d60218db280ab057c2738fb0802f0e5c017804300f6139c81a8fb10f761ef40b081630f4a066484c83a3134a10cc0fd81f30396005a015cedf1b650036006802b01fa0fe499b8d8b259e36c402a84131ec6176c129806b1db204ec9678035009a02048bd8f3f01b2423c0cf821505b603d206cc04d00d6104c04e80d9014d03f65a3802b8b6227c4006804d00d6104c040802b07f24cdc01a8d8b1db2176c7b18db104a6371402a917b1e7e0364847819f042a0b6c05380f596d613240e4802d016e23f202ac5db04a601ac15c84131ec600d499b83f9009a02042d285fd20523cfc34880550b05029e972809a80573fd4053800d010200ac07a811d139e03f48678b8a81fb00cc0c880fc823b03d4019802b001a3fd4053806b036a04745ae8b2317162e4c0ac84f507fa06448b784df082e14c45b487bb1da2052c36687a50a3648141d041b5806606447fa849101fb140410192b3051903d62d889f1001a020407e80f5168903f6015800d036a03f40408b6707ae2d1207ec1910b6227c404080fd16e106d624881910b6227c40408b4501fb22a4406402b8b6227c4006808100563bf44e78b3501ea276459840f580722542015cff5014e003407a8033005603f459c824b166d03f68bd8ff50b6227c4026806b082602047fb8d911df6370c0b6811d01fa2e2a08ed1410f4e47d45a5402b9fea1244015917b1fea16c44f88ff71df602742488033073a04745c98b2308f6139c94b843502364a94848871506f20a5c34f8a58823b45043d3914d169503f65b3848108fe0bc422a8b6708fe0fd42d28b6b078a3bb476e90010ba23f8432c822d06f2487207ac3931689029e00680a701ea03f49d58b4900661404789828c81fb03d4053800d27563fd407e8b8b1fea00cc8ad8b9281fb00cc29e8ebf0f4e1ef48b78647171103d600684130b4a03f45a240a7801a199c595402b8dd62cd2006c00d014e00d40158ecb19a203d49928c23023a00345e5800d00564c9407a80a700fe308c5b3846f006a3b2c03f89cf1e9a33446778155080a2474278919f1981036e5c08671170d029e0068b4681233fd49da402b801a3fd401580f50122029c7a68035036a2fec6b08d1d03f2036c2708c4902aa18d4668821d0389036e2d280a700fe0fe472d803501220e74205805309160a7c08d80da853f00ac00681b517f602440198ff51ac214f40538f4d1a3a07e407a83f91e2a0d64668821d053e357c0ae8e40853f1d8c3b0876d1b2a07540079352836b029c01a800d005606d414f84e182361dc4997429f812200cc2d280a700fe0fe472d846f1ef603d20e2d1410dfe1e8c00780131b2a364c87341b581ea0034053835919a2048c1fc85a500fe396c2378f810121029e0068b7d014e024407a800d163a00cc7bc40a7801a2df40068ff5170203d405381b50912020c006840b00a6169408d812313de334491880370152071428441b5812214f40538489010603d4006840b00a616944f784fd210a00dc0548509036a33440989231038b401c7a8852b02f20f147fd84d90bf506d6006840b0d4e2e1c374852b0cc5029e0068b05012203d4006840b00a62dfc0ae847109d6142492784050b4a36543d78097098608e436d852b0bf5024607a800d1fea16940da807f07f23d3442b8d9d1cb634446a48bed1a8a11bc0fc829f1882285408f8ff51a9207e410e835f038a351c27e87110122029c6a741c5823e055420284eb123a071214fcf4d1a220fe41ac8f1519a2351c091821d06be057427581a71f321da20dac00d036a2dbc006829f145e1ada14fc3f121e6014c1e48dfb0842102c1de912100562c4c0a78eb51b920a4440d8766836b00342d2840b01fa337a087d289039103f6041805307e249642708ee881eb) (ReplayFast.packedGroup 6 0x10ae00d807f07f23c1c0f9917b001a17f42d889f1094907ce00d85b113e2093c167840b0b4a40a403f83f91e0e122c2468489020200340f9842b0a62213c10b843b097e194432b85d70436137c2978ce1079e24e424c8932897f10ec00d807f07f23c1c20585a5205216c44f8842b049e3b8429183f900fe3c1c244840b0b4a122c88682b508aa476a21dc01b085610ec00d800d00fe0fe4783848d0816169481485b113e2122c215884f059e12969788ee08857006c2d889f1059e10ac0f94481a1762ffa215c5a500364aac08d807f07f23c1c2d889f1097d0b3e20585a5205201fc1fc8f07007a4e7495892ab0ca604bc00f41f388161694814801b00fe0fe4783848b091a1224080824f08de16c44f8800d03e617548bf8531109e194434f8ee10a4617d411c92f1090210ac26f8ebd17ce08745ed41f388161694814801b00fe0fe4783848b049e16c44f881f3059e13842b484a48a5f07dc0fe8d1689bf3e1c0fe84de89c3102c88682b52026476a26fcf8703ee136457342cf83e6006c20585a5205201fc1fc8f07049e16c44f892ab09ae0b3c77044d9948629045ef80171a59135e20585690a5e071c88641f3803601fc1fc8f070b6227c42d284d103e6173425fc01f059f194c167401f881640a477085690a5e007c04341f3803601fc1fc8f070816169481485b113e2003495581f3097d13460868800897f4bc4252cee10877196432b8e20849f006c006824f0b6227c4782811b00fe102c2d2860120520fe41148f0722fe1a3c2ea86510da61904756812f08763b3456a8a8115a64e0c54a443b891e1094298840b08de0e7401993a11cc2159411c83c500820e8c3d18d9520a24a5c541429f8a022a9a127c01b1e0a046c01785b113e2006c03f840b0b4a180481483f904523c1c8bf868f0baa194436986410d3e3ab4237843b0902123c2128423097e398488e85650b2e08e41278e09078a162c3898041094a0a7c5f744bf803601fc1fc8f070b6227c420585a50c0240a4114917f0d1e175432886d30c823ab434f843b09023b348a844a58fe60cd214fc4f9093e1f346db81990f7e36cc81a829e8903169481485b113e24e742458ee1109e148c2fa82390902100402180950ea21d4c6f781991b66356499a8d5289032fbc9c68bf0887716c44f8807f08161694300902907f208a4783917f0d1e175432886d30c8214c41ce843b2742123c73085650b2e1094211824f1c12162c1e2871300821fcc74e443b87f2169430082290baa14c401783a30f4636542d889f100fe102c8148f0722fe1944756846f1dc2148c2fa82390856285c5e6442b8d3e4cec21682ce85873e4472e90948037006c5a342b98df614520f9c40b0b4a17f481485490a86173c7708f0683b722ac45682f5115d067e0cf8bca83972524380894a833f23ec677416387e238442e8411d801e4252069c3cf113100a6202905c804f269403380ed177100860fb88a0803704740cf85b113e21694205801b0ae239842fe8a630aca38243c382d900421cfc1e28923004e08e401785a50bba4434418881d1046076c0f086610aba207c3f081f703f6034c19a8afe804f159420585b113e238242fe85a50f0e0b6401083c5089600a436d8e6104724c9415c8b4b07fa009c02181ca804f0ff457c847b09da3f9a00dc02707fa067c992802f07ea00340f9842b0036085c534881f08763c1c240847f02c6274470589d482c716c44f890aa803710ac0f98027033e102c2d2860120520ff4992802f0b6227c45a681fd0876006c1618f1b0f7a06640b142c39622382c594401b89724c94768854f0a8e390c5b3801b0586061c492881d02b2374221dcb031c162c6a215c1f30856067c1fa8db108fe12042d889f122f6020420585a504362d147a489b31dba12942b49071003e14ba215c19f22f616c44f883f51b62120423f90ab001a009c0f98ead14d2085c5aa842b16f63c6c219c7c10e564634135442b8bfe0f3c49b41f3804e067c215932503e62c8c9098b0a8857009c1fe819f001a3ab453491ef005e16945ae842b043608745148b69173e48d4279930688570ff40178f870a623b445cf84f31e36400c9ac87bb0f821ef4216800f0eda1cac0cc81d104de019c149836101d2418c5b440278866067c0068027042e29a440f842a804f16c44f88601169a07f457e8401008600bc4d287431b2a025411c8027169510ce0cf80810857273c5a543d7986e419c5ef42d98b4a17f481483f507da412c8238ed0804f0f5c4e78021004e11f420585a520520fd47c685f50dde15a416c86c70a9e195c1e784ad099637ea1ebc9cf00520084013840b0b4a40a41fa85d10d8e1ad48d382d988fa18f42278dfb085610ec1e742b98816169430090291cc215941278e0922f20f1437782072456113c42785930ac219d214fcbf1223a3012125c3fd1bb2105a101c4d90789072e8288d951b8d067e5a4820308e2139c1fe81cb033e016420590350f721ebc5a6856507ae3822101c4f9033e072c08e800d0496080c8438b4a84070204205800d0b4a0a7c88e8ee914d2085c101429f9002054402c829f03ee2d6c5968b5522c63d9c58b429f801a200404e805908160a7c44c889b079e145c2b284d11c110a7e006840b042e084c16c85651c120f1426c8b370a2e214a125c0810816169430082511fba)) (q (ReplayFast.packedGroup 6 0xfe478384852542102c2d285ff0dd2058c2f88f490ad239fa00fc01f02f6095200fc07f07f23c1c02c801f09bd0b2601891d8850f10cc20c405d803618d402e424f87f2169403f840f07da4a84300822920520b220f9d3af2069058600d80558452124a00bc055002d0406090929680bb07cc00d810100ba093c006816107f23c5412a807f1e0e11bc20585b113e2169415b927b156a01fc01e8d21043641fc2168217155e2ab414381f9114221142ff8a9f26ea2a32143ca8726ea2a6a0b0c00d049e006c1fc81011e2a07cc12a805d02c20fe478a807f1e0e11bc2d889f1156a0b3c14381cb8bfe072a167cac1253e29f2143c21d050e07e44228abe850f2a1c54d8af5024227220f9c01b00fe0fe4080917b254216c44f881f324f639fc03f83f91e0e01642a141f3801a006c080807f07f23c1c78a805909be0f3c297907482c717fc0f94101801a093c00d810102c6095410b805d155e0a1c55c81f9114217fc572851511350a1e5628a9114fa4ecc563425580fe0fe4783840b0b4a39842fe854882c70404127801b0b6227c40bd816308560b3a0bdc07f07f23c1c245848d081616942fe8565205238d4427817b2555058e080805d049e00340b0800d02c6087400d83cf156a0a1c572851504aa256c353899b0b962662143c40b077a4b8c03f83f91e0e16c44f885a50bfe44342b48ee10d7640ac92486591c41058e0b18ac484ab2b6457a855515e105ee35d84d71dc1058653f8acb1fde2b32080c01b00b20174127807f07f23c1c205800d0202137c10b817b007a039c31086970d1e3c2428b878902c2074c5739137072219e412a89910d4e3ef44d8425595ea07e466641618a2e1e240e9839102c224b469d8aaa83a716942ff87f91c1d05ee00d807f07f23c1c02c84df001a0f3c83a908f1001040600d917b00b201fc1fc8f07081616c44f8800d0b4a007c2408100803f01fc1fc8f07091612348bd840b0b4a39842fe8565109e09547ed92ab1c120bac268817b00fe0fe478384d10bfe16942e686bb003d058e5608ac90aaa2b1a080c12f0875017600d807f07f23c1c1278101094a017424292a108de102c2d889f1001a1694934821b056e0bbc0b18f49237641fc73f928b042e10b42b484d7147617fc2e58025038e432c5b584d3098e17ec11c825705420d2434381d303ee2b9c0fe9381226e4dd45ef41d3868224bc09d8cdd199a241c135891703a5058e006801b00fe0fe4783846f049e040425282870bfe17f40b1849924d10d061c88895114a225c44d870b05f63372164c64109b10a1e1278101094a017400d807f07f23c1c237840b0b6227c400685a50396157410b83cf02c624da0e5c40b0b4a40a403f83f91e0e12149508dff0dd217c4947856904ae18f41a486bb0e62192c955416383ee2b9c0fe9381226e333409089c917bd05860e5892c80bb01742ff801b07f2123c8dd90cb0dea145403f840b1e0e040476a800d049e085c01e84a50b6227c42d282b7050e01041648161219a36ca0b0c21702c6058457342c98c621a5c73f85c910c90a1e2058ed50bba039c34186970d3a107c3dc87bd1b2a06641eb81fd1b664654494894b1292251c2558045008e0b2414383410dfa1b821ebc16303ee0f5c3cf4163929625244a386fd1a110176247840b0b4a40a4006824f003646ec10b807f07f23c1c0808631094a16c44f881630a9e102c814803d0c6201fc22c805d221a0ee48408fd10d2e1a3c2fb825705420d2433f87310a2a1bd44db8ccd03ee251222cc40b01ce1a5c34785f1251e17dc295825707760a841a48dfb0cfe0ea43988515136e33340fb8458891f1294080824f003601fc1fc8f070816003424785ff0bfa3b548a8915909322b9c0fe8161a70244dc09081608933086c01784991f0e42ec29e8bd0891f1294080824f0036003401d852c88471a3c76a848f24ca1aec2118aea8a5b01fc1fc8f0708161694296855d9cc215262b284df03d64432296c07f07f23c1c20585a5042e4544955868f01ce017488683b9113207dc57381fd27021e7c02a8bde89c30fe403f8f0900761382252c4a5003601fc2d889f122f614b493d83f9264e3c1c02c8e7f0a872dac297c4d51001039e20580e6894b1294006801b00fe0fe4783810100b2137c296894f0bd6370426a90448a5b006c784803b00fe0fe408084e082c307dc573879f226e058466644e180b2102c04e8801014e14b475744a5803601fc1fc8f070202016425284df8816159470483c50d2e4bba252c24f001a129226cc5d5109a45fa252c217114207dc0fe8cc683e7006c03f83f91e0e102c00685a50dd2198c2b48da90d764aac325872f098e4112080c24f03e6006c2d889f102021294215c07f07f23c1c20585a5025e3a6c2498447056e1724770842b0ad2009451d44a58036040403f83f91e0e102c2d889f10b4a01648bd8481a73a1344215c03d091612342448e7f24ca2dac10687e5202504060f985fd0bfe006c03f83f91e0e1224127800d0856129408084810436124a240c02f09be14f4240802f09b207dc85d8c0f108a2fa225fc361108d129629784930933086c6728ce121e22fe45ec884517c9124e01d812f1fd512065738480887745ec02c840b08761292215c01b00fe0fe4783840b08560164268843b8916123424492650076196c47f852b0925) (ReplayFast.packedGroup 6 0x26681d828b024a005c00685b113e207bc67481b71e1200cc0dd84f304c61bec5028b6d173a0d8410e8849013229da0f7c3fd09e600344f48b79006608141fe81cb80664e520dbc4f3033b1bec9ab4125801a04940ce81cb03dd026679e813f01ee084488b8099071a06da0e5c00d1f8e2d420cec00d033a072a0f7cf0916c106760198f090339072e7848b78833b2e3c5b686a71ddd04960068ccb0df60034113837d202e1e1414186fb0396067446f4017824a33bc0928017094a123c24c86dd26561bec006863519a20d84255878503de265a255c96b069a2582252c125168d126600b81251981123e092828b801a33d2140c83d0de507ae12d88be824b3c245a581eb002e00345a8828115fa13cc1fe8491032208fc5a28fef2606106c3e087b90fee36543d792e71ca63a3c6d38eff0a42299c025855b0fbe1d7c092828b16d20f2c1a4428b828a096c4884281801a005c0f58b5107ea2bfc36e83fd09e61bec20d87b90f5e406c58b82810faa418447a4281935e3754899420587ea1b340a2915f227610b4298924483d72d2c5a2803322b62d2200bca07168e003400b8b45040a2d2c00681eb15fa13cc0198f1b0f761ee43d287af0742406c216936a83d713cc5878a05050207ac53b42819f6209860a8815f26d108165a280330df608141308b9705022e4a130c03309e606ec5ce8f1b0f761ee43d287af273e406c1a88b2283d7083c07b813f051638c474381b703d60982140d1931d7d005e5a38017001a4514140848f16e6124e0199398891f40ec246cb7906272c3c94f8b8e85031bec1a686f11baa1e147438621038e37841404017968e2d14019801714c2448c5384017969613cc5a484710cbe2bf44ed80168607085c1f288a085ff071c1a682ac85fb0bf4486895705fe256217ec2fd06260c0c4b742fd922a0bf44894025804a123438687071371123601289970e06264a242c6f50a2a0092240c8a111ae099c45f4459847e22fa21dc6f70de20a84310867a88670f64869442b84c64bda211c1f715e50f5e3358e2485eb0aac17a43ab81061ed20d7c1af24310d2620185e6868301ec8c34315892221820eec26703b90c1e0068f26860b0ffc8cb43018df634d217bc3c7075501ce1d48072858f01ec16342f5856a3952177d22919290a3627c828c85b30f2451c420b99aa43d4668419f86c2067a00dc01b04160b642818c9c82b305645f88c9102aa310a0acd323176e05645d541d39356074c4d6401b8036359c65142d989ee13a464d420b8a16082c2798ca484cb228445b8265117d0ade63f84f523710ab647888f50dfa23ca12bc9af135a1c044c64255917222ac18088ac849f235c46782fb11e5076e0ed824f061a0c0c465424f915a0be445741db90e621c417b887483a71bf44d741cb91ae23c438288f4838f23cc478870911ad070e46688d305f623a20c2c18503b5039e073819f92fe25cc1808994830b061417e906c830b230418388ca82f705ec4bc898282f705ec185830112f905ee4b682fb12e104de3c488e681cf219c4bd82f51309017646188c905f60c2c4604029a11e37ea013c65322ed00964d789ab0e0a263200fc8c511660c5417e88e90f42233200dcd771959003600d83f900fe16942058f07003e273c23f8025001a17f42b28e090f0e039c16c400d803618d402e800d1566007c2d2840b003600940138029056e040e09b920e8053006c01e801f22f60a3c907402780ba003400d801f004a169450e807f139e0fe4783817b05de009c1f28217079e00bc611892702062f2c0148cee804f0f9410b8149004d05ee02e8a2f003e006c0a4807f07f23c1c2d28a1d05de0174668800d004a0f9410b8027079e45ec20583f900fe169485289271dba0c1449c4027879e2422012c62702f5007e00d8635003601fc1fc8f07004a4474237805d001a007c1148ec12626009c298869f15b62b44782811b02c310d499d401f80fe0fe4783801f09be016412a401f8bfa102c2d285650f0e01fc1fc8f070912122c00f80e7855a0aac82c402780ba006c03f83f91e0e009488e846f04524c4c34f8f050236337c42f8cec804b003402e8ab3003618d40c280e706820174006816107ca085c013801b07f201fc9508f0724d20bbc2d2840b056e086c017805d19a228bc0e5927b03a6362473f813b0b9615a45e58a3b134a070c01281c70e8a2dac3b684d303a217ec149891704ae0d244834027868200340738161030a01741f28217003601fc1fc8f0724d20bbc205821b007a00bc02e8cd1004e04ec2118bcb134a1d143a5875d0eda1cac0cf8d9903a214c448b902b0a2a1bd4137890b1a3a0484618419f802633b461187f519dd009e02e802f265e009c3a1819f1845061600680e702c201741f28cdf1796010c7bb8cf082c74c8c5e540e7868205841eb80590036061401e805d001a0f9410b8eab01ce058c0e9d1e7274d039e00d805900fe0fe4783840b00ba039c28b86970d1e074c12743d7803601740b08a2f001a0f9410b8f0907ae058c8f38391079e24aa1ebc34109c2006a1a0c9bb0035093e8f383910dea24b20b0c01b0c6a006c313807f07f2102c11493130d1e3b04783824f02c221949d0405d803624f402e42cf843a333a0bdc07f07f23c1c20589cf0b4a18041149313205228a476e85691c69058e8bd801b00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3382125d17d18d1064e260844b22a9008621184710326139c2aa817d0a96160c2b08021179210344008837106605448139023049633a42cd86db1015008610b83950042100a2b0c47109ce20dc41990270ac2164e2528ff517ed162e29d8ce48b07064c211855502fa160c07e8ab08807100c56b4583a06a1ee423883fd068233a42b8cff50ac30e5492b8ce48abb102c8e245559fca064a274c1e90789064e0be8cdf032633b21e6c1a11795064e0d08bcb084611c41cb83cd080a15545598043032633d47c887a31b2a3ac4274809483270e5c0c98e8e8aab0f34559877319e10f360be8cdf02fa108c2aa83cc8ab70f2c91d90bd0a564baa2aac05323da135a2a8c4351ed61f3c24d454b969215245a391f7084515260be8b44836b06d453a44bd897a0d02274c59b09d10836893880e82fb083449e817c8007000c0049022897b205425e8f5c8a87481c7b9895282fb05f409b8eab041913460fc853b22310836268820c88ff3a1423f452f842e2282296c4f52085136629d90fb1b650e369569222841b0e3410b820d11410c0e2ce9022841b07dc716417d82fa33ca0f4c42723c6033a0bec1e902fa085c1f28303041a14bc9c28920841b05f40f483e5042e087c26c41e982fa0f24029803925f2087c2968f8307b20efc407842703d2083421085430f1d083610693b68a8718942a8452d8462212a0d9d2bb0365100e29d894c860705f420183028a430fb42f683c4879b0f3489744039e820f24211851713320f3627884e5193505f621183cd0a5a3aac1e389050a8a00f4201817d1eb6061c0b1888282fb0f1c0be4403878e420426284030a2e150c272849924b614822a1cd65043e07dc24c90d517f5100e1e389050a62420410f84c515c639942018aa509e2145c56d885d10b611c43c5449b88e21394355849a8a5f086c11093a5092d14b610f83cd084629bc0fb852d1cca2df2296c9ef13da0f1c23884e50a5a2e14753840b215e1d3c2b292ad08962c140208e630be2101411c86db0fb514b686a8b05081a41d450c80590896156429687771e6114b620187af0f621304741923681a303a40684521830e058c44244d38036239a1e6c4d3079a087c5d4450ba24e03dc03a44f7a5ee4b82211c423198913661188920884713dc21184d919fd13de21184f71a020e5426b88eb0a0714ec6ac44f7884600e402983c910b23e0c1ec880f077e14ac1dd44e182aa467a26cc21703f2228226bc541241513461e488de88ff37243c74423998a1364268842319de13846c18a5514be356c28981a1180e2e5403f81430e9a0fdc57680312066274c84c83a31b0210b4298840b1fe212c40ec847f0d7a135c4da44e199de136427044e98472398a270cfe519c5137e07b923c89b3399426844d387e610ea268c38d19de10cc67c8ab7239a1eec3d28f9119c5131e0009166898b0f1c2b2840b13461b2a253cb7303422c22211c4a7127a108a024c21f0a820122255c23f0fa1129e09b8cee894b00d41e587fc893310341e380590782158c01e817c891f087c89f443ba12e3fd403990f2884733bc1c6842308662cdc5b98b091e5e29ca219c3cb11bd108e0d08ce2871b0f1c46f405b87de0f1c3a78ea70032016c7c583ac85ef2014163c3c714b504de28b81368573437466a42a9a17e0eea0c9c757058d02660b880990866064a108c2f71b76103475041c787e24484039926c8327003437d81931baa40ec04c819302e2071c15c84a724d9071e04c800d0df6064c0e382b90d8e19e472c82171a66108c450419382e2064c154800d0df608442a581c70b6227c404c851b055a14543328fb920fe490c0a285d285ff170c1d492b480af015c7634193801a13cc1c686fb0572064c17f438d8df626b41a684990dfa24ec4d541c789e605c437d800d071a1b740e38211135e10ce77582b8838f0e3436e81c6832705c41f886fb001a36fc32481930cf243f421982a50546189400c84550a520f121a6c6fb135e0d346ea848e838f1bec00681c71baa23d20e3c00d0df610ec47a834d038d10ee21d88f489331bec12b848f887618aa1c6c00d02e23b345a84211a3a6375415441ef801a341a0b8c17119de123c10886fb002e06dc1c6850b03dd0e3624781b70422005c37d85190a161bec1c6448f82e2005c63742a1880e3d12108d26b036f2d2c0b8c0170df6084424781b70956126415083910df634ec66883f5001a33d436e817119810a8637d82a082e31bec4cb86f706a6474c0b841b7891e13dc00b86fb0a3212940db84aba4d61262252c635093308445a3448f802e084463541ef8a3607bc0db438d8c6a06da1b0d1d30de21a5c1f643498f821ee43fb87af06910b6e97683ec8543146c0f74211802e1bec28d8098840b00345a841ef87ea3ce20dbc3911a7626320cfc40d00b21b741fe84f30f72049482d87af047215646e084c50789026627988e6802f026400b800d033e06dc66a83610df6098c46b893f204106de04c81b71e122d6a0dbc099036e3f1c5a541b7802e06dc04c8729169506de04c8cef013200340db81ef1e122e220f7c1ef1e12335471b8b2108ea43120f7cf09172d06de04c819f93d22d2a0b8cdd50542067c7c485d08133005c37d800d01321bdc3c281711b810496206805909e6100c36e87c10f72416c3fb87af0ab2394c1e283d505b5) (q (ReplayFast.packedGroup 6 0x4cac668822d043a2552013c0251e12049c01280171dfa2f2c0938025002e036c20483cb247633b40cb8025024e005c0298efd19be08fc00684fb086a096c4b38969004e19340c740db8df62dbc5c08b7d01b614f40fc8033086a0e920cbc28b004b3b3c012418f8df61454156840909960efa0b1c2451bca0f548618414828310041fe8b08804b05040128cc88283009467389c3004a078409382890e9a05046008033086a40141d083ff0f56304439e8ff518162fd40c7414188024a7c2aa4025824e0a243a686fb02c6014c0f59087094a103437a8515072a28b418089a9028242cc6aa92c30df6065c194868d00490c0637d83010daa26b20f5c5711a1e07aa189c53922b90a2618981e1024e2ddc4e180330a0a2c34834915f22ba47643dc842d1f462e343d782891fea0f2c5928ba123f6406c2878b948627058c5a2425d8692106a0f0c1e119e5082691f831d1e59078666f8127168e1d3401a813b010a086c8e186a319d9049e1048eab024e0edc0f08efd17ad07861db820903c2014c6e28df507f20f2c6758ccd1fca0972188c23f19f908260f081271dfa0d740068209199a0c4478183f116222e9420483c9101e448411f8d8d12c90c4677e8ccd001a2dec96a8b11174a459c000912320062e44216847d0a1e3802104c12706ba0034189831103c20d742d889f1001a049c1048b6116aa0dd68968b5c8623049c1ae800d06220c4e1f883128623049c0f0835d0b6227c400682090a223bf41ba8311070e2dc21bad2d507861bcc3dd87a506ea100c211c0332721100e37987bb0f4a0dd48b3800107d3448c5a443c3961e3fbc5ce420980a610240f2851104110d765a0812706ba0b345a9435d81ee3ad41db8ba3076e3374110835c876f049c28880f710da239c234845f08ca237c47888e311c216441db8e30870f13e4473435d846e25741e5904d0ac107865a38f0919ee049c28881e1168e00d46a04209879648ec10490bc86271024407850b2241039e39a87391b1e0b44073431188fa4e3a166c51103c10826229844f0ac6159c3db8e230dd907861c08168837310b4692416981ee42e2093c1371e1204dc00680c1024d05961f8842d07523b5a060c0f707e23c0c1e490f3224201d4029843f0a8e18e41e180c1056a4ee2093c137024e06e46668a2716ae278c0b2939716b105965ad8a2702ca01dc57f416596aa05941888b1682cb03dc01b89e3144e1b640b481651c3e48f20dcc127026e00342d88b4713e206e40f08b7b13d64e5a0f0c5b113e227dc2d889f1027e078481b87bb0f721e946ca837500ee2c447ae815102be1b6459441e1940a11045d241b9826e00345a385b113e2049c0dc8b7916e22dcc03b80f7006e27ac581823f0c9e48f458d8209059906e609b800d168e45142498137168e049c00691450b6227c403b84ed082e1eec3dc87a51b2a0c4c0dc83e9160e2c7c11f815f207106e6144842d1d01049e09b800d024e2d5c5aa8b5d16c22d6c27686c4824f2d141ae8137001a049c0f0838703722e621c3c1b9042736e45cf41e1a28a07848da8b90824f0d7409b800d228a084c093838717263fbc584438789da105c3dd87a506eb1b04289813f1a4a468c7df412786ba04dc0069145024e2e5c5c483871611049e09b835d001a049a109c213173d049e8a28375206e1ee46ca83e9160e08fc0938eff163d0fa62769005000228d457e4387898e40121bacb0f171e3ed4093815f164d0d7609b8b8706ba144c4f789ed006e04fc77c8fbf207a0f841f48e430a46014c1e284270a4d0d765be8b6f086a2e0429e88eb2492238203bc04d079645ec03b433f88024422166c0f7006e1b6491f816902ca0b32093c0f7006e049c14480a9247e196c168917708c106e628986c11c7a0134040803701ee38cc09f8e4d0f223be47df81b906ea0e1c206908f224e0cfa0f0c04d010200dc07b8e330f2245ec2068fed100228b40f0816d059a1edc37c81ad019607a4944914e84272e1c7f78b10826f008466480dd127a100c09b8212801300247e54097880a13ac2388e47012e1f242ce925e812f05742388e4702461f243e98d950f5e497c3b58f191d12025c26185a1034e012c7fc834506b9100e06e8eab0846008406e8cc1080610cc49e8d128867480c6604403a3ee32fa1e6ceb500a60f2401c8ff508760f6423f83be84270084660417d8cd20f0a06ecb410043008449e80dd0a9104e60c38159111103760d0817d17a6084c09c80dd02fa108c55d8043230231ca09cc17d02723432198c1f726e109969498c60842710cc109425d9fde3612109c0dd084605f41fe91ef1a09063627a854a82fb3f9406e41638866135a09cc0dd004247c421140e18462097419840dd99e60f3421180210806038449e81a10b06087c0d08c6b02ba05f4240931102c60ad406e82130462099409c88091f89058e0c693052206058a240c23110f905f6668823706be22bc714887c81c3108c0be8021080624f407043558b3a25020b1c355090103860d0821f01c204cc0c3816310fa052c11b40e18342160c2cb81a109060f2c01b8e6b1ea203822cbc21f072a15042d14583830e058c444440388063e145594561872a08dc4af440380421d345a3402182fa00846738021080633ea2aad1ef219235e22a5cfaf083d100e211920d19e600860be85550042) (ReplayFast.packedGroup 6 0x5aa159cb9920ce2ca214ec01d0c4e43c401282078c0a103c1e386cb0aca0ef4229844f255a17c43c386ef040e15342ca41f585660bc20d5c009003a2bf20b5c605078e45841c6415383fa3a92015d153165500964fc89fb25bd00761f98dc5007a01fc313801d08ea00ac0a981bd02d632ec51282291fd6046c7099383085a32cc83f8793004905ae021800d036632dc18e911082a7223408f850108ea00f40a98c11110218d46068beb01da46540fe87450e9201e46f7876d1be21c7424f81ab085a0c2c18790df20fd054e0068bd28057007423a862700563ecc0a9927302d6322a0a9cfb3036613e488887bb1bde1f648789273191100ae5ea8bb30c4e06cc5e8811f0a02191c17187bb0f7a1f0c6f7875d03321ecc3b5919b1c56041c70b80ed035610bc03381a5040207d40ab815306d21e743e2829d089a1974236401d8c4e00740158c1322a62ec40068bae80574c2c1828043067e00ac4dd8cba80574c2c1f9800d14463a6c223843f0366381c65b802b19610cfe985915306090c763de81991b650c1618e800d060a2f0218ec9bb18210c161f9800d19b228440918e9b085a111c21f8e0721ea301a0decbc1001a2f0a00ec627003a06f461681b3185106f68788ba6803b189c985801d18ce2ecc35590f1037a31d40d9c3c7120a151484083f300fe1b2c26292a107ad007698583050802007435581230365007698590f119b64c2c1f98a2b003a335a182d30b178e0b8e28086470f7637bc06a936c83e712249a541bd87e6288465c8e9b087e10b42238e0703e632ba0d9d1fd1f41007630283c722c24ab46d2922280132ac400e8b45001206cc39491571842333c0de82e30603421c67142e38d56167409083ff266a1f248e78e6e836706cc0deca0719cd06ce8ab813b07fe2f2466780432382088c3f3863f24de36543e08ceb0126428c1c481bc801300745a281b318d249ac6108ce707fe002418241c58b3a11d41ff90a3204e1eec3dc839b073237bc738849f05c61aa40e242838de609fe0529194838b1a8430e41b38366015467341b3a2ae0c7406a91c1199d007600e8ab0815b11c492f401d99d200740068ce6803b2d1419f862703662f2414180ad003a3084667847502d704841a140ad8c0a010c200837d044a071413f401d805e04a400e80ad19c6333c27386ab03e63f2421680e9007636f2056c129216e0894056801901160f640f2401d82521814207816b091220e497e8ffd015a00744a1808707ba202a141c1b3060102b6094860506fa0894045828327620f6c056433f98d206cc8a98bc8840718142b282030be50c763dd8a5686032f248788ce484f3003467441b39d5a33a2051c7c30ed61eec3ae8def023e466c84d81a5085a028a0c5cf4303163d72013c0270a32134a037c04d04f206cc03742e99cf608fc3f887810b3d0a2e35585411ed60a2c3d583d523210b3637d82ad8c0604da145d00f1ed50a2620483cb217a014c504424584422e0a10ac347069643ba057c411009a02041fc8f611be6362c12c8e0d1c66079c05741b98472156418341699d9e005a093c6c10a2601c62218d24802f01c40068245002d01c60388017138632fa00bd0c900e232fc00b8f09002e049c0388b5d001a44b45b04017824e005c0138071037205a43a6904f15fe2d745af842d080214e48174169824e01c40b482148373049c03881b90e9a2bfc5ae8b5f04ef10042bd421595fe2d745af8b590802484420c41b9824e01c465e81b922821e9c3de841908022f8427b8bda837332f469884f71a51065e1ff8be2824f01c466040db8372400a03bc3fd067d01c6038874d168a01c400b874d00ee2d1c0cb812707961d3496a89db15fa2d440f08049169e18245a982091696452406d41979fea049e5a68fef15f901de02980170c4e3bf40d08fed00ee1034400800d07ea3d5c01387990a261b041e28455211e108425640db87960304093858701b5049e1e58053006e03dc09f868b01823bcc2c38427243501c60388f0900e2065c00b8215024e184a10ac0170bb617ac04e84131dfa013401a813b1e7a049c0428215045e0a5c274419780e23c240cb425d806639241e99004832f01c401a801704ba0f2c7c78587032e42f212ec16900e10916026840d145a3fb47068f3c841b100481a847106821ee2038c07116890826279825c83d7300c8968bfe80e32d244ec807083c308fc5a8418f8cb611240644071968e01c43948035002e371407b8f0902763cf409383d91386021474b80270c2636445278253031e19f4780822f01960cbc48186e280e32d1c7848070831f1c843914071831e2d1c0388016832f0f6478588d1011101c601a80f700a601c20c7cb4702d3005c3098027006a371407b813b07b20f6c1ee8085045e08241c082cd20e605a4174871900a638c413b8f690429049e026803701ee01c206dc4092179030601b84de804f18640068616804b10243b34017804a3c245a08017004a0fc4890800d01ee030403a84090419005e012800d024e005c77e80270e9a096c57e845916a1009e0128f09024e00940068017004e036c1ff8efd0972063c21190e4831f2d14204818f006e03dc0198fef0a0a457c5c583cb247a42f447c8589133d063e26d87b91b2a49f46d340db9dfa1232013c025024e005c77e800d032e009c3a6914904b6))) (q (q (ReplayFast.packedGroup 6 0x2af427c8491162610348bd808104320ffc24881db244211bc904424381fe2af4121821984322aea121c49107e2436c0d542018c4e002400e80ad157a01648b180ff0402086600a8a6484032aec02c83ab081a45ec8b28165a1b6103402c816481ff268455e82a3054a4234843840d00b2020424880df1576029410c40df807e220415182a507e2029407f40ad815a299c53d927308023aac27c8abd001a496c06f410b8446393a056ca6724e6299c1ff8ecd015a3aac27c80df8216080420d87bb1bde035406f4201a70e2a8c4468a928217042c54440dfa6da037a085caa9111a2a72056ca671d9a02b420483f303e502b692d80ad14fe2a1453c8a890d5604849c640ada4b63aac14f83ff0922106c3dd87b91bde02b416b8c1b1546037e3ec8c12815b0a7c54c8491093e2ba43558c351546460466a405d82ba017405640cf80460f1202ec0df207100ae01f90f9071e3e24067401d8012124400e85dd0056020402c840d00ba21941f9803d05aa3b341128fed1002021c1e3827504e209cc0858025040203ae794810901d600b2100c201049e20dc4508c3303fa30f2100c24f19b106ae400840d00b20204121405d80120074015862700ba09a401590ad0c4e08040d58015182601f423a84f91002428c81387c1105e1fdc2669154835713e402c862722f63dd414b8377100205442068a2d215a00fc100808107fe06ac59d8b250146407a0d5c49107e2089c2d4922103b60bc4216846f065a046c83d4185807e103402c808107e2436c0d58801029f053c0c482af10aa00b42138185078906ae0d5880084d3189c01582010bba082a121c14f014d082e2068059145a2004040803f1ae600b40d580a701c6082a0d5c1310355080684389a1092217748468fed00b245d415182a5081a01648bd8081027a0a5c71780a5019641d41e283a7078e080210cc3ff22aa1fdc78e42019ffe17b442140a5807e109c22a802d0c6e072202ec0a5002a16741ff85dd092220040a8805d203e1ee4100811b162606ae0bb840d00b21e5c1d581ab041741d41e283c70aa508060a884911cde4024609938d04d101762ee84911342017481a87c10f721fdc3d791550896019202ed08d210e335471b805c830b15bc29486311dd1053e15a80e301ff0f142b78529108502960528185029e2d3c0408491162610348bd83ff2442076c216846f1d450326064838f01fe1ffa0edc3f10b5248849998fd0829f1244589814f0f1221da0d5c03f043210fc22a4185807e02942ee8185023604444408cd902462cea088c797015201641d5803f081a154c85f83c504320e9c21f8455056205dc9428110830b01641d58185078e14ac50c418580b2458c02c83ab014a02a42ee840d07fe12443c484170f7637bc02c917b010205945a783f1019a10b4223843f093a3bdc9bc40cd807e43e44c78f8901fe03320b2c2a505463b92075c40d00b23fb4400824902ee3b92052c80102a242344d08383210e0ffc2ee8491007e03e4052811b1c6e070427384710a2a03ac66c88810c1a407c42087bb0f7237bc3d7886d106e20cc7d684c10b36116c0b288e081d7048458a40a5807e268415182a51fda421c20680590102124402e8cd911023b94105802d085a109c87c8d8d0789017607c908d00b245d4498838305460a94843803f081a016404080a500ba00b429592911dc9017605a80b7030a017411a85cd21f1029643981db038221d411a851505f60fc443c85c50d6210a41f6402b805649cc313802b014a03ac1ff8eab176614047d387bb1bde03549bf40eb83563aac2488bb314162f4c8dd8241040203aa120c22907e601fc20485a92442111c21f8ef71e9217642ea860d1d71080628083ff082e1ef43e181990ed603b4938806703fa2eb20d5ceab07e626ec09780a91d362f0466c842d024643d4603840909123caa075c33f1809029601580a5035603aa034c0690b6906ae1e389050a62219410d92cc814b00ac939802b01d63aac02183ff014a14047d98fa723021eec3dc8def01aa36549b6809319aa498c60f415b8fb20712075c0eb23763aac017831c81d73b3414e40a5a1e231c2015c0a500562bf40758343222a03546f7804316862cac4ef89db169a1bcc7f18fab0a024c3407687bd0482090c0ad8dcd24c214cc0cc8473086e019c100873a81d72d3c86d8304814b00ac0d58afd060a0f1c0218191014a279c4f2802f22223f8c85d8e6d0f7603ac06a921f208233747cd860f131507ee21f8792805707ec1a1802b06810d0e1e3849109f2237c46d860f0a390d065858afb067f03b4141431da14231ca0fdc31d03562bf41e3837d03220cfc0218b5313be276c307802f1fc642ec736898b048207ec075836c867f136c3dd80d5005e487c85d41ab83560c7657e8305a1e22d3214ed0f11a0906ae86d8b4e814b4d34888401d801200740d5829d18ea0c1428080ed014a0fcc01e80871002046c0a881a51be21efc32340a5863a0294323431da32a2e72182c3c705aa2d42171c11b023e1e5c59342d59432016404083f3007a4204043852b24b90a76756801c840f1a8c9c641ab9d5a3aac5a8406587fa139c894402587e61a3c16a8d9720fd0076004801d0356009451e8a030086100401780648133337404c8cd482d7081c0b54025803a0a748788627004a05ae20583c7077a) (ReplayFast.packedGroup 6 0x64a038c071001204445838b0f1cca37f41a0411180864b545a4811108321ee46ca809302a24da46fe8f451679044602186f30f72365404981511bfa368c07acb151e8a2caa038c0090c4e03d45a485b1022205f45878b0909da01c40cf8b110a361b7446d83c70359067e1a083c70c1e237a038cb09161e16742d8807700e2399481b87b90c222c44585867107de0c7c8658af910c645b20becb491cca0c12088c11115f901a681b87c30ed613b42ce913f00d20c641878df880e313b42ce85131cd201c4298869f00d10446088817d033e33545cb8b990d4a16742828f1f00d1067e0218077033e40dc3dc8d950126419c87141ad8c220d320cfc59d00ee10643dc8d9520ce13b473481b10a622c6459486a500d1044603b8b4b008613b420d87b91b2a3c8c088417d80ee144c1c4804308321ee46ca809302a200bc73680e9037d05ee335817c82970e2428987350e720d4c3ba817a81eb03d40a58cfb063e06b20a5cb4903a6052c366822706fe146c0cf41d38d9a089c1be9057028a1b340d883f10d02110c7349275256a0bfc98d81f4833f0fc40cf911e81eb03d467d807708321ee46ca8bd31a02286c8338c2a824f110c12f40f59692074c09381e723e603d2093c44307e204fc734802b0a9e151c01180ab024e07b435a8dcb0b8e17347a48099054e3e2417e41ed896a49d40f28e4283a7074c5a441e7878e182c46f41d388860fc448041b589da141c65841ad964a2c345ca90671b2a1ee48f0419f87e212cc25883e113660ea41de40f5883e1ee43de8d950332067c5c980f51611067e0da8111233a2bea088d323143504262968b8881ff13b45ca40c589da1dfa05acbe721e234f2032c059081a20047f69021145a05dc084935a801300240328aac8163067c6ed40a5807603c2032c065001232fa032c00900ca03fa034c069083d028e01e80c5016a4b0483f406580ca02c4006809d87e6219473e822e80cb029408880b1001a103402c917b0c4e3fb4400809d02a201948b18f33035a00fc14b91cd165a028c58b40658222124428b91cd0f721ebc032844b078a17ac473406580ca2d6a052d087014906b69198def197a2d7c6f68b16814b3fb40588253100a0034206805901021244400816d014a2dac1e29001026e1bec27f9356832f2d840cf8b5a816302c41e38a190ace158c83a840d00b2020431381ad0222436c0cb83f3007a2414840857f0afa0f5c3478499090e0fb4295869b0d2a00b405b80b9011a08bc19781d31c3237020e9c6270306452c854837b03a633320cbc0b121b60f1c50c85591fda08e40cb91cc835b02c402c8fc12501065e3e087f716c21f445af416790023fb4206805901021324190852081bb048c0908c12816302c406e8111081a016440081fb02ce184c47383210225059e400840d00b245ec04084910c4e053e0ed908f02271e641e240dd892202c415b840d0102145c08983f301ba184c09b86fb06c2053c49d879b04ad053e09b86fb0a2e12140e9839106520cac24b40dd8922037405881130c4e00f41f9840d00b20204095c14f048603c477482af025618c4951414f881a0164040814f1b8104ae21388550059044e05884910a2e0adc06e820b255249fa088c491040103c67ab840d00b245ec0408259054607b410340e1807a04d4097811081bb01642068a2d1fda01641d581e704b102c631380b1007a421c10c40b1832e044c06e812b00b228dc2d8861322f6189c0588ccd0d4637743dd80d5237a4afc2dc40b1827a00fc040851107024c6407c80f101c21afc359845d0dc61cdc1ab80b104620cb2070c3810a2204f40708734825716c43098cbd0d5613e48e6812b0f7214445b08b1710ba471a06ec5b10c26124431380dd0df613fc351812b0df6103402c917b007e04f47f687850a2a26b43cd848506de0de419281e9078a07b4763412b89224aa436a89ad035a246a089c1971f86059c20680591dc616c4309849101ba1bec27f86a3045a1b540958f5702263ffc31186ce845b1bec28a89ac832f065c5af8269045a0164206808107e216a451b917b0922189c0fd922103b61d9c21683e708de1b8c138869f0d864b1414c841e84e304f42e88617214e144419780c3263108b69548269081a02041f8917b0922189c0fd922103b61d9c21683e708de08b42ec869f094236dc3df86f316c109a6313824f807e0862121c03f0b4e17b41e284271eda00b210cc40d00b245ec0408fed100228b40b690210f320a8c103c3c5084e3a620cbc40d00b2065c7714113881a01641e2842708aa122c08941978d5a0eac0f3834e81ff002407f8bc51682189c0d985dd21e2290c52092de81ff00245e2800901fe065a100c5010aad065e5a083f318ca223486c8c1c81ff00245e280091682065c07f83c7120a14c44de821b04024b346644201948a291c96f4197968246ec8788cc6830b10040cb40ff998e43c45e240ad8912103c9a5405d8246081c04b401d9b2a0172004c01d001202b407f886507e600f4766821b044a021c994811b09f22aec355816281d70b541e383f3007a021c40080591cce020407540ff8012007407f8ead015903fe004801d0402189c0568abd048603fc206917b01020ffc0c284f9043207ec24881db044e48843b3846f22b210b434f87e8830b090c07f8491030a0862121c0ff0486)) (q (ReplayFast.packedGroup 6 0x13b40a58b00803f007c0288043169646045954051803e0064004805100860504018841920061ee42168d9516963b6c9b540518012006400f808b028200c402b903103ea4794028408b803e050400c80090116006400486270132027c2b28605081600c404a80510472054441692151cc617cc1f583e70db6118c08a813f087a032c25a84e30d3e41a47e487bb0f821ee43d287c71b2a0e8415984670e1d032e09f843d095d027e3028513071245cc339840b012a08e44168e6307d60f9c09f843d1cad02665cb826100a1022e8958057972a03fc7d8815102be235200fcafd003e002401890a11655007e00c80090a1e007a028c4011f62414c0d58e38803f04fc20080312662400c074842d08ca032c692871f1f61006e67d800d19f900660288ead00ae08b402880090c4e49ac00d803100320334802401ba2ae3fb4124840d00b228b4400809f003245ec03f839d02e605dc7228cfb07f208a4045810d07da006c294894e803707ac30583850596006c28c801f0131027e7848cfa8033027c00c915700b2458c018926b18360a320f5c60b220d027e9358cfa80af01447568009045a014402b809f073a189c0e7d17b02e601642068fed22ca092402c803b025e02a4087c38f021e0cea0b9c07f0076040602c840d1002029c07184dd1d5d027e02b822d00a2002404f9157020200c40e68796820344ac616912b00620a3408f80dd1915027e9a7800880af08b48ab8627001208b40288019269e1ca401880570a823df202bccd500ae44ac62f4057806211d408040199f82006404f824d02e610446e2813b07b6309c8608056839b046c14640518422014205ec0310625014605e822d00122f341298401001a371409d8051039e34640e68d78839f00c42a083a2839b20b411c809480a3100401887a70f4a1ef48358050817b02f400481cd03622f520e6c0091ce602f6004822d048602f412981ea817b090c100824104a62eec600860b08324c3c3de8199045203b4033803b039e07349808957017a23da129c031214231b2100c243225608046554243a69e281c67d424188020ffc60142038826094402c82031b8108b65a48211859200220f8d123161907b6171828c83cf44b45a641dda06a2e5a0d8c3ff2201025602180951fa6010c0188335012a06ae23281f10ea1065e1fb807f1fbe16ac2058143202a143c1728f551ba6113c7eb4167889e3d52088d1cb0d01028e8bd80a2804b065c3794009804a24f40044025804a2d02004c009004a330a05ac1dd03a101c64a783cf03da41d2012c025001201c449e8ab481470204108840d07de11f47f98fb903cd01c60128a6680c7138c6f3402580e2002401280b51d5a24f4755925b18da2f345098c24804b01c40318009016a24f416a83c71d263fb4432827510020b4c139822501d63b341f98249081a016403f8eab004a06ac0fd80a302ce239c46788f320be235c46392fb066d018e038800900c602d207ac1550eaa3d1205ac93d19c101a601d8e9080c7189c034893d016a03d4031850702222ffa031c0f500c600bc076924119f1018e01780ed0802018c931840100c6055461240f5807a0fcc9398dc51952287c5dd89bb26020904609811b0f12329499c841e816b46ec67d406980d2399405a8e691faa14c410d925522a62f5205ac03d10a239a47ea8531043649540d88bc280d303d405a83c7120a14c4116820122d244fc10d849721461ee46ca9273025e090c5fe806917cd090e88282a118a508b61e389050a620fcc9398dc5190e1e246558207844644fa07ac03d081203d436880b4836343c465c40b59d5631b41009273016a1bcc3dd80d50b3a00bc11180bb21422ffa07ac409007a1b441e380f50402241429892730a0e06c2100d153180506c689f822319a503d607a8409007a1b4207aceab18d901c60048071168a3ab45a481b115fa100420c87b91b2a38e40a88da3080203d20d8cb491bfa050420c87b91b2a2d2c0d8906715f906c60d88b1483eb2c2c0fa8b231d3e2e4a0f6c3f5081a020423e83ed0b4e17b46e0844503a505f61e7817c825b103402c8081025a113c2c0907482fb268450c9075054a0a8c77341098a260e243078059210e26848ba86770d3101c60388b4481bf182c2898441071245ca055c825083d01c6038800901be04240554165856a3682066c3ff14b902ae3138b4f03da05f48bd840d00b2020401f84431cd249dc2a785471dda02ac0168165019907b68bd840d0102189c0f689a083eb13b45c941ed87de00fc2218e69027e03e4925931b1e9105f6732917b081a020423e8ff303da1034040847d02fa3fca0f6cfb92441074e23e81d283cf169c23e917b081a01640408fed100217b41e281d3889e133477681ad8d8e12b20cfc60f0a1a0dcc376410981be189c732810882fb16bc7344109821205f45958193802a2d420bec9a1054a2d4440085b1081a02040be91550fee1f0481b8b4a82fb423c3194109a10e042463a8b9d0a0e0446076817c82131034040847d1fe6166c843917b002a1bcc59c87bb01aa02ec41f8b2e81bf189c0888b8d0326436c5c581fd01be042483b8b3481bf064c20680590102268484680de8327421c59a850701da436c5c5817d84fe107a088cb8f002a2cd4843908d17122c7c23d880102a22e241ff80c5206e1f043dc87f70f5e) (ReplayFast.packedGroup 6 0x15e021916700ab03f45c7401f95f622848e684f905061eec44d80ef1bde144439687210e4e1c645848897114a228c453866f08ce4e8c3424015802a24f402a4015802a2ad40688057003e005455080dba35643b2068c015156a015c06880151a4d034602b801f080210643dd87a51bde00541cb8fc30b663e7c5474057802a015a02ac01514cd007e02a801f04c600549bb40cda422107a061c1f11719005600a8331018503268918d7c818f140427a8bfc818700547f28055002a098c9b04057957601560068055157a015c49e8055156a0ffc8da405794ce015602b893d00a9019e1fa807f081211f41f685a70b52050c2878ef9095220d40b34057840a015400a803107fe274c98790030a6210b402b806704562bf2033c06700ae00544e98055018608745e340c38de61ef40cc87c10e561eec3b6803107fe400c21689d3018e050c061406780ae00544e98afc80af00541ff930f0a6201540189003085a015c11582f300ce086c7ec40678de61ef40cc87c10e561eec3b6803107fe4c3c4ef89db03ee42548d9826f00ce003c11e82c503a21d043c1828480af005402a805723a21bcc1ff803120061eec3de81990eda10b40a480c383ee4254068806680af005402b821d1685015e1ff801503ee0a1a02ac00d00aa015c16480da80af032402ac05700aa0054006821d19b5015e00a805503620874669405580aa015c0618014818f2ecc9ae8bc680af00340638057019a036e31a8b8e819b033402b80c7006200348808635167a07b48a240cd80ae031c018800d13d247645c74057801a031c02b8cfc81970d7c8d040578196031c018800d22020ff402b8cb319aa048c1464057801a00c400a80cd00ae43fc14680dd023e30fa02bc057191503365b68b3d1002140409181511c0a37c40f687bf03b9032e06380cd0062032a066c00d1e122e3a065cf09001a2db4802828d228a04847e18b26818f031c064c1b12689031e06381b119a5031e00a86f30f821cac06380c901961bcc3de819907fe00c4801842d03ee4cfc03340cb802a031c37987c10e560ffc0fb90d7182617bc63640c99fda08e4136835f1655031e0188f0907fe47fa061c3ff13a600c48028bcc80ab16c4164801a808f051411386cd066620ac06189f4803f015400f9157008d029e9178db480ab015449e804681430fdc03f847d00bb027c1f64055802a2ad402380a70142007c00a800900aa3ab402e8aa1018e4a749c340c7801a29ec20081230196057455b405d8012005400f80a7008e01547568fcf02a23ed453d4055808e029c050801f002a002431380c7154201540648077019a2bdc56789cd13962bbc02e8a8a819b3e9c3dc8a7b003a2ada064c62700120284053804709123f3c796817f05d63f3c09780a900760e7431489030191032e2808fa70f761f0c6f787a50ed60694074918b085a49841d08a89000221fa02ac0a7008e015400f40c7873a01648b181ce817b00747d240a7802a2ad400a8a8f0012005400f80a1008e029c550888d14f5029e9358ead15422a3c55e847500fa14041cb90271575028605092ff008d028600a8aaf002a02840048047156a2aec35580690436470a050c01f140e011e00a8a66803f2ab400ac047127a0054004801f16be06845e284010a824c3a04cc40f089e159471f4025878a16141df401f808e24f400a8099008e0094006801f08321ee46ca8b5b15fe419c79b8e38804b005404c80a1014e00346668b61001a0092053cfed00b210348bd80810132003402380150c4e1b0405e8f57014d02f61fa848302660b6c77840a1802a00345b08015001a026400f8047001200c405080251999028628986c101b5026604c893d008d027e0a4931d1fa9026604c80150012027c0188c6521422f1204fc015008e0034313847d07ea104404083ed0b4e45ec40080590f3211140e983c48133011c00a800908fa0fd40069125027e10b477c9099199a1e9c3de841d16c1025601d812f21b202141ed80c680e3068496d4057a1fe03741464047802a0844661401f87fe0ff46974019a246330a00ac019127a007c00c80090c4e00540388191008e0e7404a809926ca015a04cc04700e20254306800d228a0644018839d079e141c50c9075082e1eec3d283a30a623b4c400852901c60abc1a88188812b0e7430581b716a600348a280310d82141c20b87bb0f861e943b583a1074610b4298924d2486046c70a4071808e01c4006839d02fa01e659e912d167101c6023839d0c1606dc5a9800d02122caa023c095073a45ec038812d0c1618bc006917b07ea0204208847d07da169c2d4844514961e4c13e863d0b8a3c5c8b8811b09c62d0c5a883ff082e1f0c3b58b5306c637da00ac6270012006400f8015008e2d3c7568192808f01e4023839d01322cea03cc047172a2cec75681091fda2e845d1823900f10266756817c80f3049478d404796563ab44d0813f01f245141c181c109c6415200acb4f0c4e002400f809900b245ec208808f073a00545a88251040646646e0894f1f460e540a8856d01420af4004803107461eb403c87a91be20e7428380ed22860f3c05e81a9008e01144b189fb13f2091a04cc01f012b421c595401f803224f400f408b8a1e11f42078835032d015e1e7851b11b5007e00f8afc80a30034584860b036e2c4406f86c1028a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c02090948023002c01f40038016038c732801f002a0024016800b228a004402285b100aa000c95c92f3160d000e00f859d002a0024238903500061ee43de81f7186a066a022cb09172e010c11f821f03ee3e4a008c0150012002c13182c701c5002e0528063005a0054004801f04c616c400582cd005e07dc00890bb07fa005400481f7005e007c10f8a0f141a2fe4276903726b212fc42391b30f76003c19c83650eda07540e887410a7e41e2008c015001207dc01790bb17e1002e00a800900ee00bc0fb80b92176005400481f7005e007c10f8a0f141a2fdc276903724aa211c8d993590f761ee429a853f067208ec007800b0022011461a876d03a211e423b8d9a817300540048bf10646357205bc11d03a9029673283c7210200b4262802d00c60f1c05289050a6202dc27680150012123c00f40a580ee241429880150012007c20c87bb0f7a03540cc80a5043e3cea052c9a71811018e00a800904c6007c2d8802d014a02e416680590aba032c06783f700fe007c8328deb0286086c0b6908f08aa35ac72d84210d3e166c0ec80630b71033e00a8009003e098c0678c911932087c01781f709da40dc9ac88470f76003c1b3876d029a0744149803b03d1033e00a917d0011032e00a800904c6007c2d8802d014a0b3428a8067215e239c2c781f7113502962068059002a00b400482631fda28b481082ab014902e624c802d805a0054004826301c6007c1e380b880ab015458740b98b624afc5d4402d927a00b405c80cb002a00240fb802f217600545e440cb913e06ca05cc02d01460054004801f0172087c0fb8108817300540048bf701fa355a05bccfd002a002407e8bd481470054004801f0b6204ca016c0ef210e04648bd805900fe102400a8009003e098c2d8803d07e60f1c1d683af03f60f0429885450a9a159c243868f03920fb4016859b0d3602e405b8497043608bc2db832f0fe20d6c3c081f704dd026e6f780d50a85019e00a800904c6007c2d884ef055a1bd201fc0150012098c17b80e28057355c81a8d5c803f019c01f801f01360034015803d2376446c55e83ff002a002453d823f002a002455c8aaf03f208748d9409b803e299a01fc03f00cf007c55d403f807e007c4f8809b22f6040c00680150012098c0709087002a002455a84f9083e1f043e1872b0ed618d45508067155d026e00f802a80cf0874065403f803e27c455d802b00ce028c206917b010200fc09381110201019e03380d100560034105800d002a0024131824e80cf003406780150012098c7f6823901361034040802b01a245ec0ed8f6f00ce086c8ac93892505034600a800901be033c0068fed0472034206fc21d14d5034604d8066819f436c015409b87fe29da033c015001238b48d9402b802a2ac200fc02b127a007c04d8067053a2f4a033c0f90056007c04d801500122f4c4f881b313a6037a015c01f002a002413180f9264208c409683c71161007e04d80f9002a00244f88263001a096c00f80d1237607dc10b802b1122015c11f91c918ea269c033819923ea340a015c0150012026c07c80d1003e00f488d81f721162ecc0a1810308863dc4015866b0cd20f8406740d1802a0024131809b001a096c07c80d103ee085c44881e115f90346131800d04b60f1c57e81e11175007e07c801f237600540048263042e07dc04d807f001a096c749886511b222844488899023641fc30b85c100ae10b40688bcd09f2473444d87bb0e4e37bc2b9849d076a49e2068c0fd0621015e5e8823f1a0d007e04d800d00ae0054004826301a207dc10b88a1022a185c0c8801e81a3436c07c4057813603e44f88057002a002413190db03ee085c44c80150012436c0fb8263001a096c10b8891103e10240f081fb01a227443b340d1802a0024006826303ee085c12d889101a2228430b889d21f2111c09585730e4e065416887170e3619fc44d88971126229c45282bd06160afc3228294825700fc00a8009001a07dc1318217103e154c1dc802d002a00240fb8263042e0eac05b886110dd03460f08bd080af00540048263001a03e486d81f7042e034430b85110256226a00fc1f700ae2c1c5e8801f161d04ae27c8b48813704ac07c809b002a0024099c263013904ae04d805901f20054004812b0e9e04b61319321046207dc447412b802a00247f680f9013601642068263145a296c70683c70c2622840ff8d0481e346bc20f40e181e246ec01e83f100b2103404080e1025503c601e82188137026c07c89f1002a0024131800d00b210347f68a2d007e03c208ac5170f12226a04dc09b210e03e48bd8015001204540fb8103024b422c6364115802a002408a81f7001a421c8458c74822b03e404d91bb002a0024131821703ee27c408a8dc10302060c2489087237600f4206808107e216a402c917b0c6a076c9108fd109aa0f142ac852b0ad61bcc01680b305761f0405b80b90e561cf424b821b04de0d6c16f866d0af2335c86b8c70822b07dc4f8823907fe1244206808122f6076c910846f1ede10b437991b30f76086c6f7849722b2046c762409b93e203e40518b49001a0164206917b0102005400482630922053c04d4109a1aa2f2207cc01501c6339c00a80091e12092a077c0150012421c12540e3802a2d1206fcc1101fa35f206ec21d1909034613181f70a5d) (ReplayFast.packedGroup 6 0x2edc02984091fea0f2c20083c1192e106c2ac800a807f000c27c801b00a610247fa83cb0782346c2ac90a30f821fdc3214039800605a400d8b711a26208402984091fea0f2c25283c11aae2fbc2ac90a30017451c25540078046001c03e800302d2006c005803900663f9403880db26e500e60d080390a02033201cc25d0023000c0b4929f1769002e0058fe51a51002e7f2803923ad001e011807d014a002c27c801b072a12e406f800719ca000c0a392bd043639f41ec803500fe006c051841f0f821cac00881f904d6494c5e440118036000c4468c2103f214ec054889d200e077a003c4f900364bdc003803f1a6d001e97b800302d213e401f8cbd03f214ec6f488dd11ca23ac89f8ea9113a1eec3e0851d0e421c64036876d0e7a23b4477886b000e15dc16080110f05037e00180d182d2029a042c01b179100fe355812302c5002e00181690036354c6478d131aaa087c0fc88211bd244fc3dd87c11aae0354395873d007e002a011c0d1004601f406f80e101c600cc0018035039a0212071c541043613e46da87ab0f4e18fc3de920081c3000c0358bcd1b6a1e9c9168c6c81bf008c00180418812014c0f2803513ba0102068c02301a24b5c00140d1804601f405c80d101a7455c00d8cce81a313e400d8ce51076033e35580d5021502e600d8ce0808303dc09d86af1d75008e052802300fa02e402040cba3563e9a05cc055000601ac7fa92d520a90106052802300fa3e8c02a80b9008240b48344041800601ac9538435008102e68eb8b8a8047029403e80230006083c067800301963fd405c40cb80063fd406540418a720e7c3d387bd0832107c20088188047000c029840903ca008c00d80a51f460e5403e8b490172010436a909f11d9033e00d8003027a008c30f911281972d948d48b8e8173000c03592d52369008e4ee8037004501f649e80b9014a068403e80031fea3e8c0598fe515fd02ee1ca8fa3116902e649e800300d601f403b80a51fea3e8c05c80030166433c95340b995f602ce019913c80fb24f403e40a7803631a2051c01b197d01f603e801b014e2de47f28b6080fb000c03e80a3006a3e52051c0770036000c02f80a3014f44ac052407d927a01f2052c01b168901f600180770036017c03e80a3967a2de4053901080fb01dc895800300a610240f28119003620945b1807d2146088c1e5923b0f7642f422980d50ace46fc913869f033e2dea03ec01b104a41341038b6280ef000c00d801700a610240f2922480e7143c7dd405b82d231ca027c00302d2319201cc00302d2141c63e401b8036000c01c809080470df4839813d01ee05d401186ae808308d402d4039800601cc939804100fa006c029840b101e2d24295800300e649cc020805500d600e457e8401082a0cec20087b91b2a1eec3ae8b2b102e2c52011c023009d01ce039800300eb367c4324073803600345a7801b052205ac5a18003008201f402a8b490036003402983c91bf600e4205880f0a5615a453683df0776039429282910d5601cc1e4805302f620a436b922b100603ec03a40738daa14744cd405b8c0e0e2437485111f6d01067a080028037000c7a08073008201f400d80a2808301f4020807319f601f4020807300b6342a039c1c70005006e039800300d6006c03b806700fa010408c83c900a605ec02f80a5172e404459e8ba124da0fc4216858d0a8e3f4481b8eb721ea2c9c09182e716d90296001806700fa2cac00d800300ce01f402081c7000601ac5ca8b0d003a46da00dc07d0082029400d807d00820294204800300ce01ac08c83c900a605ec02f92d520222cf45d082d908ae444475b8b26814b01cc02dc00300ce01f4595807d0006019c02a8409008204641ff80030792014c0bd841b0f7637bc5a782d924da115c02d407d9d9e000a020c04100e7000c0338b48808301040018b5100cf0f24482807321010106020806700fa02cc05284e718dd02ce10d88651655019e033804100ee3e9c3dc850100fa029410d88651696007457e40a58006014c1e48039227e14c42c683d907be203c15483be80fb0f34001404180fa02940018041171d029603e80030082019c0018b3d161e014c204880f0a56000c4468509164d01f603e800300822d2203ec3ff0b3a000c204880f0ab2010402a90a30f821fdc2f085e3068a014c29585090b3a0ffc85187c10fee3cd43dd875d1bde0c5458a807d020e056a051c003079a184c01386fb026d019e1c9800280ab13e402a4063847218b40c18f9680b710b48cd8b1480ab141c59a40418792014c204880f00fe2414840912710263d940594015808a40da001c041002a000c558401f823e007a022c7c10f721fdc6ca84bc8083000c0518a66807f15dc135859b0371007e1ff859d00fa041c0e281571cdd00463ee8de30dca1b7c14d861b0abd00260ce81368007000c00a80090022007a016c6550d25007e00f85b1025900460168011002a00240ff800304c6085c069402d805a007c2d880150012098c8ea802d029a3a4a016c0150012098c00f85b1221e004400a800903fe049400a8009003e47343de81990f761db40ff821f005e1362008c003002a339400f8015001216c40fb8263221e000c8458c708017087c05d4003805a002c071800300b60054004802d001600440a0800300ce106c3de819901c6)) (q (ReplayFast.packedGroup 6 0x5c7a680770012014c20481e50b6227c4019803701ee002c35780f310060dc40df84e3082a1eec3d28011a2820e8421a8b8a801f000400681ca8013006c0018017000f4d1c000c0070006000400d9350800f003c0018007007e3fd400080091a020634685400780060004003803f1fea00cc01c80c90006003c0008009002244c43dc82891b2a315c0aa8f5c8073001c001803f07963fd40228033081242f42b1923b089e014c0f28039001e00044f883f708fa053435c9131100e12d2022c00f0002000c00389c30012098c01985070c2a030a01fc00700023fbc682403980023364200800f0006001c4e1800904c605a401c803f036a106c3e087c30e561dac27080451fea012401990dd047e0322024d0dd047e4a4c6314045800e000402280030012098c0b48007138600047f78264807f000466c800f0006001c004803f1fea012401980c9047e0a0486e4049881200fc01c807f0002336400783f708fa0fb42cd840900060f2c85e855908020004004850722621f043e187f70ed6138425b8ff50512318a01fc039000e000401f80459fde00446bc403f8012098c8ea40398006001c004826300361fec11b80bb079622c2007c00900060004131805a8013000466480010012003c66c4011a53e001a007d15700210026004800f0246001c011c0330519003e0018007138600040078b0d127a3002007c507000e000400191310f761ee43e1876d0f4a36543b58037001e477449e928c801f000c01b84011d12001c000805f13fa27fc5c680331d7e3fa45cd80932072083c91e800f01d206940d48309061a02d200ac209000500460008b4e801300540088008803b00d485b40158002000c0b48c80802300040018007138600441ff83fd080206f46038041161900468da80068013000c00389c3000200245868c010e9a2f02004c4010002001c001800919522e340198011082a1eec3d28ebf074235e4216820f0276444a008c0010006138c2828d7f071203dc8854009800e100400080030066002420a87bb0f4a3afc1d0842d002224f459d40118e9a2e6c1078e4a8013000c000893d14022cec91280fe800f006c6738001800e00fc0018169004600240008011002a007402289c3007241bc3dd80d51e86491a01cc0070012008c001803f02d200040088015003a01144e180c7007243a2022c003094a021200ec01b000612945db8bbb23ee2ef200ac001007e000c05189c31789004649e8022800300fc0048011002a011427a815d230241bc00780010f761ee43e180d50eda1e946ca87af0ed640e400e80b90022002401f8015008a057483787b91b2a40e404780c0803b011483787b90006032c00e8cc2808b01ec00181691fea01c463a84010036011410690a30092323a038c00302d2006c63c8c8318fa0e5c1814015802a0044047803f0006008c00492b7043601c427a815d230241bc00780010f761ee43e180d50eda1e946ca87af0ed640e403e80c10112032e7fa8cca8183006c0018ff51a1d01f60ae903909ea023c00d85dd227e15046874015801200fc0088015080201c427a815d2302106c00780010f761ee43e180d50eda1e946ca87af0ed640e403e80b9843e02262a0918903aa3dac1ea82671b5a116c0d4407d997a150497b81d70b7a0c5c18581a680e3000c0048ff5007e004400a816900e23f946414071801200fc008912b0029012603d818b09763dfa00ac0031fea100400a84f50836023c00d80031fea05743dc8d951a1e40e200ac401000605a400d8c79002a325a008c007002210048d6403f8006008c96b800880470024003801b000602944e1802302d200fc57d8aff094e41bc7fa87bb230a2c3a01fc00700120294011800302d200fc024807100063fd459e4049809206345a04049800605a459689d7009100fe00189f316b63fd40248b968047000c05289c315fa008c01f80a500e31504228403f800e2d2a011cb2b0006002410780c08013001c004920319fe000c4e18277179d002e91c80028013001c00580a50006098c0b4801b072a00441fe80230f12145c20d87b90f5e00fc026800911ca184c6aa84131db2176c23881510bd6431c260403f8006098c0b480230f12145c0388011007e006c672403f87fa106c3dd876d007d01c600d83950006098c0b482ef11c9008e001803504c605a408c801b07ee008c8bd90b5252a362c06c814d00de184c09b836711ad008e008801b206e1eec3b6802319ca00fe0429181001e000426840238006098c06840118036338a005c007014a028c00580110a2e000c3c4806b0046006c1ca88e51aaa0bbc281841b0f7637bc72380d28023002c00d8ce5000601ac008802380360ff42008bf0802300440018035216e006c20a87bb0172033c6674011803613e42768d508017028c1fb80030e9a00d400d806b216a02241ca818702b2221c1778507110a146c09c827b0e4e21ec67285751115001e011807d000e002c7f280108073150424740118022008c03e80070016330c00181a11fea06140654011804601f4003800b03423f940018169002231f2005c0030072002c00fc4a50149002e001816909f212e400d803f014a002c02984091fea0f2c1e0855900e2164c1ff8daf21461eec3ae87b90036283c0018f4f003e2eaa038c01b0802106c3e087f7095633a2005c01b0006) (ReplayFast.packedGroup 6 0x460048003002201260b48bb28023001c00480010b6227c400d80031e9a2bec02880010012000c7a689d1244a2bea003c011000e07bc0004011800e0044024804b008e000400691d70a0233f2023c00300d605a404080010b6227c40068a25008e2cf2025c00700920044867800300d605a4000800d127a2cf2024c007001200040068bd48023001c005400f969221a458a4007800e000c1318169000216c44f8800d00220204007803507f202bc6c5917b00ca0402007c1e7001d00460078009225a2f42007c011000e098c06f800f000605a4000800d0036029401a83f9009202bc94a8d8b0a2e446c03788d306be333a024c0090002006c5f98de903f21f0439590d70209011e057803507f204040328086802324f405240078022001c0278507008e000400680030092012c05783f91b16046c3628d291eb234b2027c93d0097011c00383748093011c0038011001249445ef4047800e028a015c0090109001e008802b000d00e60048afc8057000c0008f4d001249449534011809e001c008800300023d3403583ff002b002421140118022000c0008f4d001201ac95391410f4e1ef4851841d206e138c5888b09008e0e2430686c1160201cc073400f8322006c28088208013015c0248015007200240c884010f12145c025802b001e00cc7f781910802023c000800d000640146bd8d750c6a0f2c0ae8d3f123e0d7c714898680570004006801b0006355c5bc8d5d0056223401a815d0f86311c3b58135216234e202bc049002a00e400484010096015c00780331fde141c00180090802106c3e1876b00920054000800d200a35ec31a82891a7e138462c40578092005401c80090802023c000800d0036000c6ab8b79111a3e9c01a8c470f8204d43958d391a1e4372025c001001a006c69591b51a350126024801500720024200804b00b63fbc02e800908020054024850708361f043958001000600d47658fef006600e4047800d00ae0f2c03e40579a86015c86e405d8322000400680030a0e01c45ce405b8802002401c80150092012c0478001001a006c0018b791aba00d4765815d1a720d7c10e8d0f1f39012e00085b113e2003400d80031a5e2d845248d1b09ea00d4765803323ae34cc04f83cb00f101260048039002a012423e800107ea16c44f8800300a610240f2804b1fde0114000800d011e096c00181e1173a0f2c45d404b80020fd42d889f1001a006c0228b78809311f400083f50b6227c400680bf16c22924204805c80330f2c02d4015802a00e4004819108020004001804900961e2420d87c10f721cac6ca8033003208fc0c68f5d21ba055466a939906b24014629404b8092005401c8009003201dc11f912d00660e5c200807b0a0e40148af8415011228d489d843908621eec3e0859b009614dc3fb878d1e6a178c2f286890a3e28cc745408980020fe411f80330802141c80284150f821ee43958d9521ba3d740aa8ef50c6a30ea03bc015009200cc1f4405b8002236c98f88de803300cc00c4049802a00e4004804900b6006c0c68ce280b7100400d8d13017a3452024c0150072028c05280090006006c283804919c222341448c208093000c01a8001003633844468049184204d41674049847e006c07881f919c900fe1e5850700b5005600180090072005401f804900ee0f2c00080351d9600cc200807d8ab60f8c03cc1910002141c89d8531249a146c9af40778002000c01a8ecb0802141c20d87c10e5601dc11f818d057101de8968cc6809300fc0048015225a00e40c880030a0e0124038c3cb00b74d9c0004049972606345ae403f802a00041fa85b113e2000c23e803f009201fc0298409079605ec02e40498072005401f808f0002003400183cb04b620445a0403f88fa44b400083f50b6227c40018b4d00fe014c20481e500b9005601c8009007e141c0478001001a006c0018015006a3b2c20f87c10e56343c66790dd197d00560c8801b16aa00547d78b72807f029400085b113e2000c029840903ca028201cc00300023d341028007006600e400180011e9a0fa201cc0070006000405985310072182c107862f0796166449b877512ed00e6003800300023d340f34015803602aa003c01b000e000a005c01b04f20002004c00b001200e4024803f000200346378c7500020034047825b18ca000c1e58401047e005463b823f00060f2c000860912c900fe200803f0efa00fc000800d0036000c64b8c8f192231e402d823f06b2193c609403f800600d40008ecb00b600fc8968c7080b70004006801b192e324c6488c7909da07e411f80dd01e1012601c800b00120004006801b00062cc459e8b37165a13b48969037047e2ce41e5834911be182459f403980160024008c00300023d3459540098006432420080030002006c00b8f4d0072002406284150f761e9401980108073000c86480090006000400d80171e9a00cc01c8049042606ec5a640498006006c72880168073000c000801b002e3d345a5400b801600e402480a7006610048028c6c80931024001805303ca00042d889f107ea11f4022800b165600e686480028017100400580390efa012201fc001001a00fa024c00b014d00e6005800300a610240f280010b6227c41fa847d0072011603f805c807f3fbc65c4039814e000400680788017100400180010036))) (q (q (ReplayFast.packedGroup 6 0x36643a283d1002618ea01ec00307e600f4025811b00c1012e1f984fd01da010c93980df015a012c0aa92990fb1012e27e80770a7636cc9aa8744802f01040258055003e0364071801702ba49cc06f81231c8e025c3e5918280ab010c8828753033201546d980b880ab3c8408d812301be4c24001404b816602d405584fd01da012c002805480c30234091822501bd015e00780930112037404284fd01da003c025800500ad012e985810701bd0106148816a8037008c007c04b0006003c49e8006801f006c007843509fa010402380a100b901060308003003601042ee808f127a096c074800709fa04bc49e863507f2037c091890f0a2e3f3c267806880c30334030893d000e003c033843506a901a631a81f2801f01a4022800f0bba071c00540a182aa466c7a38f5c80d30114030806701f2001c27e83f3047e496c73e80df06be0ba41b5805a80c3019c00d808f047e177412d93210679003e0208061014201a4875800e8143006c63240698036010403080d500f20284432821b25d201241e38f0d25ea0322030c0ed00c2019e023801b80d2000c06b801b009603b420380fd09fa377c03389bb00c5035e0018ecd00d301a400d804101ae03240538ddf0221035e034801b0212035c6ef804481af006c0848069008603e406b80a482131674034800300360104203807b001e02841cb8f910f4636543ac846f08ea304c7a98fcc80d3000c00d8041080e042406480ed24e6037c08884fd0246019c0348f2100b605447e780ca822303e405e41098006006c025927301be03f4083c6ab024613f40178f0f0e8a37bc9aa8f73094503f607c800681eb12246c390ee80d31d5471c4067823e03d2025c0410021006e03380410006012c21a801b001610d47a6915701be048c08180cc8037006c7a680c922ae167403480de8097000c02592d70211012e033839d0082041c06c801b00960f3c29e8109086a38741cf804f0f5626ec097863f019e0e5448c9217092a03f2084c0f9003d041e02080031e9a455c49e80df020e042427e8123019a042e2a092d0821346a40644107a35202f2033c067001503ce29d875a80cf01142ee80670005010608380f30082000c08590eb0211042e02092690212086c974803923760112083c0fb0082281c00140f38322003a020c107019a06440078435008200fc23880fc80d31aac2a08f6b044647a2020c06904c603cc020800a80d301a40018109940e011a034c191001e041c21a804100d243ac1aa80ce80d303340c88003001e041c1cb840700f616740848f910f461d6423a806900763f0c85b804c80d30644001800f020e167406f86ab00d2086c8f541098006010400c810922ae037a084c191001e10d40208fc3009e04840814107808a041675580028083000c020816880df0c9c03740af9e9a02ba081c2230515040600682cc8043098c01040ff85460bd207ec397080e01ec2ce90e11ed503ee0b4800a81f324f40014061805e010c0fb806081ef052474940d781ae450a079c323008d0006000824481e300041f240ef800245aa074c0012655039e000932e81cb000460b40e380022712070c0011add037e0008cd081bb00045c240db80022e0a06cc00114dd03560008b3281a7000458e40d1800235b2067c00115c103360008cf2819700046b440c980023282063c0011a4503160008d108187000468e40c1800228fa05fc00116f902f60008d628177000452940b98002358205ac0011abd02ce0008b7e8163000464e40ab80022b72053c0011a9502960008d44814700046a340a18002323204fc0011499024e0008d4c8113000457140858002359203ec0011a3d01e60008c7a80ef000462640738002328a038c001193501960008a3080c70004620405d8002308a02dc001189d015e0008c5080ab0004625405180023122027c001152d01360008c308097000456f40498002327a023c001198101160008cde807f00046774039800233c2019c00119ed00ae0008bca8047000467a401f80022b6a00dc001154900660008ac2802f00044e3401580022dba007c00119da00040078c6a80230004635400fa5fe000a005c00115650026204847d07d9001e0008cec80072d1c000c011001e001c000800d0006002400584a5171e00548a291b4802b000c000800d001e001c00484a5002a002c0088b8f006607b2004c011001e00540048001001a006c5fb8b0f180618d45f58123004500560078009000200342d8801b0006011c58781bd1e9a005a008c00f000200340018007002212945a8400b8016003e0038003002a12940158003002a01ac0b480550032003c28b800700020f2c4cc8609169602c45a9400f8056000c00a806b02d201541ff801f0032106c3dd8def000e0a24007401f8006005400f8006805724f400c8003002a0ffc003802b0796103491d8a190896159c001850708361ee43d7917b009a001c00085b113e22d2c8c7868b23622c52015c00107ea0054040841108fa0fb42cd8003000e0f2c50c8559082248ec229917b07fe00042d889f10de61f043fb80630bc5006600a800300d605a400384a51655005600880150a0e064400380190005005600480030092004401583ff0002000c7a680148023004401c8191000e00fc001403980020fd400385b113e2000c23e8053079605ec20480450071) (ReplayFast.packedGroup 6 0x2dac2ac8fd10af2013c02f86e70cda145c399402781be1aac1f98def013612840188ef501cd003e014835f004e1aac091800f09410016032843f00020134237842d0056037c01f804700961aac09184a101da13f43e687b308d6112c5b58fd11dc2017c01e80050081006601b853101be3aac008800b003200a605e8dcf01a100661af800b0032009e05c80ed004d008602c8044803b0084030401989fa088409186ab21a216ec3b14015803a006400a400980520022031c01d01e1018600e939a80bf4c9c00a405d900a005202dc28f0029016600a801d0341015e00e8f5680ab0074810801480a7370400a40518052396a027c0290d1d01360148f5e809700740634047803a330a021c02907d9010600e807c807f007403c403d803a013201bc01d008d00d60b68014805f103400a401d800600bc00e401787ea005a018c03500e21394058402f9d5a0052016c801002900ae02c80148053020400a402783fe38ec3a3801a8047421c00a4021801a03dc000401d927a000200cc059022500168cd87cb24e100060028000802b00140154007800a0034000c02b000e0004001840d01fe20048bd80590c4e455c01d80df002a03ac0548e45025e043a00ac01509fa20040a8926b00d6006400e80cd007203cc02e4019824613f401480a71ece016a00ac01122ae037c02c926b0c4e01ac3948eab1f82268409d900d09c6002c00a812100b600b4031401581de00a405384350062402c42f84e50d56032a000c007002a00040208023000218d40014001808e009c06f801109fa00040d0809d0126037c0538021085616743f687ef1b6e028c3ec90ff00c5000609180db01ba000473d859d0fda1fbc3ca8db7016600643ec82e124ce034a013c04701be00441af84fd004e00dc00183f9252a02bc6c5851700de234a013c011001603b406f90d10eca06648444021814e39ec0494015802a00840d080452592000a011c1a10089008600a89e90005005601080df020a06840528093002a031405387291cf61aac03187ed08ea04846db849f09ca0c02010cf090005007e0fb802f03321dbc05b401d878e0b5200dc22104dd00661af86ab0635001600d800d019a000c010801f01be0014001801d0032008c7e18007004e011200fc045003e3e1400c402382760fdc17280231faa4d8c34f859b043647ac04f401f800600ec00290b7003a3f0c00c805f0c4e00f406280c1009a001c0188435007e0e8423a87a91b6e007c66685110dd20e043018e770d7e02642b28e8c807f455c1e7804a807b406402340278d56017423a812110bd008e03f83f71fbd0066002801904c603ea00cc003000a3aac00280030032189c00e91570116037c7e18007008a10d401e8102803b000c010804500060074011803f00a604040138f8500f9009e018804300be013c1618026809f030c66684350d463c9201fd15701be013c022802d800e10d47c887a91b6e126c01f4023803a014401680530006455c011402d80a6007402f8003000a014409483cf072a455c06f8039000e14ec3558919133a1b541c4898905f20c244c0802d12e9014e027800280a3011402387730071013e1fb8dc50009012e1ca821701e224d42a0858a803b007400180219d56001200ec0030042002c0028169003a037c00380450aa200fa011c0df000e03bc02286ab004600f6090805c804715040b04021800600143a6800a803305a400c401f8d46380a002c011000a006a00bc48301060fb4222825e800b0034002400fa6de1f4a002c00f0046001407c80170042012c06f803d24b62194073821b003e13f40278763019a37bc355933d0b75013e27e90d109c2013a00fc35f0176007c02880ed02aa06cc0d180b90ed207fc7cc403d800a00f4025c01700834b2c001403d81fa13f406680df00020d7c13186ab007a098c119403d915e22cc95788b8804300141318091002f03e401080168053011480e800a802f001401380170089009e05280bd1f0a007a010c02101f2001c02e8e1d00890086002808f0042009c09789bf04c6014c284840f03ca3fd47e78179091204bc7a880a9010600dc04392bd07ba08bc29590071d320c1a013c02101f2001404183fb2542103c13180bf09fa009c01481310a3a037c36a839101ea0bb40e1402981060fec9508263004e04c406f87fb04660d7c45988af042a1c940f1838b05960952013c40f00a6079404183b1091202a497e8f51269205e480382bb04624c848ed84cd11650086010808f0129008607c800500423fd41318026804303e41fd80050df6008405980530816145c04184f102ba2214020803d00520fb201ec15d110a014c20580a9010600dc131808f00820fb4086908f031e476c03681af1bae00f444d4041905e10140ae840b00f6166c2f483c508961f5c003403d917a099c469403589e213f405a400581f2011c0038005007a000c1ce808f008200d470e805a806b455c01a80a9025e02542448f51022e0bac310890305ba3882020c4fd22ae037c091810a807b001c00bcddf001500160238005000601d4022401387ba16b42d58fd10765001600980bd0026036c05380cf01da010c1f9800f01c213f4002805b2616037c09185f9015a032a009c057008a005c020800b007a02e405f83f3008649cc06f80ad01ca0144017822303fa14ec6d9815520ba)) (q (ReplayFast.packedGroup 3 0x17401040018002000c7328021027e000c011802b005e002c012800f006a015c029400f87ea3b0c22a85bf084a010a005c0031cca008c0b88f0913c20034000813f000601942208032800b000c02e8e650001000e001893d000e00dc0668039001e00140a3802100c6125c10d83f31d56002c008802f005614ec000801f1c361fac3bd874b0b6e09ac39e859b0472054c02880530ab205ba007c059003a0112002c059008a00ec06f805b0016019475583f30002006483f928b002610b421f804d08de0014007804900e2032499681ff004e1de43f18071000200ac01780650e2201cc00d826b06b608e4029908f078a) (ReplayFast.packedGroup 1 0x3138001005a0014022805900060fd4006802f00ca005c02a801502ca423c00484cd089e11140d68ef680070014022800700b100060018001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27704 : (runProg 6 (evenMask 217) (s27704,get4 s27704 0) p27704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h21 h36 h38 h44 h56 h72 h74 h82 h85 h99 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s27704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R Z6092 u6 6),Z1009,Z1009⟩,⟨(R u37 Z1962 37),Z7160,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2889⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4772 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1252 u72 72),Z6738,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2310 101),Z7431,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z618,Z5029,Z618,Z618⟩,⟨Z1507,(R Z6890 u6 6),Z1507,Z1507⟩,⟨Z2450,(R (R Z7624 u21 21) u85 85),Z2450,Z2450⟩,Z3268⟩,⟨⟨Z768,(R Z5666 u36 36),Z768,Z768⟩,⟨Z1648,(R (R Z7012 u6 6) u104 104),Z1648,Z1648⟩,⟨Z2676,Z7846,Z2676,Z2676⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3998 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1110,Z6336,Z1110,Z1110⟩,⟨(R u121 Z2093 121),(R (R Z7322 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z352,(R (R (R Z4795 u8 8) u56 56) u72 72),Z352,Z352⟩,⟨(R u91 Z1379 91),(R (R Z6780 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2354 u38 38),(R Z7465 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3166⟩,⟨⟨Z681,(R Z5323 u56 56),Z681,Z681⟩,⟨Z1534,(R Z6927 u6 6),Z1534,Z1534⟩,⟨(R u57 Z2499 57),(R Z7663 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3304⟩,⟨⟨Z796,Z5789,Z796,Z796⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7034 u6 6),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u37 Z2708 37),Z3620⟩⟩,⟨⟨⟨Z88,Z4095,Z88,Z88⟩,⟨Z1167,Z6477,Z1167,Z1167⟩,⟨Z2160,(R Z7354 u104 104),Z2160,Z2160⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z500 74),(R (R Z4826 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1397 27),Z6819,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,(R (R (R Z7570 u21 21) u85 85) u104 104),Z2404,Z2404⟩,Z3198⟩,⟨⟨Z711,Z5390,Z711,Z711⟩,⟨(R u27 Z1566 27),(R (R (R Z6959 u6 6) u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u18 Z2560 18),Z7724,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3341⟩,⟨⟨(R Z829 u72 72),Z5966,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z7079,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,Z2783,Z3694⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4670,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1200 u85 85),(R Z6713 u6 6),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2233 44),Z7392,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,(R Z6860 u104 104),Z1447,Z1447⟩,⟨Z2434,(R (R Z7591 u21 21) u85 85),Z2434,Z2434⟩,Z3233⟩,⟨⟨Z742,(R Z5538 u56 56),Z742,Z742⟩,⟨Z1621,(R Z6980 u6 6),Z1621,Z1621⟩,⟨Z2621,(R Z7804 u104 104),Z2621,Z2621⟩,Z3469⟩,⟨⟨(R u91 Z967 91),(R (R (R Z6052 u6 6) u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1895 101),Z7115,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2827 u56 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1025,(R (R Z6118 u21 21) u85 85),Z1025,Z1025⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7165,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,Z2896⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4780 u8 8) u56 56) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6745,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),Z7440,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z645,(R Z5078 u36 36),Z645,Z645⟩,⟨Z1512,(R Z6896 u6 6),Z1512,Z1512⟩,⟨(R u44 Z2454 44),(R (R Z7629 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3277⟩,⟨⟨Z773,(R Z5711 u36 36),Z773,Z773⟩,⟨Z1652,(R Z7022 u6 6),Z1652,Z1652⟩,Z2682,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4014 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,(R (R Z6406 u21 21) u85 85),Z1137,Z1137⟩,⟨(R u121 Z2109 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4799 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1383 91),Z6790,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,Z7476,Z2371,Z2371⟩,Z3175⟩,⟨⟨Z699,Z5356,Z699,Z699⟩,⟨Z1541,(R Z6931 u6 6),Z1541,Z1541⟩,⟨(R u121 Z2525 121),Z7674,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3308⟩,⟨⟨(R Z802 u8 8),(R Z5839 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1752,Z7056,Z1752,Z1752⟩,(R u101 Z2734 101),Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4250,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,Z6488,Z1180,Z1180⟩,⟨(R Z2164 u108 108),(R Z7371 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z507 74),(R (R Z4836 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1404 27),Z6825,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2412,(R (R Z7575 u21 21) u85 85),Z2412,Z2412⟩,Z3202⟩,⟨⟨(R u74 Z715 74),Z5401,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1584 91),(R (R (R Z6965 u6 6) u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2578,(R Z7744 u104 104),Z2578,Z2578⟩,Z3355⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z6006,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u99 Z1848 99),(R (R Z7097 u21 21) u85 85),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2792,Z3742⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4744 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1223 u56 56),(R Z6719 u6 6),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u44 Z2242 44),(R (R Z7413 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z565,(R (R Z4887 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1494 u85 85),Z6871,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2438,(R (R Z7595 u21 21) u85 85),Z2438,Z2438⟩,Z3245⟩,⟨⟨Z753,(R Z5568 u56 56),Z753,Z753⟩,⟨Z1628,(R Z6988 u6 6),Z1628,Z1628⟩,⟨(R u99 Z2632 99),(R Z7809 u104 104),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3473⟩,⟨⟨(R u91 Z977 91),(R Z6062 u6 6),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1902 101),Z7124,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2833,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1035,Z6160,Z1035,Z1035⟩,⟨(R u101 Z1999 101),Z7170,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z2906 u104 104)⟩,⟨⟨(R Z321 u8 8),(R (R Z4785 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6767,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2329,Z7448,Z2329,Z2329⟩,(R u121 Z3137 121)⟩,⟨⟨Z665,(R Z5111 u56 56),Z665,Z665⟩,⟨Z1516,(R Z6900 u6 6),Z1516,Z1516⟩,⟨Z2471,(R Z7644 u104 104),Z2471,Z2471⟩,(R Z3290 u56 56)⟩,⟨⟨Z777,Z5737,Z777,Z777⟩,⟨Z1656,(R Z7026 u6 6),Z1656,Z1656⟩,Z2693,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4030 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z6420 u21 21) u85 85) u104 104),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u44 Z2119 44),(R Z7335 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z488 74),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1388 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,Z7480,Z2378,Z2378⟩,Z3186⟩,⟨⟨(R u74 Z703 74),Z5372,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1550,(R Z6936 u6 6),Z1550,Z1550⟩,⟨Z2541,Z7682,Z2541,Z2541⟩,Z3312⟩,⟨⟨Z810,Z5850,Z810,Z810⟩,⟨(R Z1762 u97 97),Z7066,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2753,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4550,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,Z6556,Z1184,Z1184⟩,⟨(R u99 Z2211 99),(R Z7375 u104 104),(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 Z511 74),(R (R Z4847 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1424 91),(R Z6840 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,(R (R (R Z7580 u21 21) u85 85) u104 104),Z2418,Z2418⟩,Z3206⟩,⟨⟨Z724,Z5416,Z724,Z724⟩,⟨(R u91 Z1591 91),(R (R (R Z6969 u6 6) u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2589 u82 82),Z7754,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3384⟩,⟨⟨(R u18 Z904 18),(R Z6032 u6 6),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u37 Z1879 37),(R (R Z7103 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2800,Z3747⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4753 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1228,(R Z6725 u6 6),Z1228,Z1228⟩,⟨(R u37 Z2278 37),(R (R Z7419 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 Z592 74),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1499 u85 85),Z6877,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2442 44),(R (R (R Z7608 u21 21) u85 85) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3258⟩,⟨⟨Z758,Z5601,Z758,Z758⟩,⟨Z1640,(R Z6995 u6 6),Z1640,Z1640⟩,⟨Z2647,Z7833,Z2647,Z2647⟩,Z3495⟩,⟨⟨Z989,(R Z6078 u6 6),Z989,Z989⟩,⟨(R u101 Z1937 101),Z7132,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2853,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3974 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1041 u82 82),Z6270,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7303,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R Z2911 u104 104)⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1355 u82 82),Z6774,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2348,Z7452,Z2348,Z2348⟩,(R u121 Z3144 121)⟩,⟨⟨Z670,(R Z5151 u36 36),Z670,Z670⟩,⟨Z1520,(R Z6921 u6 6),Z1520,Z1520⟩,⟨(R Z2485 u104 104),Z7649,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3298⟩,⟨⟨Z784,(R (R Z5770 u36 36) u56 56),Z784,Z784⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7030 u6 6),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2699,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4038 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R (R Z6434 u21 21) u85 85),Z1148,Z1148⟩,⟨(R u44 Z2131 44),Z7343,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z495 74),(R (R Z4811 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1392 91),(R (R Z6814 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z7484,Z2382,Z2382⟩,Z3194⟩,⟨⟨Z707,(R Z5380 u36 36),Z707,Z707⟩,⟨(R u27 Z1558 27),(R Z6942 u6 6),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2553,Z7695,Z2553,Z2553⟩,Z3316⟩,⟨⟨(R Z825 u72 72),(R Z5870 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u99 Z1801 99),(R Z7074 u104 104),(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R (R Z2777 u38 38) u56 56),Z3689⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4574 u36 36) u56 56),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1196 u85 85),Z6662,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2226 44),Z7386,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4857 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),Z6847,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2427,(R (R Z7585 u21 21) u85 85),Z2427,Z2427⟩,Z3210⟩,⟨⟨Z728,(R Z5450 u56 56),Z728,Z728⟩,⟨(R u91 Z1598 91),(R Z6976 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z7759,Z2594,Z2594⟩,Z3403⟩,⟨⟨(R u18 Z909 18),(R Z6044 u6 6),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u101 Z1889 101),Z7108,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2804,Z3756⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4766 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1238,Z6732,Z1238,Z1238⟩,⟨(R u37 Z2290 37),Z7424,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 Z603 74),(R (R Z5017 u36 36) u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1503,(R Z6885 u6 6),Z1503,Z1503⟩,⟨(R u44 Z2446 44),(R (R Z7618 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3263⟩,⟨⟨Z763,Z5636,Z763,Z763⟩,⟨Z1644,(R Z6999 u6 6),Z1644,Z1644⟩,⟨(R (R Z2672 u36 36) u56 56),Z7837,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3546⟩,⟨⟨(R u18 Z1002 18),(R Z6085 u6 6),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1941 101),Z7136,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2857,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1014,(R Z6095 u6 6),Z1014,Z1014⟩,⟨(R u37 Z1972 37),Z7161,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2890⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1253 u72 72),Z6742,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2311 101),Z7432,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3105⟩,⟨⟨Z621,Z5033,Z621,Z621⟩,⟨Z1508,(R Z6891 u6 6),Z1508,Z1508⟩,⟨Z2451,(R (R Z7625 u21 21) u85 85),Z2451,Z2451⟩,Z3270⟩,⟨⟨Z770,Z5691,Z770,Z770⟩,⟨Z1649,(R (R Z7013 u6 6) u104 104),Z1649,Z1649⟩,⟨Z2677,Z7847,Z2677,Z2677⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4002 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1113 18),Z6340,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u121 Z2096 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z406,(R (R Z4796 u8 8) u72 72),Z406,Z406⟩,⟨(R u91 Z1380 91),Z6782,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),(R Z7467 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3172⟩,⟨⟨Z687,Z5341,Z687,Z687⟩,⟨Z1536,(R Z6928 u6 6),Z1536,Z1536⟩,⟨(R u121 Z2516 121),(R Z7664 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3305⟩,⟨⟨(R Z798 u8 8),Z5793,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7035 u6 6),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u37 Z2714 37),Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4150 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1168,Z6479,Z1168,Z1168⟩,⟨(R u74 Z2161 74),Z7357,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z501 74),(R (R Z4827 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1399 27),(R Z6821 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2406,(R (R Z7572 u21 21) u85 85),Z2406,Z2406⟩,Z3199⟩,⟨⟨Z712,Z5394,Z712,Z712⟩,⟨(R u27 Z1570 27),(R (R (R Z6960 u6 6) u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2568,Z7728,Z2568,Z2568⟩,Z3351⟩,⟨⟨Z830,(R (R Z5978 u21 21) u85 85),Z830,Z830⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7080,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2784,Z3696⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4711 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1201,(R Z6715 u6 6),Z1201,Z1201⟩,⟨(R u44 Z2235 44),Z7395,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1469 u21 21),(R Z6861 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2435,(R (R Z7592 u21 21) u85 85),Z2435,Z2435⟩,Z3234⟩,⟨⟨Z744,(R Z5545 u36 36),Z744,Z744⟩,⟨Z1622,(R Z6982 u6 6),Z1622,Z1622⟩,⟨(R u99 Z2623 99),(R Z7805 u104 104),(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3470⟩,⟨⟨(R u91 Z970 91),(R Z6056 u6 6),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1896 101),Z7116,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2829 u56 56),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1032,(R (R Z6120 u21 21) u85 85),Z1032,Z1032⟩,⟨(R u101 (R u99 Z1996 99) 101),Z7167,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,Z2898⟩,⟨⟨(R Z297 u72 72),(R (R Z4781 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6746,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),Z7442,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z647,Z5081,Z647,Z647⟩,⟨Z1513,(R Z6897 u6 6),Z1513,Z1513⟩,⟨Z2455,(R (R Z7630 u21 21) u85 85),Z2455,Z2455⟩,Z3280⟩,⟨⟨Z774,(R (R Z5713 u36 36) u56 56),Z774,Z774⟩,⟨Z1653,(R Z7023 u6 6),Z1653,Z1653⟩,Z2687,Z3574⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4018 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,(R (R Z6408 u21 21) u85 85),Z1141,Z1141⟩,⟨(R Z2112 u97 97),(R (R Z7329 u21 21) u85 85),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4800 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1384 91),Z6792,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,Z7477,Z2374,Z2374⟩,Z3178⟩,⟨⟨Z700,(R Z5363 u36 36),Z700,Z700⟩,⟨Z1542,(R (R (R Z6933 u6 6) u21 21) u85 85),Z1542,Z1542⟩,⟨(R u121 Z2529 121),Z7676,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3309⟩,⟨⟨(R Z803 u8 8),(R Z5847 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1759 u97 97),Z7058,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u101 Z2738 101),Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4354 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z6510,Z1181,Z1181⟩,⟨Z2170,(R Z7372 u104 104),Z2170,Z2170⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z508 74),(R (R Z4838 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1421 91),Z6829,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,(R (R Z7576 u21 21) u85 85),Z2414,Z2414⟩,Z3203⟩,⟨⟨(R u74 Z716 74),Z5402,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1585 91),(R (R (R Z6966 u6 6) u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2579,(R Z7745 u104 104),Z2579,Z2579⟩,Z3357⟩,⟨⟨(R u18 Z887 18),Z6021,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u99 Z1854 99),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2794,Z3743⟩⟩,⟨⟨⟨Z183,(R (R Z4745 u8 8) u72 72),Z183,Z183⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6720 u6 6),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1495 u85 85),Z6873,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2439,(R (R Z7596 u21 21) u85 85),Z2439,Z2439⟩,Z3246⟩,⟨⟨Z754,(R Z5583 u56 56),Z754,Z754⟩,⟨Z1629,(R Z6989 u6 6),Z1629,Z1629⟩,⟨(R u99 Z2636 99),(R Z7811 u104 104),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3475⟩,⟨⟨(R u91 Z979 91),(R Z6064 u6 6),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1903 101),Z7126,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2839,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1036 u82 82),(R (R Z6242 u21 21) u85 85),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z2000 101),(R (R Z7294 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2908 u104 104)⟩,⟨⟨(R Z322 u8 8),(R (R Z4786 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1307,Z6768,Z1307,Z1307⟩,⟨Z2336,Z7449,Z2336,Z2336⟩,(R u121 Z3138 121)⟩,⟨⟨Z666,(R Z5123 u56 56),Z666,Z666⟩,⟨Z1517,(R Z6917 u6 6),Z1517,Z1517⟩,⟨Z2477,Z7646,Z2477,Z2477⟩,Z3293⟩,⟨⟨Z780,(R Z5747 u56 56),Z780,Z780⟩,⟨Z1657,(R Z7027 u6 6),Z1657,Z1657⟩,Z2695,Z3596⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1145 u85 85),(R (R Z6425 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2122,Z7337,Z2122,Z2122⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z489 74),(R (R Z4806 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1389 91),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2379,Z7481,Z2379,Z2379⟩,Z3188⟩,⟨⟨(R u74 Z704 74),(R Z5373 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1552,(R (R Z6938 u6 6) u104 104),Z1552,Z1552⟩,⟨Z2542,Z7683,Z2542,Z2542⟩,Z3313⟩,⟨⟨Z815,Z5851,Z815,Z815⟩,⟨(R Z1763 u97 97),(R (R Z7069 u21 21) u85 85),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2758,Z3665⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4561 u36 36),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1193,(R Z6606 u104 104),Z1193,Z1193⟩,⟨(R u99 Z2214 99),Z7383,(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4852 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z6842,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,(R (R Z7582 u21 21) u85 85),Z2420,Z2420⟩,Z3207⟩,⟨⟨Z725,Z5417,Z725,Z725⟩,⟨(R u91 Z1592 91),(R (R (R Z6970 u6 6) u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2590 u82 82),Z7755,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3385⟩,⟨⟨(R u18 Z905 18),(R Z6038 u6 6),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u37 Z1880 37),(R (R Z7104 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2801,Z3749⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4756 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1229,(R Z6726 u6 6),Z1229,Z1229⟩,⟨(R u37 Z2284 37),(R (R Z7420 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3089⟩,⟨⟨(R u74 Z593 74),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1500,Z6879,Z1500,Z1500⟩,⟨Z2443,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2443,Z2443⟩,Z3259⟩,⟨⟨Z759,(R Z5604 u56 56),Z759,Z759⟩,⟨Z1641,(R Z6996 u6 6),Z1641,Z1641⟩,⟨Z2649,Z7834,Z2649,Z2649⟩,Z3508⟩,⟨⟨(R u18 Z992 18),(R Z6081 u6 6),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1938 101),Z7133,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2854,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z6282,Z1095,Z1095⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7304,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z348 u72 72),(R (R Z4792 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1371 27),Z6775,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2350 u38 38),(R Z7462 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨Z671,(R Z5188 u56 56),Z671,Z671⟩,⟨Z1524,(R Z6922 u6 6),Z1524,Z1524⟩,⟨(R (R Z2486 u104 104) u108 108),Z7650,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3301⟩,⟨⟨Z787,(R Z5772 u36 36),Z787,Z787⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7031 u6 6),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2700,Z3615⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4042 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1155,(R (R Z6438 u21 21) u85 85),Z1155,Z1155⟩,⟨Z2148,Z7347,Z2148,Z2148⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z496 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1393 91),(R (R Z6815 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2386,Z7486,Z2386,Z2386⟩,Z3195⟩,⟨⟨(R u74 Z708 74),Z5382,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1559 27),(R Z6943 u6 6),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u18 Z2554 18),Z7696,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3319⟩,⟨⟨Z826,(R Z5871 u56 56),Z826,Z826⟩,⟨(R u99 Z1811 99),Z7076,(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R Z2778 u38 38),Z3690⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4657 u56 56),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1197 u85 85),Z6664,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2227 44),Z7388,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),(R Z6857 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2429,(R (R Z7586 u21 21) u85 85),Z2429,Z2429⟩,Z3211⟩,⟨⟨Z729,(R Z5466 u36 36),Z729,Z729⟩,⟨Z1606,(R Z6977 u6 6),Z1606,Z1606⟩,⟨(R Z2618 u35 35),Z7760,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3441⟩,⟨⟨Z936,(R (R (R Z6049 u6 6) u21 21) u85 85),Z936,Z936⟩,⟨(R u101 Z1891 101),Z7112,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2805,Z3757⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4768 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1240,(R (R Z6735 u21 21) u85 85),Z1240,Z1240⟩,⟨(R u37 Z2291 37),(R Z7426 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3100⟩,⟨⟨(R u74 Z605 74),Z5021,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1504,(R Z6886 u6 6),Z1504,Z1504⟩,⟨(R u44 Z2447 44),(R (R Z7620 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3264⟩,⟨⟨Z764,(R Z5648 u56 56),Z764,Z764⟩,⟨Z1645,(R Z7000 u6 6),Z1645,Z1645⟩,⟨(R (R Z2673 u36 36) u56 56),Z7838,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3547⟩,⟨⟨(R u18 Z1003 18),(R Z6087 u6 6),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R Z1957 u104 104),(R Z7146 u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2858,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1021,(R Z6096 u6 6),Z1021,Z1021⟩,⟨(R u37 Z1973 37),Z7163,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2892⟩,⟨⟨(R Z294 u72 72),(R (R Z4777 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6743,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),Z7434,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z640,Z5039,Z640,Z640⟩,⟨Z1510,(R (R Z6893 u6 6) u104 104),Z1510,Z1510⟩,⟨(R u44 Z2452 44),(R (R Z7627 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3271⟩,⟨⟨Z771,(R Z5703 u56 56),Z771,Z771⟩,⟨Z1650,(R (R Z7014 u6 6) u104 104),Z1650,Z1650⟩,⟨Z2679,Z7850,Z2679,Z2679⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4006 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,Z6344,Z1135,Z1135⟩,⟨(R u121 Z2102 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z429 u10 10),(R (R Z4797 u8 8) u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1381 91),(R Z6785 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2361,Z7474,Z2361,Z2361⟩,Z3173⟩,⟨⟨(R Z695 u6 6),Z5352,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1539,(R Z6929 u6 6),Z1539,Z1539⟩,⟨(R u121 Z2519 121),(R Z7665 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3306⟩,⟨⟨(R Z799 u8 8),Z5799,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1737 u38 38),(R Z7036 u6 6),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 Z2729 101),Z3633⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4242,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1170 u21 21),Z6485,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u74 Z2162 74),Z7358,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z504 74),(R (R Z4831 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1400 27),Z6823,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2407,(R (R Z7573 u21 21) u85 85),Z2407,Z2407⟩,Z3200⟩,⟨⟨Z713,(R Z5399 u56 56),Z713,Z713⟩,⟨(R u27 Z1571 27),(R (R (R Z6961 u6 6) u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2570,(R Z7742 u104 104),Z2570,Z2570⟩,Z3352⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z5997 u104 104),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R Z7095 u21 21) u85 85),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2788,Z3719⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4726,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1202,(R Z6716 u6 6),Z1202,Z1202⟩,⟨(R u44 Z2236 44),(R (R Z7411 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4883 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,Z6869,Z1470,Z1470⟩,⟨(R u44 Z2436 44),(R (R Z7593 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3236⟩,⟨⟨Z751,(R (R Z5547 u36 36) u56 56),Z751,Z751⟩,⟨Z1624,(R Z6986 u6 6),Z1624,Z1624⟩,⟨(R u99 Z2626 99),(R Z7806 u104 104),(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3471⟩,⟨⟨(R u91 Z971 91),(R Z6057 u6 6),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1897 101),Z7118,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2830 u56 56),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1033,Z6129,Z1033,Z1033⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7168,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,Z2900⟩,⟨⟨Z298,(R (R Z4782 u8 8) u72 72),Z298,Z298⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6747,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),(R Z7445 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z648,(R Z5098 u56 56),Z648,Z648⟩,⟨Z1514,(R Z6898 u6 6),Z1514,Z1514⟩,⟨Z2464,(R (R Z7631 u21 21) u85 85),Z2464,Z2464⟩,Z3283⟩,⟨⟨Z775,(R Z5734 u56 56),Z775,Z775⟩,⟨Z1654,(R Z7024 u6 6),Z1654,Z1654⟩,Z2690,Z3575⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4022 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z6410 u21 21) u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2117,(R (R Z7330 u21 21) u85 85),Z2117,Z2117⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4801 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,Z7478,Z2376,Z2376⟩,Z3180⟩,⟨⟨Z701,Z5366,Z701,Z701⟩,⟨Z1547,(R Z6934 u6 6),Z1547,Z1547⟩,⟨(R u121 Z2532 121),Z7678,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3310⟩,⟨⟨Z807,(R Z5848 u56 56),Z807,Z807⟩,⟨(R Z1760 u97 97),Z7064,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u101 Z2740 101),Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4526,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1182,(R Z6538 u104 104),Z1182,Z1182⟩,⟨(R Z2196 u35 35),(R Z7373 u104 104),(R Z2196 u35 35),(R Z2196 u35 35)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z509 74),(R (R Z4842 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1422 91),Z6835,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,(R (R Z7577 u21 21) u85 85),Z2415,Z2415⟩,Z3204⟩,⟨⟨Z717,(R Z5404 u56 56),Z717,Z717⟩,⟨(R u91 Z1586 91),(R (R (R Z6967 u6 6) u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2581,(R Z7746 u104 104),Z2581,Z2581⟩,Z3359⟩,⟨⟨(R u18 Z896 18),Z6023,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1860,(R (R Z7101 u21 21) u85 85),Z1860,Z1860⟩,Z2797,Z3745⟩⟩,⟨⟨⟨Z187,(R (R (R Z4747 u8 8) u56 56) u72 72),Z187,Z187⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6721 u6 6),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7417 u21 21) u85 85),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3052⟩,⟨⟨(R u44 Z583 44),(R (R Z4892 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1496,Z6875,Z1496,Z1496⟩,⟨(R u44 Z2440 44),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3247⟩,⟨⟨Z755,Z5591,Z755,Z755⟩,⟨Z1631,(R Z6990 u6 6),Z1631,Z1631⟩,⟨(R u99 Z2639 99),(R Z7812 u104 104),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3489⟩,⟨⟨(R u91 Z980 91),(R (R Z6070 u6 6) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z7129 u104 104),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,Z2845,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3890,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1037 u82 82),Z6250,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7297,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R Z2909 u104 104)⟩,⟨⟨(R Z323 u8 8),(R (R Z4787 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1330 u10 10),Z6769,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2339,Z7450,Z2339,Z2339⟩,(R u121 Z3142 121)⟩,⟨⟨Z668,(R Z5134 u56 56),Z668,Z668⟩,⟨Z1518,(R (R (R Z6919 u6 6) u21 21) u85 85),Z1518,Z1518⟩,⟨(R (R Z2482 u104 104) u108 108),Z7647,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3294⟩,⟨⟨Z781,(R Z5748 u56 56),Z781,Z781⟩,⟨Z1658,(R Z7028 u6 6),Z1658,Z1658⟩,Z2696,Z3602⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z6426 u21 21) u85 85),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u44 Z2128 44),Z7338,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z491 74),(R (R Z4807 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1390 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,Z7482,Z2380,Z2380⟩,Z3192⟩,⟨⟨Z705,(R Z5376 u36 36),Z705,Z705⟩,⟨Z1553,(R Z6940 u6 6),Z1553,Z1553⟩,⟨(R u18 Z2548 18),Z7691,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3314⟩,⟨⟨Z819,Z5852,Z819,Z819⟩,⟨(R u99 Z1797 99),Z7070,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R (R Z2774 u38 38) u56 56),Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4562 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,(R Z6618 u104 104),Z1194,Z1194⟩,⟨(R Z2219 u108 108),Z7384,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4853 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),Z6843,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,(R (R Z7583 u21 21) u85 85),Z2421,Z2421⟩,Z3208⟩,⟨⟨Z726,(R Z5427 u56 56),Z726,Z726⟩,⟨(R u91 Z1596 91),(R Z6972 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2591 u82 82),Z7756,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3386⟩,⟨⟨(R u18 Z906 18),(R Z6040 u6 6),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u37 Z1885 37),(R (R Z7105 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2802,Z3750⟩⟩,⟨⟨⟨Z191,(R (R Z4757 u8 8) u72 72),Z191,Z191⟩,⟨Z1231,(R Z6727 u6 6),Z1231,Z1231⟩,⟨(R u37 Z2285 37),(R (R Z7421 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3093⟩,⟨⟨Z596,(R (R (R Z4900 u8 8) u56 56) u72 72),Z596,Z596⟩,⟨Z1501,Z6880,Z1501,Z1501⟩,⟨Z2444,(R (R (R Z7610 u21 21) u85 85) u104 104),Z2444,Z2444⟩,Z3260⟩,⟨⟨Z760,(R Z5611 u36 36),Z760,Z760⟩,⟨Z1642,(R Z6997 u6 6),Z1642,Z1642⟩,⟨Z2662,Z7835,Z2662,Z2662⟩,Z3539⟩,⟨⟨Z999,(R Z6082 u6 6),Z999,Z999⟩,⟨(R u101 Z1939 101),Z7134,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2855,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3982 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1106 18),(R (R Z6298 u21 21) u85 85),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z7320 u21 21) u85 85),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z349 u72 72),(R (R Z4793 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1377 27),Z6776,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),(R Z7463 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z674,Z5261,Z674,Z674⟩,⟨Z1531,(R (R Z6924 u6 6) u104 104),Z1531,Z1531⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7661 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3302⟩,⟨⟨Z789,(R Z5777 u36 36),Z789,Z789⟩,⟨Z1712,(R Z7032 u6 6),Z1712,Z1712⟩,(R u37 Z2703 37),Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4046 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1157,(R (R Z6441 u21 21) u85 85),Z1157,Z1157⟩,⟨(R u74 Z2150 74),Z7349,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z497 74),(R (R Z4819 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1394,(R (R Z6816 u21 21) u85 85),Z1394,Z1394⟩,⟨Z2398,(R (R Z7567 u21 21) u85 85),Z2398,Z2398⟩,Z3196⟩,⟨⟨(R u74 Z709 74),Z5383,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1560 27),(R Z6944 u6 6),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u18 Z2557 18),Z7719,(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3326⟩,⟨⟨(R Z827 u72 72),(R Z5954 u6 6),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z7077,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R (R Z2779 u38 38) u56 56),Z3691⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4659 u56 56),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1198 u85 85),Z6678,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2229 44),Z7389,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R Z6858 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2430,(R (R Z7587 u21 21) u85 85),Z2430,Z2430⟩,Z3219⟩,⟨⟨Z733,(R (R Z5469 u36 36) u56 56),Z733,Z733⟩,⟨Z1618,(R Z6978 u6 6),Z1618,Z1618⟩,⟨(R Z2619 u35 35),Z7761,(R Z2619 u35 35),(R Z2619 u35 35)⟩,Z3443⟩,⟨⟨(R u27 Z941 27),(R (R (R Z6050 u6 6) u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1892 101),Z7113,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2806,Z3784⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4769 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1249,Z6736,Z1249,Z1249⟩,⟨(R u101 Z2304 101),Z7428,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3101 u108 108)⟩,⟨⟨Z608,Z5022,Z608,Z608⟩,⟨Z1505,(R (R (R Z6888 u6 6) u21 21) u85 85),Z1505,Z1505⟩,⟨(R u44 Z2448 44),(R (R Z7621 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3265⟩,⟨⟨Z765,Z5656,Z765,Z765⟩,⟨Z1646,(R (R Z7010 u6 6) u104 104),Z1646,Z1646⟩,⟨Z2674,Z7840,Z2674,Z2674⟩,Z3548⟩,⟨⟨(R u18 Z1005 18),(R Z6089 u6 6),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z1960 37),Z7158,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2886,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1022,Z6106,Z1022,Z1022⟩,⟨(R u37 Z1974 37),Z7164,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2894⟩,⟨⟨(R Z295 u72 72),(R (R Z4778 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6744,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),Z7438,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z643,Z5077,Z643,Z643⟩,⟨Z1511,(R Z6895 u6 6),Z1511,Z1511⟩,⟨(R u44 Z2453 44),(R (R Z7628 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3274⟩,⟨⟨Z772,(R Z5710 u36 36),Z772,Z772⟩,⟨Z1651,(R (R Z7015 u6 6) u104 104),Z1651,Z1651⟩,Z2680,Z3570⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1136,(R (R Z6402 u21 21) u85 85),Z1136,Z1136⟩,⟨(R u121 Z2106 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4798 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1382 91),Z6788,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,Z7475,Z2367,Z2367⟩,Z3174⟩,⟨⟨(R u74 Z698 74),(R Z5353 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1540,(R Z6930 u6 6),Z1540,Z1540⟩,⟨(R u121 Z2523 121),Z7673,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3307⟩,⟨⟨(R Z801 u8 8),Z5820,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1749,(R (R Z7055 u21 21) u85 85),Z1749,Z1749⟩,(R u101 Z2732 101),Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4246,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1173,Z6487,Z1173,Z1173⟩,⟨(R u74 Z2163 74),Z7360,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z506 74),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1401 27),Z6824,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2409,(R (R Z7574 u21 21) u85 85),Z2409,Z2409⟩,Z3201⟩,⟨⟨(R u74 Z714 74),Z5400,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1580 91),(R (R (R (R Z6963 u6 6) u21 21) u85 85) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2573,(R Z7743 u104 104),Z2573,Z2573⟩,Z3353⟩,⟨⟨(R u65 Z872 65),(R Z5999 u104 104),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u99 Z1847 99),(R (R Z7096 u21 21) u85 85),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2790,Z3727⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1206,(R (R (R Z6718 u6 6) u21 21) u85 85),Z1206,Z1206⟩,⟨(R u44 Z2239 44),(R (R Z7412 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z560,(R (R (R Z4885 u8 8) u56 56) u72 72),Z560,Z560⟩,⟨Z1483,Z6870,Z1483,Z1483⟩,⟨Z2437,(R (R Z7594 u21 21) u85 85),Z2437,Z2437⟩,Z3239⟩,⟨⟨Z752,(R Z5555 u56 56),Z752,Z752⟩,⟨Z1626,(R Z6987 u6 6),Z1626,Z1626⟩,⟨(R u99 Z2630 99),(R Z7807 u104 104),(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3472⟩,⟨⟨(R u91 Z973 91),(R Z6059 u6 6),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1901 101),Z7122,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2831 u56 56),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1034,Z6131,Z1034,Z1034⟩,⟨(R u101 Z1998 101),Z7169,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2903⟩,⟨⟨Z300,(R (R Z4784 u8 8) u72 72),Z300,Z300⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6766 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2325,Z7447,Z2325,Z2325⟩,(R u121 Z3136 121)⟩,⟨⟨Z657,Z5108,Z657,Z657⟩,⟨Z1515,(R Z6899 u6 6),Z1515,Z1515⟩,⟨Z2465,Z7633,Z2465,Z2465⟩,(R Z3285 u56 56)⟩,⟨⟨Z776,Z5736,Z776,Z776⟩,⟨Z1655,(R Z7025 u6 6),Z1655,Z1655⟩,Z2692,Z3579⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4023 u8 8) u72 72),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R (R Z6418 u21 21) u85 85) u104 104),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u44 Z2118 44),Z7333,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u74 Z486 74),(R (R Z4802 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1387 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,Z7479,Z2377,Z2377⟩,Z3181⟩,⟨⟨(R u74 Z702 74),Z5370,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1549,(R Z6935 u6 6),Z1549,Z1549⟩,⟨(R Z2537 u97 97),Z7680,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3311⟩,⟨⟨Z809,(R Z5849 u56 56),Z809,Z809⟩,⟨(R Z1761 u97 97),Z7065,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2748 u85 85),Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4542,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1183,(R Z6540 u104 104),Z1183,Z1183⟩,⟨(R u99 Z2207 99),(R Z7374 u104 104),(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 Z510 74),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1423 91),Z6837,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2417,(R (R Z7578 u21 21) u85 85),Z2417,Z2417⟩,Z3205⟩,⟨⟨Z721,Z5415,Z721,Z721⟩,⟨(R u91 Z1590 91),(R (R (R Z6968 u6 6) u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,(R Z7747 u104 104),Z2584,Z2584⟩,Z3382⟩,⟨⟨(R u18 Z898 18),(R Z6030 u6 6),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7102 u21 21) u85 85),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2798,Z3746⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4752 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6723 u6 6) u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2276,(R (R Z7418 u21 21) u85 85),Z2276,Z2276⟩,(R u44 Z3066 44)⟩,⟨⟨(R u44 Z585 44),(R (R Z4893 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1498 u85 85),Z6876,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2441 44),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3251⟩,⟨⟨Z757,(R Z5594 u56 56),Z757,Z757⟩,⟨Z1635,(R (R Z6993 u6 6) u104 104),Z1635,Z1635⟩,⟨Z2642,(R Z7815 u104 104),Z2642,Z2642⟩,Z3491⟩,⟨⟨(R u91 Z982 91),(R (R Z6072 u6 6) u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1936 101),Z7131,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2850,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3891,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u82 82),Z6254,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7299 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R Z2910 u104 104)⟩,⟨⟨(R Z324 u8 8),(R (R Z4788 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u74 Z1345 74),(R Z6771 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2341,Z7451,Z2341,Z2341⟩,(R u121 Z3143 121)⟩,⟨⟨Z669,Z5136,Z669,Z669⟩,⟨Z1519,(R Z6920 u6 6),Z1519,Z1519⟩,⟨(R (R Z2483 u104 104) u108 108),Z7648,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3295⟩,⟨⟨Z783,(R Z5749 u56 56),Z783,Z783⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7029 u6 6),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2698,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1147 u82 82),(R (R Z6428 u21 21) u85 85),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u44 Z2129 44),Z7339,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z492 74),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1391 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2381,Z7483,Z2381,Z2381⟩,Z3193⟩,⟨⟨Z706,(R (R Z5378 u36 36) u56 56),Z706,Z706⟩,⟨(R u27 Z1554 27),(R Z6941 u6 6),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u18 Z2551 18),Z7693,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3315⟩,⟨⟨(R Z824 u72 72),(R Z5869 u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u99 Z1800 99),Z7072,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R (R Z2776 u38 38) u56 56),Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4563 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u85 85),Z6654,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2224 44),Z7385,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z6844,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2424,(R (R Z7584 u21 21) u85 85),Z2424,Z2424⟩,Z3209⟩,⟨⟨Z727,(R Z5439 u56 56),Z727,Z727⟩,⟨(R u91 Z1597 91),(R (R Z6974 u6 6) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u82 82),Z7757,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3390⟩,⟨⟨(R u18 Z908 18),(R Z6041 u6 6),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7106 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2803,Z3752⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4761 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1234,(R Z6729 u6 6),Z1234,Z1234⟩,⟨(R u37 Z2287 37),(R (R Z7422 u21 21) u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3096⟩,⟨⟨(R u74 Z602 74),(R Z4962 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1502,Z6881,Z1502,Z1502⟩,⟨Z2445,(R (R (R Z7611 u21 21) u85 85) u104 104),Z2445,Z2445⟩,Z3262⟩,⟨⟨Z761,(R (R Z5613 u36 36) u56 56),Z761,Z761⟩,⟨Z1643,(R Z6998 u6 6),Z1643,Z1643⟩,⟨(R (R Z2670 u36 36) u56 56),Z7836,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3545⟩,⟨⟨(R u18 Z1001 18),(R Z6084 u6 6),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1940 101),Z7135,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2856,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3986 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1108 18),Z6328,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7321 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z350 u72 72),(R (R Z4794 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1378 91),Z6778,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2353 u38 38),(R Z7464 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3158⟩,⟨⟨Z675,(R Z5270 u36 36),Z675,Z675⟩,⟨Z1533,(R Z6926 u6 6),Z1533,Z1533⟩,⟨(R u57 Z2490 57),(R Z7662 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩,⟨⟨Z793,(R (R Z5783 u36 36) u56 56),Z793,Z793⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7033 u6 6),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u37 Z2706 37),Z3619⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4093,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1158,(R Z6464 u104 104),Z1158,Z1158⟩,⟨(R u74 Z2152 74),Z7351,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z498 74),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1395 27),(R (R Z6817 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2403,(R (R Z7568 u21 21) u85 85),Z2403,Z2403⟩,Z3197⟩,⟨⟨(R u74 Z710 74),Z5387,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1565 27),(R Z6945 u6 6),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u18 Z2559 18),Z7721,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3339⟩,⟨⟨(R Z828 u72 72),Z5958,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z7078,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,Z2781,Z3692⟩⟩,⟨⟨⟨Z141,Z4662,Z141,Z141⟩,⟨Z1199,Z6680,Z1199,Z1199⟩,⟨(R u44 Z2230 44),Z7390,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z554 91),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,(R Z6859 u104 104),Z1446,Z1446⟩,⟨Z2432,(R (R (R Z7589 u21 21) u85 85) u104 104),Z2432,Z2432⟩,Z3232⟩,⟨⟨Z739,(R Z5495 u56 56),Z739,Z739⟩,⟨Z1620,(R Z6979 u6 6),Z1620,Z1620⟩,⟨(R Z2620 u35 35),(R Z7803 u104 104),(R Z2620 u35 35),(R Z2620 u35 35)⟩,Z3452⟩,⟨⟨(R u91 Z964 91),(R (R (R Z6051 u6 6) u21 21) u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1893 101),Z7114,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2821,Z3786⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4771 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1251 u72 72),Z6737,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2307 101),Z7429,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z616 u108 108),Z5026,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1506,(R Z6889 u6 6),Z1506,Z1506⟩,⟨Z2449,(R (R Z7623 u21 21) u85 85),Z2449,Z2449⟩,Z3267⟩,⟨⟨Z766,(R Z5659 u56 56),Z766,Z766⟩,⟨Z1647,(R (R Z7011 u6 6) u104 104),Z1647,Z1647⟩,⟨Z2675,Z7841,Z2675,Z2675⟩,Z3550⟩,⟨⟨Z1008,(R Z6091 u6 6),Z1008,Z1008⟩,⟨(R u37 Z1961 37),Z7159,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2887,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27704 ok27704)
