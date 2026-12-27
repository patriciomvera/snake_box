import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 139649654702126) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 846775146571595802) (lf 70922862469153) (lf 70922862469153)) (node (lf 8523669583) (lf 8191291195521168441358) (lf 8523669583) (lf 8523669583))) (node (node (lf 1155085) (lf 954870333855924252) (lf 1155085) (lf 1155085)) (node (lf 12416524425) (lf 9150422815860589019164) (lf 12416524425) (lf 12416524425)) (node (lf 15906480325) (lf 999907976914124870) (lf 15906480325) (lf 15906480325)) (node (lf 2056315) (lf 882790197950447642) (lf 2056315) (lf 2056315))) (node (node (lf 5838725143) (lf 131954483036212) (lf 5838725143) (lf 5838725143)) (node (lf 417827) (lf 1117019162968784998) (lf 417827) (lf 417827)) (node (lf 14430150809) (lf 891820487486259268) (lf 14430150809) (lf 14430150809)) (node (lf 3211535) (lf 8191291207615796346916) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638221) (lf 139654084452478) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004373065261234) (lf 135802974699590) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 7305793435686459179020) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 129757271130206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3211649) (lf 1597575) (lf 1597575)) (node (lf 10773348927599102173218) (lf 136352327729216) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 869298094524989600) (lf 10737836064) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2007219) (lf 8707583860102396117012) (lf 2007219) (lf 2007219))) (node (node (lf 9961593105864873598982) (lf 1116999920575774750) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304812884109) (lf 9372062967922403770396) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448463) (lf 16577822828) (lf 14027448463) (lf 14027448463)) (node (lf 70926889492541) (lf 90170691190816) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1261038684137005076) (lf 963877535526600768) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 6936804533563976614036) (lf 9298167915131978907694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376087579) (lf 122054918537310) (lf 6376087579) (lf 6376087579)) (node (lf 3277083) (lf 108863462883376) (lf 3277083) (lf 3277083))) (node (node (lf 88521357615255) (lf 116558702215196) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187757) (lf 806234502648332300) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676933) (lf 9396289548) (lf 15906676933) (lf 15906676933)) (lf 3260747))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 125359358771296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 999897534573559844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121131061) (lf 107762072190996) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801122323) (lf 95669055479854) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243471) (lf 9297969753449839362088) (lf 4228243471) (lf 4228243471)) (node (lf 5839167571) (lf 936826796946096142) (lf 5839167571) (lf 5839167571)) (node (lf 140204511772894) (lf 882793496485330976) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 50031738707987) (lf 139651063988296) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564823) (lf 1117024661869101120) (lf 1564823) (lf 1564823)) (node (lf 69825364451415) (lf 6051225687487578062860) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326245) (lf 114361826410556) (lf 3326245) (lf 3326245))) (node (node (lf 7010483411371519295630) (lf 16107421726) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905906333) (lf 1062947927746248716) (lf 139100905906333) (lf 139100905906333)) (node (lf 16175128805) (lf 87970459942926) (lf 16175128805) (lf 16175128805)) (lf 3490139))) (node (node (node (lf 10134610055) (lf 878300893584719896) (lf 10134610055) (lf 10134610055)) (node (lf 1333096278779019300) (lf 131952939302936) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 181425459019842) (lf 891820490371940420) (lf 181425459019842) (lf 181425459019842)) (node (lf 16443416757) (lf 7231844337501482516506) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339658901) (lf 878307492130979886) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 954865387127341114) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295802005) (lf 846764700003172384) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 7674638258362913259556) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 1035951072684589152) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 1144050660901109880) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 6493992581253686394892) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 999906878006476868) (lf 3391797) (lf 3391797))) (node (node (lf 87046201075363972919820312) (lf 14362706006) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575611) (lf 1062947927880466446) (lf 12953575611) (lf 12953575611)) (node (lf 16846266603) (lf 96766553096206) (lf 16846266603) (lf 16846266603)) (lf 3244397)))) (node (node (node (node (lf 286727) (lf 3473785) (lf 286727) (lf 286727)) (node (lf 303139) (lf 123157382692916) (lf 303139) (lf 303139)) (node (lf 106115691421873) (lf 936847139119169562) (lf 106115691421873) (lf 106115691421873)) (node (lf 201217473626158) (lf 9530507278) (lf 201217473626158) (lf 201217473626158))) (node (node (lf 147336437276676) (lf 131954482839580) (lf 147336437276676) (lf 147336437276676)) (node (lf 19998916654) (lf 8412670146501176623132) (lf 19998916654) (lf 19998916654)) (node (lf 5436465223) (lf 13959299123) (lf 5436465223) (lf 5436465223)) (node (lf 8523833435) (lf 891797397205205018) (lf 8523833435) (lf 8523833435))) (node (node (lf 10671546515) (lf 878307492936286266) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 1144050656337707128) (lf 1466531) (lf 1466531)) (node (lf 16711950549) (lf 107761267376196) (lf 16711950549) (lf 16711950549)) (node (lf 3326223) (lf 129753378816036) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413228692) (lf 11543969816) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1548349) (lf 1114163) (lf 1548349) (lf 1548349)) (node (lf 64328745918533) (lf 882782501369053196) (lf 64328745918533) (lf 64328745918533)) (lf 3522881))) (node (node (node (lf 1597603) (lf 10604339230) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 15301640264) (lf 95119098552483) (lf 95119098552483)) (node (lf 1614019) (lf 98417029152800) (lf 1614019) (lf 1614019)) (node (lf 2023603) (lf 90169885884436) (lf 2023603) (lf 2023603))) (node (node (lf 927837191354310794) (lf 878300894658461736) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1062952877965025420) (lf 1035922482899238942) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712209) (lf 135804585246814) (lf 1712209) (lf 1712209)) (node (lf 139104664527037) (lf 7231916398394055458848) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88520954912905) (lf 131954483134528) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857884217955877012) (lf 9298276001523035996206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070931) (lf 6493893502061884063756) (lf 14967070931) (lf 14967070931)) (node (lf 3359007) (lf 8191291214212866113584) (lf 3359007) (lf 3359007))) (node (node (lf 88521357582479) (lf 136349911810076) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 1112496869495832588) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369543845) (lf 6051198666989325418510) (lf 15369543845) (lf 15369543845)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 15301959780) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 1112496871911751728) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564565) (lf 8191246162823429537812) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801187861) (lf 107215270019136) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465417232550) (lf 9298023796645367906344) (lf 104465417232550) (lf 104465417232550)) (node (lf 14295916691) (lf 78074453426190) (lf 14295916691) (lf 14295916691)) (node (lf 70927023841401) (lf 8707755003485306273824) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10404369013426366930962) (lf 1035944475614822484) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023575) (lf 9372081002112122585152) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 84671790792716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 7674737355146901635140) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627843072142) (lf 11544100904) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401632412) (lf 806234502782550030) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16175128745) (lf 6493992582353198022670) (lf 16175128745) (lf 16175128745)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 1008913529116033048) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 8412426952121298173980) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925325) (lf 16577495108) (lf 1925325) (lf 1925325)) (node (lf 974935) (lf 7231862351899992031258) (lf 974935) (lf 974935))) (node (node (lf 117110136316053) (lf 1035935128356700206) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 131954281644096) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422856248672278) (lf 1062937482117349408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 103365099356196) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477269) (lf 1144037463741677664) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526441) (lf 98416223911956) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 90169349013516) (lf 70925010214945) (lf 70925010214945)) (node (lf 3408183) (lf 936857582734803014) (lf 3408183) (lf 3408183))) (node (node (lf 88521357631641) (lf 1966252) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 882803943187972116) (lf 12819325103) (lf 12819325103)) (node (lf 200119438647396) (lf 7305757407988951777294) (lf 200119438647396) (lf 200119438647396)) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 105565599039546) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171361) (lf 1112511164086730778) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507057660081) (lf 7231817312605183361044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918828891447050372) (lf 878294296917508126) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 8412724189696705167388) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 999913478498795600) (lf 6375989319) (lf 6375989319)) (node (lf 16980599003) (lf 122056126218266) (lf 16980599003) (lf 16980599003))) (node (node (lf 7895918115861830975622) (lf 1008913531397734458) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 9150395804158429397038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136354475983060) (lf 1062958372838277190) (lf 136354475983060) (lf 136354475983060)) (node (lf 3277077) (lf 1062939680603734052) (lf 3277077) (lf 3277077))) (node (node (lf 18144022454287) (lf 86871887822876) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 122057804283998) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604257418382426180) (lf 8707754992490189996044) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 1409091) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 17046683720) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1112496871106445348) (lf 1613893) (lf 1613893)) (node (lf 1859795) (lf 7305703368091958116372) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 963877533915988008) (lf 5570207763) (lf 5570207763)) (node (lf 3288719375) (lf 1080981568916996126) (lf 3288719375) (lf 3288719375)) (node (lf 184724396580942) (lf 891789701160681484) (lf 184724396580942) (lf 184724396580942)) (node (lf 139105000063164) (lf 8707655924293503942688) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10805780617) (lf 116561319460936) (lf 10805780617) (lf 10805780617)) (node (lf 1564857) (lf 9371810779537410097204) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 8190993956846249820172) (lf 16846119067) (lf 16846119067)) (node (lf 3211553) (lf 8707863098672456384560) (lf 3211553) (lf 3211553))) (node (node (lf 122608365609119) (lf 11544018974) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 1112497969007476748) (lf 106115557138589) (lf 106115557138589)) (node (lf 9003074083391570215076) (lf 8191020979543525720078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342673))) (node (node (node (lf 1105927) (lf 1966275) (lf 1105927) (lf 1105927)) (node (lf 11745435815) (lf 16108011622) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044231) (lf 11812134960) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712114405) (lf 8191291198819703324692) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980840614172431630340) (lf 123158389948512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465350049934) (lf 131953073684526) (lf 104465350049934) (lf 104465350049934)) (node (lf 46734814781461) (lf 999880490264281108) (lf 46734814781461) (lf 46734814781461)) (node (lf 70927023808577) (lf 8707800039481580060704) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8043492070650799079562) (lf 1144030866671910996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639449) (lf 9371954912317672259668) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862815) (lf 6936696424625011425292) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 891820486949388356) (lf 3244331) (lf 3244331))) (node (node (lf 53328528793629) (lf 123156577386536) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592303) (lf 891811142040076302) (lf 4362592303) (lf 4362592303)) (node (lf 16711983273) (lf 7674584203072756809742) (lf 16711983273) (lf 16711983273)) (lf 3391845))) (node (node (node (lf 83572078723204) (lf 1135014318682636312) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318121808009) (lf 864785696924631068) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925327) (lf 1112518863486812228) (lf 1925327) (lf 1925327)) (node (lf 2023639) (lf 8707601877799440515098) (lf 2023639) (lf 2023639))) (node (node (lf 7822230220957885309074) (lf 1144021519413788718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544936) (lf 16107536456) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134471) (lf 11006967844) (lf 14430134471) (lf 14430134471)) (node (lf 3383707) (lf 8191237164420267802660) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 1135032463510175844) (lf 88521223397525) (lf 88521223397525)) (node (lf 9150449853405299277976) (lf 98417297653796) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025113761) (lf 7305703363693911605260) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 8707863110767084290118) (lf 3522871) (lf 3522871))) (node (node (lf 123705863954585) (lf 105564793733166) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325167) (lf 936847138716516372) (lf 17114325167) (lf 17114325167)) (node (lf 139104396091565) (lf 107761669537806) (lf 139104396091565) (lf 139104396091565)) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 136351925076026) (lf 55528894275619) (lf 55528894275619)) (node (lf 869299194305118384) (lf 1112496870838009888) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 111830139851395718072385586) (lf 7231844334202947633172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1215997190170861574) (lf 954870333990141982) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130304007577741) (lf 9150611967044938924060) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989263) (lf 14899634270) (lf 6375989263) (lf 6375989263)) (node (lf 17114816699) (lf 999883788262293530) (lf 17114816699) (lf 17114816699))) (node (node (lf 1261025489527685140) (lf 1116999922454822970) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103916265447573) (lf 9297996778346138517550) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354475966616) (lf 14899282014) (lf 136354475966616) (lf 136354475966616)) (node (lf 3473689) (lf 7674728336952530599984) (lf 3473689) (lf 3473689))) (node (node (lf 34636696870927) (lf 98966515908636) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810909) (lf 806225706555179020) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789637) (lf 8707800028486463782924) (lf 15369789637) (lf 15369789637)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 16107880534) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910645915652) (lf 936847139790258212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2007157) (lf 7231970434992514236436) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 131954482937896) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 9150368779262130241576) (lf 4228259887) (lf 4228259887)) (node (lf 131955422773452) (lf 720654014831919118) (lf 131955422773452) (lf 131955422773452)) (node (lf 8658083935) (lf 8191201133424225517600) (lf 8658083935) (lf 8658083935))) (node (node (lf 1269787) (lf 126456924258376) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 9150449853951027707962) (lf 1564851) (lf 1564851)) (node (lf 53332690034719) (lf 7231790286609372577804) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195173) (lf 108864268189756) (lf 3195173) (lf 3195173))) (node (node (lf 122606218076303) (lf 105563719991326) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 9396215820) (lf 139101174472861) (lf 139101174472861)) (node (lf 13208400238163494748198) (lf 6051252710184853962766) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 878287699444989976) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 138555109113976) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575395639430) (lf 882808893070671932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980549845) (lf 129752305074196) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190675) (lf 136352529481848) (lf 99516071190675) (lf 99516071190675)) (node (lf 167129056133160) (lf 864790096044884020) (lf 167129056133160) (lf 167129056133160)) (node (lf 1531287650685190164) (lf 10335879194) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 70926889394241) (lf 8707863089876363362336) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1286173) (lf 1117010368419266646) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 1144046261780856928) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194654) (lf 87970325725196) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211569) (lf 122058944790596) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293661) (lf 12483657786) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341791) (lf 12013649934) (lf 4228341791) (lf 4228341791)) (node (lf 136354878750888) (lf 738668412804562958) (lf 136354878750888) (lf 136354878750888)) (lf 3457383))) (node (node (node (lf 92369178402948) (lf 878297595318222876) (lf 92369178402948) (lf 92369178402948)) (node (lf 11342749833) (lf 1144008873822109724) (lf 11342749833) (lf 11342749833)) (node (lf 8634058124478226382986) (lf 13288529990) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1693419988264583224) (lf 96767358402586) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1237015) (lf 963877534721294388) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880040) (lf 1144030865128407124) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430036119) (lf 999895883427070000) (lf 14430036119) (lf 14430036119)) (node (lf 3260685) (lf 108862657576996) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186389) (lf 1135033563021803622) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 135802840481860) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504023779) (lf 8707655913298387664908) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 13959692368) (lf 3506491) (lf 3506491))) (node (node (lf 123708011454617) (lf 125356003328046) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221944865) (lf 1112518860265586708) (lf 35738221944865) (lf 35738221944865)) (node (lf 8855504637150434525356) (lf 8191246159524894654478) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473779))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 1008911880453062808) (lf 102266661453876) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96716463925156082222497824) (lf 882803943590625306) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8523669551) (lf 936826796409225230) (lf 8523669551) (lf 8523669551))) (node (node (lf 147336437276676) (lf 963877533110681628) (lf 147336437276676) (lf 147336437276676)) (node (lf 6789194545579406164104) (lf 9371783744745506291740) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758931085) (lf 1062958375723958342) (lf 13758931085) (lf 13758931085)) (node (lf 8523849851) (lf 7674737332057157451802) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893331) (lf 1116999922052169780) (lf 10268893331) (lf 10268893331)) (node (lf 417811) (lf 136355549380728) (lf 417811) (lf 417811)) (node (lf 16711950551) (lf 936856483760046148) (lf 16711950551) (lf 16711950551)) (node (lf 3244303) (lf 8707800041680603316260) (lf 3244303) (lf 3244303))) (node (node (lf 103914386137229) (lf 1135043458626453624) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 114358336749619) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520133) (lf 107761535320076) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375425) (lf 14899216478) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3309953) (lf 1335435) (lf 1335435)) (node (lf 10773348921001831055364) (lf 138551351017536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1597507) (lf 12013797408) (lf 1597507) (lf 1597507)) (node (lf 2056439) (lf 720657312829931540) (lf 2056439) (lf 2056439))) (node (node (lf 783713206178758790) (lf 1144021518340046878) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 846773498580074636) (lf 9372080982320913285148) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 1466496) (lf 14966972615) (lf 14966972615)) (node (lf 114852675792889672658419772) (lf 8191093047033168429088) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88520954929289) (lf 1008913531800387648) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759972) (lf 9150620984139798331438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586587) (lf 129751499931756) (lf 6107586587) (lf 6107586587)) (node (lf 3293467) (lf 8191246178216592326704) (lf 3293467) (lf 3293467))) (node (node (lf 88521357615247) (lf 123155772080156) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187741) (lf 1112479277309526028) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676901) (lf 8707863078881247084556) (lf 15906676901) (lf 15906676901)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 14362894422) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 16107962464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 1062947929356861476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389566565) (lf 8191237155624174780436) (lf 8389566565) (lf 8389566565))) (node (node (lf 29139004497941) (lf 107214062059566) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524477583) (lf 7084387486198430908456) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 9530572814) (lf 6107603027) (lf 6107603027)) (node (lf 140204511772862) (lf 7674737335355692335136) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10404224882845128286226) (lf 963886881576763476) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023615) (lf 1135039060378615872) (lf 2023615) (lf 2023615)) (node (lf 69825364451359) (lf 7231817308207136849932) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375401) (lf 122058407919676) (lf 3375401) (lf 3375401))) (node (node (lf 8191075032088930599054) (lf 136350046027806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7084401006900703232156) (lf 98415686975500) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16711999717) (lf 8191075022739054264334) (lf 16711999717) (lf 16711999717)) (lf 3162463))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 11208351879) (lf 11208351879)) (node (lf 1333096279248805926) (lf 1143997876692123672) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1695949) (lf 936856486645727300) (lf 1695949) (lf 1695949)) (node (lf 991351) (lf 7305631313796454940698) (lf 991351) (lf 991351))) (node (node (lf 117108525703317) (lf 95666840338478) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783081) (lf 131953878990906) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416725) (lf 882793497022201888) (lf 16443416725) (lf 16443416725)) (node (lf 3195139) (lf 96768029491236) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 131956429316192) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622761) (lf 1144052859924365436) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 7231862344203410636812) (lf 70925010329681) (lf 70925010329681)) (node (lf 3473717) (lf 114362497499206) (lf 3473717) (lf 3473717))) (node (node (lf 10625756967207516225564) (lf 15033794656) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 98415821193230) (lf 12953575599) (lf 12953575599)) (node (lf 1941613) (lf 8191147080333092323342) (lf 1941613) (lf 1941613)) (lf 3309933)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 319523) (lf 125356405981236) (lf 319523) (lf 319523)) (node (lf 106115691421857) (lf 10335182874) (lf 106115691421857) (lf 106115691421857)) (node (lf 201219084238894) (lf 8707863079980758712334) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 112711552966797) (lf 1116999920441557020) (lf 112711552966797) (lf 112711552966797)) (node (lf 19998916642) (lf 9150539909450900865052) (lf 19998916642) (lf 19998916642)) (node (lf 6376005711) (lf 13960110160) (lf 6376005711) (lf 6376005711)) (node (lf 8523833403) (lf 114359544709146) (lf 8523833403) (lf 8523833403))) (node (node (lf 14429642899) (lf 107214866546746) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 1144052855360962684) (lf 1466515) (lf 1466515)) (node (lf 15101239449) (lf 936857583271673926) (lf 15101239449) (lf 15101239449)) (node (lf 3178773) (lf 11006902308) (lf 3178773) (lf 3178773))) (node (node (lf 846763051944411276) (lf 10201137176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026805) (lf 1466504) (lf 35738222026805) (lf 35738222026805)) (node (lf 64328745918501) (lf 7674737324360576057356) (lf 64328745918501) (lf 64328745918501)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 1966152) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630403) (lf 806241101328810020) (lf 1630403) (lf 1630403)) (node (lf 2056419) (lf 8191093040436098662420) (lf 2056419) (lf 2056419))) (node (node (lf 7600842271574514024582) (lf 878307491728326696) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1062952877763625100) (lf 1144008873956327454) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791076936) (lf 129750962896947) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139105000128748) (lf 7305703374689027883040) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10805780629) (lf 1116999922857476160) (lf 10805780629) (lf 10805780629)) (node (lf 466967) (lf 1080969475765305396) (lf 466967) (lf 466967)) (node (lf 16846151899) (lf 7231763265011608305676) (lf 16846151899) (lf 16846151899)) (node (lf 3408159) (lf 122057602613296) (lf 3408159) (lf 3408159))) (node (node (lf 122606352326807) (lf 138548935098396) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399599773) (lf 891789696731340812) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081079461) (lf 7231790287708884205582) (lf 134706081079461) (lf 134706081079461)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 15302418532) (lf 13221666949) (lf 13221666949)) (node (lf 3154452519) (lf 126459138850916) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 891811144321777712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564533) (lf 8707754996888236507156) (lf 7852564533) (lf 7852564533))) (node (node (lf 83417800140907063963435012) (lf 13087637576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 96768768655502) (lf 9371810772940340330536) (lf 96768768655502) (lf 96768768655502)) (node (lf 14430134419) (lf 738671711876317204) (lf 14430134419) (lf 14430134419)) (node (lf 70927023841377) (lf 891800695740088352) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 87421711769747) (lf 131955624009812) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361316282518) (lf 1144039658134208584) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424395685918) (lf 8707556834106585333772) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522857) (lf 108864805060676) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140077751713934) (lf 105564391079976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298010295745849426076) (lf 806241099852414990) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711999657) (lf 6936714440123032567822) (lf 16711999657) (lf 16711999657)) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 1026927927625547800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879653543) (lf 9297870667660967264284) (lf 11879653543) (lf 11879653543)) (node (lf 1679499) (lf 999906881429028932) (lf 1679499) (lf 1679499)) (node (lf 2040055) (lf 7305649328194964455450) (lf 2040055) (lf 2040055))) (node (node (lf 117110136348821) (lf 131954482987054) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 1116998272247857216) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419007622332438) (lf 87970058076192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163))) (node (node (lf 33537319477261) (lf 1035953271707844708) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 98416626565146) (lf 12953526425) (lf 12953526425)) (node (lf 1585337444088922144) (lf 8191093036038052151308) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3424567) (lf 122059079008326) (lf 3424567) (lf 3424567))) (node (node (lf 106113677910173) (lf 16644407416) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 891811142442729492) (lf 12819325087) (lf 12819325087)) (node (lf 200119438647396) (lf 103363622961166) (lf 200119438647396) (lf 200119438647396)) (lf 3260783)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 1017911383462019235) (lf 117660227125306) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557105825) (lf 1062947928685772826) (lf 106115557105825) (lf 106115557105825)) (node (lf 16174948529) (lf 7305604288900155785236) (lf 16174948529) (lf 16174948529))) (node (node (lf 918828892453707914) (lf 107213927727134) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304007577765) (lf 9150593952646429409308) (lf 130304007577765) (lf 130304007577765)) (node (lf 647239) (lf 1112511167710609488) (lf 647239) (lf 647239)) (node (lf 16980598971) (lf 129752707727386) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 1026927929907249210) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 9297969756748374245422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159665344664) (lf 108860779003974) (lf 123159665344664) (lf 123159665344664)) (node (lf 3375385) (lf 7231970450385677025328) (lf 3375385) (lf 3375385))) (node (node (lf 52229017165851) (lf 92369446043676) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860061) (lf 129754385678444) (lf 68723570860061) (lf 68723570860061)) (node (lf 13134604257418382426148) (lf 891789700623810572) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 1597612) (lf 4630618117) (lf 4630618117)) (node (lf 125905692598437) (lf 123159530176596) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 891811143516471332) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859763) (lf 7674638249566820237332) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1008913530189774888) (lf 1812127763) (lf 1812127763)) (node (lf 401455) (lf 954857690277511208) (lf 401455) (lf 401455)) (node (lf 184724396580936) (lf 936825697434468364) (lf 184724396580936) (lf 184724396580936)) (node (lf 1139548161054703804) (lf 7231970441589584003104) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12416458905) (lf 117660831105096) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 9298185932829023305780) (lf 1515687) (lf 1515687)) (node (lf 1126021967331868826) (lf 8707502790911056789516) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277089) (lf 7305793462074738245692) (lf 3277089) (lf 3277089))) (node (node (lf 87421577519247) (lf 95668115193886) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 936847138179645452) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 8707529813608332689422) (lf 1892455) (lf 1892455)) (lf 3375445))) (node (node (node (lf 1543626759) (lf 16644595832) (lf 1543626759) (lf 1543626759)) (node (lf 15503532199) (lf 16644964472) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575865442498) (lf 16577331248) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712114389) (lf 8707800032884510294036) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980840616371454885892) (lf 125357413204068) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 1116988376643207214) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 81372988309524) (lf 64327135043605) (lf 64327135043605)) (node (lf 70927023611969) (lf 122056528871456) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8043618172539944263818) (lf 1008923977362178134) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639541) (lf 9371972933313251541088) (lf 8120639541) (lf 8120639541)) (node (lf 140202699579551) (lf 7231844329804901122060) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309867) (lf 114362363281476) (lf 3309867) (lf 3309867))) (node (node (lf 35736342749209) (lf 16107503656) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 1112497969141694478) (lf 4362592287) (lf 4362592287)) (node (lf 16712081577) (lf 90169483231246) (lf 16712081577) (lf 16712081577)) (lf 3457381))) (node (node (node (lf 92368171745412) (lf 1144021517937393688) (lf 92368171745412) (lf 92368171745412)) (node (lf 11879653541) (lf 94568469561372) (lf 11879653541) (lf 11879653541)) (node (lf 1794243) (lf 107764153057348) (lf 1794243) (lf 1794243)) (node (lf 2039929) (lf 7231916395095520575514) (lf 2039929) (lf 2039929))) (node (node (lf 7822230218758660702340) (lf 878307492533633076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497320616) (lf 139649520484424) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134423) (lf 999889286357303332) (lf 14430134423) (lf 14430134423)) (node (lf 3178765) (lf 8707745998485074772004) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 1144039662764933220) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 98418102960176) (lf 1531963) (lf 1531963)) (node (lf 15101206689) (lf 7674638245168773726220) (lf 15101206689) (lf 15101206689)) (node (lf 3359035) (lf 1062958372301406278) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454623) (lf 11677532206) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 936830094340128788) (lf 17114325151) (lf 17114325151)) (node (lf 139104127590573) (lf 8191237152325639897102) (lf 139104127590573) (lf 139104127590573)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 55528894308389) (lf 138550948364346) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194305118368) (lf 891811143248035872) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2023669) (lf 7305631310497920057364) (lf 2023669) (lf 2023669))) (node (node (lf 1216014782356905990) (lf 1008913529518686238) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103915460010125) (lf 9371972895929856196636) (lf 103915460010125) (lf 103915460010125)) (node (lf 647183) (lf 15838576691) (lf 647183) (lf 647183)) (node (lf 16846250171) (lf 7231862355198526914592) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 1144021520219095098) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103915996881045) (lf 8486367060699206123566) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 15838806124) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 107763951239216) (lf 3522841) (lf 3522841))) (node (node (lf 52228882915343) (lf 102265050841116) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658630518499585720348) (lf 806229005090111500) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15369789605) (lf 936825696897597452) (lf 15369789605) (lf 15369789605)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 13087752250) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 136353804124246) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839618) (lf 936838890433151012) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8389599349) (lf 7305757411287486660628) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 1116999921246863400) (lf 14161240211) (lf 14161240211)) (node (lf 3288719375) (lf 9297942731852075089960) (lf 3288719375) (lf 3288719375)) (node (lf 1080987069898670284) (lf 738668413341433870) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8658083903) (lf 7674728328156437577760) (lf 8658083903) (lf 8658083903))) (node (node (lf 32437673631771) (lf 16107724872) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466535) (lf 9371810782835944980538) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 7305577262904345001996) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 8191246184813662093372) (lf 3227941) (lf 3227941))) (node (node (lf 122608365592731) (lf 117658348077086) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 16577036300) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007367) (lf 6493974567954688507918) (lf 15504007367) (lf 15504007367)) (lf 3408215))) (node (node (node (lf 10134560903) (lf 878294296514854936) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 139654620758136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 891816092325429308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980549813) (lf 9933160468) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108257235091) (lf 139651064365182) (lf 117108257235091) (lf 117108257235091)) (node (lf 167130062790702) (lf 1116991675178090548) (lf 167130062790702) (lf 167130062790702)) (node (lf 14295916741) (lf 84671523192858) (lf 14295916741) (lf 14295916741)) (node (lf 70926620958785) (lf 1062937481580478496) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 18143888236565) (lf 1135024766928781398) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825541145) (lf 9372063005305799114848) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161129118) (lf 8191075021639542636556) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 129755526299716) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 12886310976) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 9530433550) (lf 8523341883) (lf 8523341883)) (node (lf 136355549855912) (lf 7231916388498450808846) (lf 136355549855912) (lf 136355549855912)) (lf 3539303))) (node (node (node (lf 1155211) (lf 878300893853155356) (lf 1155211) (lf 1155211)) (node (lf 101716705222793) (lf 7084360458003596869660) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027432133) (lf 16577511494) (lf 14027432133) (lf 14027432133)) (node (lf 1693423836756623416) (lf 7305757414586021543962) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 2080579607) (lf 1008913530995081268) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564863656) (lf 131956429127776) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9076798001593970114710) (lf 882808890184990780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 8191246171619522560036) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 1144040762276560998) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 108860778528819) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369789603) (lf 7231970430594467725324) (lf 15369789603) (lf 15369789603)) (node (lf 3178813) (lf 8707863116264642429008) (lf 3178813) (lf 3178813))) (node (node (lf 864779649745649816) (lf 126455514972206) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862567473) (lf 806232304564568090) (lf 70922862567473) (lf 70922862567473)) (node (lf 9298240007368015970476) (lf 8707754993589701623822) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 1112496870435356698) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 201219084435534) (lf 122055320911886) (lf 201219084435534) (lf 201219084435534))) (node (node (lf 17985282052) (lf 1008913529384468508) (lf 17985282052) (lf 17985282052)) (node (lf 163831125229602) (lf 8265006121918684200988) (lf 163831125229602) (lf 163831125229602)) (node (lf 15906480269) (lf 1112518863621029958) (lf 15906480269) (lf 15906480269)) (node (lf 8389615707) (lf 108861986488346) (lf 8389615707) (lf 8389615707))) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 139654084264062) (lf 1482931) (lf 1482931)) (node (lf 15101255833) (lf 13154451524) (lf 15101255833) (lf 15101255833)) (node (lf 3260687) (lf 936838891037130788) (lf 3260687) (lf 3260687))) (node (node (lf 6936696433977169445004) (lf 1144050657881211000) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1126003273486450842) (lf 114358337069136) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 59930162520101) (lf 8191237151226128269324) (lf 59930162520101) (lf 59930162520101)) (node (lf 3408193) (lf 15838740588) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 139650862661696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 16577200160) (lf 565315) (lf 565315)) (node (lf 2023651) (lf 7231862348601457147924) (lf 2023651) (lf 2023651))) (node (node (lf 927828394254614662) (lf 107213927809064) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1062952877965025444) (lf 783720903766032414) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893165199) (lf 2023552) (lf 13893165199) (lf 13893165199)) (node (lf 14020102025499227619388) (lf 8707601881097975398432) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10805780631) (lf 1026927930309902400) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759956) (lf 9298194936729743179822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255135771) (lf 5903597691702104670220) (lf 8255135771) (lf 8255135771)) (node (lf 3326235) (lf 8707755012281399296048) (lf 3326235) (lf 3326235))) (node (node (lf 105014166282395) (lf 125354795368476) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472891) (lf 806241099718197260) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547845) (lf 999876091680899084) (lf 16443547845) (lf 16443547845)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 15033524320) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 136354475212896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 846775148047990832) (lf 1630279) (lf 1630279)) (node (lf 8389566549) (lf 882786899415564308) (lf 8389566549) (lf 8389566549))) (node (node (lf 46731190542357) (lf 107214464712756) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015240155279) (lf 9297996775047603634216) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 999877191729397774) (lf 14430150867) (lf 14430150867)) (node (lf 1148555360443547838) (lf 108862389141536) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10404368998033204142098) (lf 1008922877850550356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1368215) (lf 1144046259633373248) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 7305604284502109274124) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408169) (lf 129754989428796) (lf 3408169) (lf 3408169))) (node (node (lf 8191210140627843104918) (lf 138549069316126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697964) (lf 806229005224329230) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023721) (lf 8707583856803861233678) (lf 15504023721) (lf 15504023721)) (lf 3211615))) (node (node (node (lf 13355835527) (lf 107212584845336) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 7895918118056491204636) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679555) (lf 1112503470323793988) (lf 1679555) (lf 1679555)) (node (lf 1040503) (lf 7674566195271317061658) (lf 1040503) (lf 1040503))) (node (node (lf 99516071190661) (lf 107214061240366) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849705) (lf 1135009372222488634) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098995421161226388) (lf 891800696276959264) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 8191147092427720228900) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 1117015865977405536) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 98415687041036) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 7305649320498383061004) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 8191291226307494019142) (lf 3522869) (lf 3522869))) (node (node (lf 10625756967207516225560) (lf 15302230116) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 806232304161914900) (lf 12953575583) (lf 12953575583)) (node (lf 24428519524) (lf 8707655914397899292686) (lf 24428519524) (lf 24428519524)) (lf 3342701)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 811043) (lf 16107601972) (lf 811043) (lf 811043)) (node (lf 106115691323553) (lf 12013748250) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177937) (lf 999877191192526862) (lf 16175177937) (lf 16175177937))) (node (node (lf 774704907278172292) (lf 1135014318951071772) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 163831125229602) (lf 8265105201110486532124) (lf 163831125229602) (lf 163831125229602)) (node (lf 663631) (lf 13959618640) (lf 663631) (lf 663631)) (node (lf 17114833147) (lf 8707800036183045177370) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671546503) (lf 954870335869190202) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 6862999539014284247086) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 13288669254) (lf 16711852185) (lf 16711852185)) (node (lf 3195157) (lf 8707863092075386617892) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413179532) (lf 123155503644696) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723839311931) (lf 1114231) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162274341) (lf 108861046964236) (lf 59930162274341) (lf 59930162274341)) (lf 3178821))) (node (node (node (lf 1089541) (lf 13087604776) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 16643981384) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 846775147242684452) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 8707601874500905631764) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 107213658587176) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 1080959578684112926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513262256791076936) (lf 129750962987116) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1139548161054703804) (lf 96767761055776) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268876937) (lf 1135014321366990912) (lf 10268876937) (lf 10268876937)) (node (lf 93696104730989123072213014) (lf 9150449850652492824628) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 7305550241306580729868) (lf 14967070875) (lf 14967070875)) (node (lf 3440927) (lf 129754184122416) (lf 3440927) (lf 3440927))) (node (node (lf 105014166282383) (lf 139648446742556) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021037) (lf 891811141905858572) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497435301) (lf 7305577264003856629774) (lf 130307497435301) (lf 130307497435301)) (lf 3260753))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (node (lf 6912548903) (lf 16107995236) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 11811577904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852433461) (lf 891794098670321684) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980732527781374738436) (lf 116561320181844) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104465417232526) (lf 9298167911833444024360) (lf 104465417232526) (lf 104465417232526)) (node (lf 8043744303020015894674) (lf 891794099207192596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70927023841345) (lf 114359947362336) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 102815008792731) (lf 1117009268907638868) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 139654083887176) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 6051252709085342334988) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162411) (lf 8191246189211708604484) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 11274879016) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 846775145766289422) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16712081637) (lf 7231862345302922264590) (lf 16712081637) (lf 16712081637)) (lf 3514795))) (node (node (node (lf 92919001325701) (lf 131954482806808) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766217) (lf 9371657643955939688476) (lf 11342766217) (lf 11342766217)) (node (lf 1695939) (lf 1112511166905303108) (lf 1695939) (lf 1695939)) (node (lf 2089207) (lf 7674584209669826576410) (lf 2089207) (lf 2089207))) (node (node (lf 6641530511650192507012) (lf 1116999921649516590) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 1135012670757371968) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248573974) (lf 882795696045457444) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326211) (lf 7674728330355460833316) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 131956697751652) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 87970057445408) (lf 16711688377) (lf 16711688377)) (node (lf 15101321425) (lf 738667313292935180) (lf 15101321425) (lf 15101321425)) (node (lf 3473719) (lf 129755660517446) (lf 3473719) (lf 3473719))) (node (node (lf 123705863954589) (lf 16912842876) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 1112497969544347668) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091621) (lf 7305793436785970806798) (lf 139104396091621) (lf 139104396091621)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 806234503990509600) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506990543024) (lf 7674539170375017906196) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7527046286980775231620) (lf 878300893987373086) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 9298167905236374257692) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302181903) (lf 1062963873282097232) (lf 5302181903) (lf 5302181903)) (node (lf 17114816747) (lf 10335813658) (lf 17114816747) (lf 17114816747))) (node (node (lf 18143619768341) (lf 1035935129162006586) (lf 18143619768341) (lf 18143619768341)) (node (lf 93091568007182266614972436) (lf 7084387489496965791790) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136353804877976) (lf 13959757904) (lf 136353804877976) (lf 136353804877976)) (node (lf 3408153) (lf 103365904662576) (lf 3408153) (lf 3408153))) (node (node (lf 18144022421519) (lf 11544002588) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311925) (lf 12013600896) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604253569890156580) (lf 114358605185036) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 11678081070) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 16107864148) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953868501719538221060) (lf 1112497970618089508) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1728691) (lf 96766955749396) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1026927928699289640) (lf 10403094675) (lf 10403094675)) (node (lf 26941189316623) (lf 6641611585233067819048) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898670284) (lf 9396355084) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 139104597409980) (lf 7305757417884556427296) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 12416393353) (lf 123158389325896) (lf 12416393353) (lf 12416393353)) (node (lf 1515671) (lf 1135039059573309492) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 639588121490604044) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 107764756545596) (lf 3326241) (lf 3326241))) (node (node (lf 122606218076311) (lf 98966650126366) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 9395658764) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913024071) (lf 84671925010446) (lf 6913024071) (lf 6913024071)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (node (lf 11745419427) (lf 16913399932) (lf 11745419427) (lf 11745419427)) (node (lf 963883583311200390) (lf 999897535378866224) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712114357) (lf 936830094944108564) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840616371656237060) (lf 126456924831846) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416622121) (lf 1144009974407479342) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287650685304900) (lf 846761401468289050) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 70926889590881) (lf 129753110380576) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8043618171440365453450) (lf 1026938375871692886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543145) (lf 1117024664016584800) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194702) (lf 7305631306099873546252) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326251) (lf 8191291225207982391364) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293663) (lf 11678351406) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 936847138313863182) (lf 8523358271) (lf 8523358271)) (node (lf 1117024664420122792) (lf 8191093037137563779086) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3359079))) (node (node (node (lf 756688309476966532) (lf 878288799225069596) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168319113) (lf 1008900885000749084) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 13288128563) (lf 1925315) (lf 1925315)) (node (lf 1693423836756623476) (lf 7305703371390492999706) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 7822230220957683957892) (lf 107214463893556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961229026328744) (lf 963886880033259604) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14967038151) (lf 891809492369981488) (lf 14967038151) (lf 14967038151)) (node (lf 3195149) (lf 882795695508586532) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638235) (lf 131956831969382) (lf 103914654638235) (lf 103914654638235)) (node (lf 4094124059) (lf 103366106611772) (lf 4094124059) (lf 4094124059)) (node (lf 123709957996704) (lf 96766418878476) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391803) (lf 122059750096976) (lf 3391803) (lf 3391803))) (node (node (lf 106113677893785) (lf 117659421818926) (lf 106113677893785) (lf 106113677893785)) (node (lf 9371810785588751483038) (lf 12013699092) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9298240007368016167116) (lf 882783600880680974) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 55528088969221) (lf 12885491776) (lf 55528088969221) (lf 55528088969221)) (node (lf 869299194305052832) (lf 936836688792412192) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2056437) (lf 7674566191972782178324) (lf 2056437) (lf 2056437))) (node (node (lf 1216014783430647814) (lf 1026927928028200990) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 130304812884133) (lf 1135039057962696732) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448519) (lf 15839158380) (lf 14027448519) (lf 14027448519)) (node (lf 9372081034554964132026) (lf 7305649331493499338784) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1261038683667218452) (lf 107215269199936) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 134702859460773) (lf 1080969475362652206) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087635) (lf 1114240) (lf 6376087635) (lf 6376087635)) (node (lf 3162395) (lf 8191237171017337569328) (lf 3162395) (lf 3162395))) (node (node (lf 86441664369572614550798358) (lf 105563585773596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11658900736126696767516) (lf 720652909616037900) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 125909316706469) (lf 122055186694156) (lf 125909316706469) (lf 125909316706469)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 138552827412566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954875284410613892) (lf 1112503468176310308) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121131109) (lf 103364025614356) (lf 8121131109) (lf 8121131109))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 385039) (lf 6862999535715749363752) (lf 385039) (lf 385039)) (node (lf 131956429430990) (lf 882783601417551886) (lf 131956429430990) (lf 131956429430990)) (node (lf 70927023595583) (lf 107762877497376) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 50031738724379) (lf 136352529055816) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466519) (lf 9298167921729048674362) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 81373255860236) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260709) (lf 8707755018878469062716) (lf 3260709) (lf 3260709))) (node (node (lf 122606218043535) (lf 123155906297886) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 999876089398845452) (lf 139100905971885) (lf 139100905971885)) (node (lf 15503777959) (lf 7231844330904412749838) (lf 15503777959) (lf 15503777959)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 107213927677976) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 12617932860) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547861) (lf 8707863083279293595668) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525670547) (lf 878300895061114926) (lf 117108525670547) (lf 117108525670547)) (node (lf 167130062790696) (lf 1135006073687605300) (lf 167130062790696) (lf 167130062790696)) (node (lf 14295916693) (lf 738678308946083872) (lf 14295916693) (lf 14295916693)) (node (lf 14167680482238421270592) (lf 7231916400593078714404) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 18143888236557) (lf 1144031966183538774) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 9372081019704308629600) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918370892693662) (lf 8707583855704349605900) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326257) (lf 13154385988) (lf 3326257) (lf 3326257))) (node (node (lf 10625612834976808796184) (lf 1409096) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 16577052686) (lf 4228243487) (lf 4228243487)) (node (lf 136355549839528) (lf 7305703364793423233038) (lf 136355549839528) (lf 136355549839528)) (lf 3178861))) (node (node (node (lf 1171595) (lf 85771235688476) (lf 1171595) (lf 1171595)) (node (lf 12416589993) (lf 8264979100320919928860) (lf 12416589993) (lf 12416589993)) (node (lf 15906513101) (lf 999907975236206643) (lf 15906513101) (lf 15906513101)) (node (lf 2040053) (lf 103364428267546) (lf 2040053) (lf 2040053))) (node (node (lf 1677910023) (lf 1026927929504596020) (lf 1677910023) (lf 1677910023)) (node (lf 434227) (lf 1117015864433901664) (lf 434227) (lf 434227)) (node (lf 15101255893) (lf 891816089439748156) (lf 15101255893) (lf 15101255893)) (node (lf 3326221) (lf 8707755005684329529380) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 136355549569144) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001528610971) (lf 108863664750662) (lf 138001528610971) (lf 138001528610971)) (node (lf 15772442787) (lf 7305757406889440149516) (lf 15772442787) (lf 15772442787)) (node (lf 3195197) (lf 999913475076243536) (lf 3195197) (lf 3195197))) (node (node (lf 1008894837821505688) (lf 16107552814) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862567457) (lf 806234503587856410) (lf 70922862567457) (lf 70922862567457)) (node (lf 9298226494919463764140) (lf 891790800135438350) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539315))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 12080185396) (lf 2617548835) (lf 2617548835)) (node (lf 96718788228421268288241696) (lf 891811142845382682) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 201219084435502) (lf 129751902421006) (lf 201219084435502) (lf 201219084435502))) (node (node (lf 17985404941) (lf 1026927927893983260) (lf 17985404941) (lf 17985404941)) (node (lf 19998818338) (lf 8265096193911231774748) (lf 19998818338) (lf 19998818338)) (node (lf 1695823) (lf 108863664685126) (lf 1695823) (lf 1695823)) (node (lf 8389615675) (lf 8707755000186771390490) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 1144021519816441908) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 1135043457082949752) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 1062957273326649412) (lf 16711868569) (lf 16711868569)) (node (lf 3293455) (lf 122056797306916) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 1144052856904466556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126004372998078618) (lf 135803645788240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 55531981545509) (lf 8707745985290935238668) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 1062971566440939614) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (node (lf 10773348927599102173188) (lf 15033172040) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 581699) (lf 1062947929088426016) (lf 581699) (lf 581699)) (node (lf 2023635) (lf 7674584206371291693076) (lf 2023635) (lf 2023635))) (node (node (lf 927837190347636870) (lf 878297596123529256) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1062946280693858444) (lf 954857689606422558) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972559) (lf 1062971569863491678) (lf 14966972559) (lf 14966972559)) (node (lf 139105067180221) (lf 738678308409212960) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893321) (lf 1035935129564659776) (lf 10268893321) (lf 10268893321)) (node (lf 9002839869819446395028) (lf 1144046258425413678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844703002650) (lf 6051171644292049518604) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490077) (lf 114361021104176) (lf 3490077) (lf 3490077))) (node (node (lf 122606352326811) (lf 16107405340) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665325) (lf 882803942651101196) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443547813) (lf 1062926486464200716) (lf 16443547813) (lf 16443547813)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855876) (lf 138553498501216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 882803945067020336) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389566517) (lf 108861583835156) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 107214867365946) (lf 46732801155093) (lf 46732801155093)) (node (lf 855780697969049742) (lf 9150449844055423057960) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698586323) (lf 1062927586512699406) (lf 14698586323) (lf 14698586323)) (node (lf 140204243140798) (lf 8191246169420499304480) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10404369013426501156891) (lf 1026937276360065108) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023591) (lf 9372062987713613070400) (lf 2023591) (lf 2023591)) (node (lf 69825364353055) (lf 7674539165976971395084) (lf 69825364353055) (lf 69825364353055)) (node (lf 3424553) (lf 12617515068) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627843104910) (lf 139648580960286) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697948) (lf 806232303759261710) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16712081639) (lf 720654014295048206) (lf 16712081639) (lf 16712081639)) (lf 3277151))) (node (node (node (lf 13355901063) (lf 954870333587488792) (lf 13355901063) (lf 13355901063)) (node (lf 11342766245) (lf 8264852999531353325596) (lf 11342766245) (lf 11342766245)) (node (lf 1794253) (lf 13154803780) (lf 1794253) (lf 1794253)) (node (lf 974951) (lf 87971265249306) (lf 974951) (lf 974951))) (node (node (lf 117108257235077) (lf 1008913530592428078) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607919) (lf 1008911881190768704) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 10738532384) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 7231970443788607258660) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 1135030264486920288) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 98415821258766) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329633) (lf 7674584201973245181964) (lf 70925010329633) (lf 70925010329633)) (node (lf 3359031) (lf 8707800060372300988486) (lf 3359031) (lf 3359031))) (node (node (lf 10625756967207516209176) (lf 15436447846) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 806241100255068180) (lf 17114341567) (lf 17114341567)) (node (lf 24428642413) (lf 7231970431693979353102) (lf 24428642413) (lf 24428642413)) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 138550545711156) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 16577151002) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175177905) (lf 1062927585975828494) (lf 16175177905) (lf 16175177905))) (node (node (lf 918820095354028164) (lf 1144021518205829148) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103915728511141) (lf 9371909845535072895004) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465167) (lf 16577593424) (lf 5436465167) (lf 5436465167)) (node (lf 16980599019) (lf 936833393478991898) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429708439) (lf 963877535123947578) (lf 14429708439) (lf 14429708439)) (node (lf 33538661720085) (lf 7084360467899201519662) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950489) (lf 999907978054975558) (lf 16711950489) (lf 16711950489)) (node (lf 3227925) (lf 999889285820432420) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 16107372568) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 2023560) (lf 33539064504349) (lf 33539064504349)) (node (lf 64328208785445) (lf 8191246158425383026700) (lf 64328208785445) (lf 64328208785445)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 1409163) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 16912449608) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 882803944261713956) (lf 1859779) (lf 1859779)) (node (lf 2056371) (lf 7231916391796985692180) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 954870334661230632) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 131951999123486) (lf 1433647) (lf 1433647)) (node (lf 184723389923400) (lf 882782501905924108) (lf 184723389923400) (lf 184723389923400)) (node (lf 139105000128700) (lf 8191147090228696973344) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 101715631349897) (lf 1144021520621748288) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515699) (lf 9298023803242437673012) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 78074720927756) (lf 14698569883) (lf 14698569883)) (node (lf 3490079) (lf 11812208688) (lf 3490079) (lf 3490079))) (node (node (lf 122606352326799) (lf 92369580261406) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 891789700019830796) (lf 106115557138605) (lf 106115557138605)) (node (lf 134705543946405) (lf 81373390077966) (lf 134705543946405) (lf 134705543946405)) (lf 3293521))) (node (node (node (lf 7231862348606289805445) (lf 1966219) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6912598055) (lf 139653278580836) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 12013928496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980582645) (lf 114359142055956) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980840616371656237074) (lf 117660831809622) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 855780697969049742) (lf 810743601981456430) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 9933226004) (lf 1744981) (lf 1744981)) (node (lf 70927023808609) (lf 8191291205416773091360) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6862900449933387776138) (lf 1135023667417153620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639465) (lf 1144050653250650184) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 6493974566855176880140) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195179) (lf 8707755023276515573828) (lf 3195179) (lf 3195179))) (node (node (lf 35736342749213) (lf 117659019165736) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 882803942785318926) (lf 4362592315) (lf 4362592315)) (node (lf 16175112361) (lf 7305649321597894688782) (lf 16175112361) (lf 16175112361)) (lf 3375461))) (node (node (node (lf 756688309476966532) (lf 1116999920173121560) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716705222821) (lf 810742501396086812) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 1062957276212330564) (lf 1794255) (lf 1794255)) (node (lf 2023655) (lf 90170288537626) (lf 2023655) (lf 2023655))) (node (node (lf 7822122132367603810436) (lf 1135014320159031342) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607913) (lf 1144019870012129344) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038163) (lf 891802895300214820) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 107763145932836) (lf 3547567) (lf 3547567))) (node (node (lf 10478020867438799962132) (lf 1117018065000661092) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12416524441) (lf 98417029218336) (lf 12416524441) (lf 12416524441)) (node (lf 15101321377) (lf 7231916387398939181068) (lf 15101321377) (lf 15101321377)) (node (lf 3506487) (lf 13288603718) (lf 3506487) (lf 3506487))) (node (node (lf 106113677910169) (lf 17047060606) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 936830091722645524) (lf 12819226783) (lf 12819226783)) (node (lf 132507057823917) (lf 7674728318260832927758) (lf 132507057823917) (lf 132507057823917)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 16107651130) (lf 55528088969251) (lf 55528088969251)) (node (lf 7121298999747529801888) (lf 882803943993278496) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1007699) (lf 84672327663636) (lf 1007699) (lf 1007699))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 9371954881531346681884) (lf 130304812916909) (lf 130304812916909)) (node (lf 778319) (lf 1112518864292118608) (lf 778319) (lf 778319)) (node (lf 17114816731) (lf 8707863086577828479002) (lf 17114816731) (lf 17114816731))) (node (node (lf 31338296188949) (lf 131954483085370) (lf 31338296188949) (lf 31338296188949)) (node (lf 103916265447589) (lf 9150422825756193669166) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354475983000) (lf 114358337142864) (lf 136354475983000) (lf 136354475983000)) (node (lf 3424537) (lf 7305793455477668479024) (lf 3424537) (lf 3424537))) (node (node (lf 52229017165839) (lf 95667980976156) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311901) (lf 806222408020246540) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676963) (lf 8191291194421656813580) (lf 15906676963) (lf 15906676963)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 13087653934) (lf 4630683653) (lf 4630683653)) (node (lf 125906229469349) (lf 123159664394326) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 936838887815667748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224480056518695862450) (lf 8707655917696434176020) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 1035935127954047016) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 7084333443002902364200) (lf 3288719399) (lf 3288719399)) (node (lf 123159329751244) (lf 76974941798412) (lf 123159329751244) (lf 123159329751244)) (node (lf 2089087) (lf 103364830920736) (lf 2089087) (lf 2089087))) (node (node (lf 6789122479188201341064) (lf 125357412614216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023609) (lf 1080969476167958586) (lf 2023609) (lf 2023609)) (node (lf 69825498701915) (lf 6051198665889813790732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178789) (lf 7674737350748855124028) (lf 3178789) (lf 3178789))) (node (node (lf 105014032031887) (lf 102265185058846) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 12013633548) (lf 139101174472877) (lf 139101174472877)) (node (lf 6912794663) (lf 8707556835206096961550) (lf 6912794663) (lf 6912794663)) (lf 3490133))) (node (node (node (lf 4764852231) (lf 17047249022) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 17047617662) (lf 11745419399) (lf 11745419399)) (node (lf 1035941177349128326) (lf 1062947930162167856) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980549861) (lf 122055723565076) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657363) (lf 16107724972) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369129474381430824) (lf 837768498280611892) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1531287650685304852) (lf 891797397742075930) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 70926889590849) (lf 10738466848) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8043618172539877081226) (lf 131955758227542) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543129) (lf 1135039062526099552) (lf 4362543129) (lf 4362543129)) (node (lf 8265145767599913156766) (lf 7674566187574735667212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178801) (lf 936856483223175236) (lf 3178801) (lf 3178801))) (node (node (lf 35736342732825) (lf 12081004596) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341807) (lf 9529876494) (lf 4228341807) (lf 4228341807)) (node (lf 131956832239784) (lf 8707601871202370748430) (lf 131956832239784) (lf 131956832239784)) (lf 3408231))) (node (node (node (lf 92369178402950) (lf 107213927710748) (lf 92369178402950) (lf 92369178402950)) (node (lf 12416524453) (lf 1135001674567352348) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 13289021510) (lf 1925339) (lf 1925339)) (node (lf 13872528070710259515448) (lf 7674638252865355120666) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7822230220957885309060) (lf 954870335466537012) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564880044) (lf 1117009267364134996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967038103) (lf 11812274224) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 7674737337554715590692) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 1117019164512288870) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 107764153122884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913040483) (lf 8191147079233580695564) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 129756331606096) (lf 3440955) (lf 3440955))) (node (node (lf 123708011454621) (lf 123156980039726) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 1062947928283119636) (lf 1581121) (lf 1581121)) (node (lf 9298240007368016167084) (lf 108861181181966) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 10773132748219717271556) (lf 16107700288) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 869299194036617376) (lf 936836691409895456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2007251) (lf 87970862596116) (lf 2007251) (lf 2007251))) (node (node (lf 1216014783430770703) (lf 131954482855966) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 130303739076749) (lf 9298275991627431346204) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 15838666860) (lf 14966989007) (lf 14966989007)) (node (lf 2072701) (lf 7674584212968361459744) (lf 2072701) (lf 2072701))) (node (node (lf 1261038684137005078) (lf 954870336271843392) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 134702859460757) (lf 9298023799943902789678) (lf 134702859460757) (lf 134702859460757)) (node (lf 8255168603) (lf 1062971566977810526) (lf 8255168603) (lf 8255168603)) (node (lf 3195163) (lf 8707746005082144538672) (lf 3195163) (lf 3195163))) (node (node (lf 86441664369572614550765582) (lf 10469572636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557187765) (lf 806232303625043980) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 1597512) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 139652339056726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878448541828) (lf 12013830180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121131093) (lf 7305793440084505690132) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220629) (lf 1144021519011135528) (lf 1220629) (lf 1220629)) (node (lf 3154436111) (lf 7084360464600666636328) (lf 3154436111) (lf 3154436111)) (node (lf 131956429430988) (lf 891790800672309262) (lf 131956429430988) (lf 131956429430988)) (node (lf 115457138711704186634616894) (lf 8707745996286051516448) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738740763) (lf 138551552344136) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564839) (lf 9371981922920320254016) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 8707529812508821061644) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309861) (lf 891816088902877244) (lf 3309861) (lf 3309861))) (node (node (lf 122608365592719) (lf 125354929586206) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 999897532962947084) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108012517094375590) (lf 7305631307199385174030) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 878297595049787416) (lf 13355786375) (lf 13355786375)) (node (lf 10920724719606218145828) (lf 810742501127651352) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 745551) (lf 16577429564) (lf 745551) (lf 745551)) (node (lf 16443547829) (lf 1062930884510711828) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657349) (lf 878304193596047406) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 864793394579767354) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 792721504474628128) (lf 16443416773) (lf 16443416773)) (node (lf 14167680482238152835136) (lf 7305703376888051138596) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 33537319477275) (lf 1026943873429831776) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639513) (lf 1135043461646352504) (lf 8120639513) (lf 8120639513)) (node (lf 9371950412022486253726) (lf 720652914783420428) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3375413) (lf 8707863109667572662340) (lf 3375413) (lf 3375413))) (node (node (lf 10625756950164884652056) (lf 14228488276) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341855) (lf 999897533097164814) (lf 8523341855) (lf 8523341855)) (node (lf 15906726115) (lf 7674638246268285353998) (lf 15906726115) (lf 15906726115)) (lf 3195245))) (node (node (node (lf 1269899) (lf 107212853280796) (lf 1269899) (lf 1269899)) (node (lf 11879653513) (lf 8412553052910864777244) (lf 11879653513) (lf 11879653513)) (node (lf 14027432077) (lf 999907980940656710) (lf 14027432077) (lf 14027432077)) (node (lf 2039993) (lf 107762474844186) (lf 2039993) (lf 2039993))) (node (node (lf 5838675991) (lf 1035935128759353396) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 1144037462198173792) (lf 483379) (lf 483379)) (node (lf 16711868629) (lf 12617580604) (lf 16711868629) (lf 16711868629)) (node (lf 3162383) (lf 114360215797796) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638229) (lf 138554572824700) (lf 103914654638229) (lf 103914654638229)) (node (lf 855787295844221082) (lf 108860778930246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8634112179769926238370) (lf 103363488743436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309885) (lf 1062963869859545168) (lf 3309885) (lf 3309885))) (node (node (lf 8265006124671624773784) (lf 136351119769646) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862534689) (lf 806241100657721370) (lf 70922862534689) (lf 70922862534689)) (node (lf 9298240007367613317292) (lf 114358739402766) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p28580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c83a81691c253b0e0af81631c35362e761815f1d05355669d81590eb601f424684871ec611fc0528013011d34ee69d8eb505a63cfc20e84011a8b1ac45114d3b8eb612342438d3b031e06fc0dc8d4507f235547438e830bce11fc3ef880f0e62078c2b084b69aab0fe41698b5f06ea10745084d459a76063c22f907f20e641d269dc75b1a760fe403e848d090e35146aa85e719063d9c743847f0a5a0294054801d0042055c23c83e90d360e026aac07d015242543ef4d4580fa121c05482af05b61d64407877d213134ee03e848720fe1f7c054880f055e1d6416d8aff87f63b2a3adc75b1e7201f457f81b91a8a398c0b28d5495ff05646c58d551a8a05a42968aff1a75362e0b58ec48eb71d6c79e90691af91d6e03e848d20ce0fe43ad8d8b1b22179c3ef880f0eb20b6c157909d19611d6e83383f900fa123404386fb0f921f8c3ad85e705b63d9c1578d11213b01647c6509b85b60abc0558059196241a4688509986ea0e72833d07f20ce355237ec7810df91cce3f68732a12f41cc2f35095901e0abc849c75905b542463a6880d0ead35160b5815f1a8941ce83987dca11f0abc846c3750511421e03d9086a11710a424180470b5210fa844c07d210d41f603e848720fa421e02c80a4a10b05ac0435083816a14b40a850818bce3dc283fc5e71d9141f63ef85e71a2141ee82e87aea0f319c4336855ea0ef0c34121446b88d6118c0525075835e06e473147218fda1c82839c80d0e3a0dd40a35071808201d2837c259059141b68308084a0d7138407750698bce419e7c98086a0cb1194235906386160c2401550619f26179a82fc11303b601d412e82dca0bb1f243ad5029806640a282dc02f02ce020a82cc1a9035a0d2a82bc02f011241567c985e4a0a71f243f15051890602522aec04d088115662ae846f0ab11e1e23884770aad1b1633683ed0f0d0dfe33686c486470c1c1d3832506460dfc024822b016a00aa827c0410881413618280e106ca0c92822c30720891e963d28460a0971e3c3d450498066021425690478dfa1e043d8504587d60dfa40dc36d07ce1062400c8011035410e3809041901e1f7a81fc5d30a2d40f6282855ea07709e411e437785fe04ec1bb503985fe0dda81bc81d103540d6290819b028940ce0fb841ca06302bc0a2502f903202123c7c80f0f1d40b63798082a05705147cc86f2a053020c21a88198dfa1e043ca47898f121e2c40c5027825a01c23b9c81d0ee519ee331867a9c23386469c815d1c21165e2cb86368feb1fd41895025826201c2802c2fd0c824012811c4f50aad408609881fea00b198c1a99004a03f04ac076501d8c5a1aba80dc36907ce406617784188ecb196c19346ef8dde1d92189c2fd0625405e33690168f6b20543da50178d1a1b0280acd551aa611746ab5013860a0ecc1b0865b0649200640e8800a0170d74331900a8e931fcc3a44387860e1a641c350118be21ac2807c13b1c2d2016403880496c319b45b0500d8cae1aba194c3050651402e131867920131d243f98808a00f166c12050058cf20c440e3c7611005070e0e18341038d400e0ef90018dea203c3984fff8cb61aba7fec3e7083d3fee66c8cb502c2333a38bc8070e2d1f663f987d88feb1c5408d46f18de21fd430c4ff98f721c4a38ac7150ec320543b047878d321b123b3c6f10ece0cb23a3c787100e1d1a3eac81d0fa93e9e1968fa70e253fde2018717100e1e1a1a2c34505a13fd6317834a8e330d6c131811f0e921fcc38c46c38cda1b0a7f9c65f064d1e0e3c184029fe304c403a4fef8cda0fc43634fed82ba387a7f5c61309713fa6183866d0d3218da7f3c30506450c9e18283269fcb1a343554fe3825a01d27f0c2a7075e090a7efc4471a013f763ea881d0e851ee640e87b896c31a3436142cd996632bc22e8cb085970b2c19f82cc8e23083c12d46b58fda1c42190c30506411ac635a861d0d610e16183869307092d7e183837e88430cb47d38782883b1084198841c96832d045af86cd16c12bfe05a815095cf2b9c3688afe9fb70f9c3624fd982fa3f5a071c0e31faf01ec021808e9fab13d422a4fd380f60a7c242804501213f463f087918ffe1e427e7c33f083113b633484ec9f17011c7c544578856115a7e6c07b008e120c048436f86d20dbc1004fcb85220242053c07d014d3f260188fc7810a0b647e2c6f5101e1d62129c07d014a029c0398071021e0fbc1b782529f2301ec7c84fc3901a1d32373c0850dee1b9c3c884369f830d8420d4fbf884a163421b4fbd884a163401c84368dd71bac3a94fbb8c2212ea7dcc039084a10dc11287930e7f1f2439f4fb787de0d2a3a7c80f0e9d3ed615d809c9f2b3e543a74fb38c1a17e27d8c2b3050d3ebe00f80171f5b09fc0394fab902a1fda3cbc80d0f2d3ea6196875f1f4f20743b34fa587c60b427d1c27100e53e863a6880d0de53e7e02b809c9f3b09e403940df87e61a3406f4f9b8de61bfe40686fe8247048c1a54f99901a1c727cbc71f1f2b203c3804f938fc61f2437d4f9188fe02427c7c6f70e771ffc39d4f8d8942029a25fc46908e212da25ec4bd08c612fa06fc66d0aa21b1206bc0d701be00aa129c66f04a60d2a1c1c3ed0d320e0a7c5c483087d3e26336826b84b216fa118c27d04d60d2a114c229046200aa33ac6630ce92c0633186671601) (ReplayFast.packedGroup 6 0xac47cf425380b2094a373c0330dcd1fee017902a8ff3109485647f782c23fb23f9c4a31fa91f3603d8fca8b73199c2dc4435884a10d221cc425087110de212843689d319a427446778cc619da33cc6630cf113ae33484ea8d7f199435f444f884e113a224c42708911136213844c86230bf4188431585fa0c52225c42708951e2e1838ac48f03129c83f474b8f161d2a38dc78b0e351da640387688ddb1e0437647558f021d523a0c7810e811c963c087248e131e04384479d901e1e72008c80f00211ce640787388a4f1f3429347bf8f9a1efa3dbc7cd0f6d1c9e3e687268fa71fcc3e947e7902a1fda3e8c81510251f2640a87d08eeb20543ba4729903a1ca23e1c7c910451dfe3e4877e8dcb1ffc372479b8ffe1e6a3b6c80d0ed91b8640686e08f8320343f347a3901a1f0a30cc7fd0c311e863fd86188f3f1fe430c45278f82149a230c7a108c11e763cf84608edf1e8c230476d8f3a1182196c76f06591dae3b6832c8ed31dac19646e38ed20cb2008c6e300211bb637680108dd31ba400846e58dca0042370c6e1002142f60b9808f08ce05427cfc4951f3d413e214904ea0a301ec828455d885215727edc66d1fb5054e03f8152829f01fc0a7415580fe05520abc07f02ad116e215845a88a710ac22940a380fa028a055c07d01551b0633686c082a301fc0a844cd885a1332049c07b0125025603d8094811b01ec046443d885210f2363c66d0d8d02f618580bc864b0c14192426b8cde09aa2dfc66f0b7d1166215845888ab10ac22a457f885e15fa21dc4290875110e2148442888310a4220443f885210fa109c3090425029603e80a49f1b01f47c6409180f60242047c07b011d13ee33884fa9f17128484447ed88523e2a3f5c60b0a921f1e3f587ed0f8d40ae0b080af2056022285dc05f217304a401e8070a16f1bd438050238946408a85ac2c306951fbe3e487eea16716642d28636a1631ae430546f5901e1bd2857c049048142b6019858d0dcd1bd637a8084a153016c85450ab8b66175a854c05d06953f467e885e4a14f117401984af214b1ea484a8082a147158c2584fab826201e613f807780ee004c03c4277865a18647d58768848f09dc1a5423f848e005c11f50a18cae1aca732c1b30695151e24985469aaf0a041a54d479aae05ac6a34d579aae05947324771865a1e2c3b8471f901e1c7a84fc8050ce942762ee85db0af216fa84dc03f04f2091a84cc42908f610f283fc07d0a5a06e483f50979afe3adc0ae8e7ca12b203c37a4c5f98ba317c1a5508f8ada12d2846c429009a10fa841cdaf02c636d2840c07f21050e0e1838382a0ff054400e80a4a0fb36740b28e909f8b1a5c1bf4e4d9f8a0b723a6ce4d0e9941d6079818aa0e7016401e806ea0630f9481881c8a0d341a40b5815f1a9141a66ac81651ccd419e3508a22a0630cd420b4f658d423b5a79fc33305913cf61fc82da9e7716a41214f37826208023aec7810eb93b0e26286369d6b044c06547f78fee1862744c149001a0a2a1cec49307393a0e00f82408e5f1f343974d4782be351a3efc5810bc90e761ce8f388efb1f7c40787a88e1b203c386439d8efa0e72387c7ff0e1d39ee05781489c9b20343c647bd900e1ef271dc25105910e0618383809b7f01640534d8b80b200ec03948218f621cd63c087348efb3dbc3508f6c815301f4054475b871a0a2236ec429008210fa2a3c48d092e3d921cecf3910421b746c585471bee11fc35889ed00f60b4c1528045011e05640b9875b0bce3a1c7b9877d07f60e723adc7df101e1d6415882db07f61d6c7444d8b891a3d8a69dc02708f12bfe15889d495c72d7c5714ac58d260e02560c42f0c6d2086410854715820fe471d4ac1856237da410c5471b7e41fc3ef880f0eb22bfc3f1c2b105b51df61588dfa8eb73dcc846871d0bcd1d4e407877c8e632b141c58ac0873b0dd4846839d0e9a20343bd471d9f861f722a3cf390dba01f424682d31cf6123436e85470e62063c0d1875308fe3f643f185e71d0e392c3ad871d101a1d5c4108f728fc7151c36e848d0e62063c0d1875308fe3f643ef880f0eb21f8c410c47f00fa0fec16d82af1f1a004c04786b103d6288a3f1c7dd101a1c747268e890eb7117c818475388be3d9c84b8e828e63123436e854700fa121c22f80a50152004c1578f6308fe023c0be81730e62179c7438e4b015e423c3a983750f921c8c0a447318fbe203c3ac82db07f63dba36ec2d305521ac44f6454780fa1234169875b0fc634ec79d8f3d1d6a3cdc23f85e70fbe203c39888210a8e05646c545479e7e10042b386dd0a8e078a69dc7e300fa12341698d3b1cf705647b1847f1b17023c0498045054934ee246875b1b160fe473d818f1ec634ec03e87310eb2078c16d82af1f1a016468785671edd39ee6c583f900fa121c05482af1c770b6c3ac8d3b901e1f7c69d4d8b85a6107476583fb1a891f8e24387e31e7a35f483685e719fa00143ee8059101a029c3a68d55855e0a1a3f1c7e31d8a05ac6c647e38eb6419c1fc8d55031e1f8c84085e71b22021c37a880f0e62078c2b38f728fc71f8c3e486fb010e36326aac07d090e41f44078759213534ee2f38f6c8eb701f424684870eb634ec0ac8d551d6a3cdc23f8fd7011e38ec009815b014a06e473d4d559a7605643ad848d1aaa06e46c5847f1fae)) (q (ReplayFast.packedGroup 6 0x1eb2917d0950f5212ba916c661064d1f2e81b87caa457123c04f522980ae12540505227891e12ba912c037086945de3209176a05f00cc8178434a35b12242574049809203b2373c4250dcd0e7616d839d20ba46b2911c1631e81488616d91a31f3d487e8938f97206948768548074a43712343b65219831e139c2a55217831e155a90ac03b00e1484e02b844ca4230fbc164520f88fe023a04cc2b105b61d643ab874f0dfe0264143520d82ba021a905c47f09714826038807304a24592903c03b0841481625084b6a0c34184044520380ae112a900c52d034e155a8ffc04104a547f682384b0a3f700cc041517d8a4245f2865c03b219636fa3cfc7490f3d10862428420a3f301d42838454a3ef093413051f58b9a09022ffc63d0ce917de2fb84690bfd47ce2968152a3e300ac831825506953ede317862304b23eda347c68f0d2211e28f7c013003e09128f6c2b3051147ae22e84aca3d3190433c51e78d1640e28f2c1f70762106a8f1c065094a029a8f0c05f08aa141403851df87e22d828eec6cd080f0f5420351db88f61b728ecc3bf2099475e063811aa3ab123c25791b70139474e346837ea3a318348e7c47d096947360188084a3971dd43a251c9852202528e3c3f306fd47167cd9174a23f133488f47cd808a1f323b1c7490ec50fae1f58ac4a38706bc10051c188ee17e28dfc133024a0d2a8dec171034e2b128ddc66b0ba946e6139829305f541de25381af0149034683b80d0a36f1c243d851b58eda1e9a86fc0af21bd46ce0c8809aa36346bc3a0c7410fc946be1048222a35b1ebc25751ab8bca3e4e7c98084a353411c04250f3815e43ca87ac1af21e9469e0178084a34b0b6404f91a38dfe1d5a8d0c499032e027a7dfc2b10dfe3f0c403917a8e9b00e43a68fbea33f007403a519d8a5a0722840c1b92101462632f9188a3373fb43b75199a1ee05228cbc5810fd946568639166a2fb1e94392875522f9464e249879ca32342d40dec1bd014945f68be8144a1d7010c24190ea8af715ec12a8212a31f14ac23c44398072163421c518d80ae125404d518b89f211528c4c2391fcd461e84383ef1b7d06fe25381bf210d461615d809ea3070ac4143518184f2090a129c4a500be115c1298454a2ff017c3f9517d801a0a1a8bdc49b1f6945e637f9174a2ef0d4c33b5175857a3e7a8b9c209002145c603287f388561fca8aac0af22a90fb634c83ed0d850fae1f58154a2df129c0dc90868d471f44351442185320242202c421080945b62e082f2a2d741fc7ca8f9ea2d31fbc38350df884e015c0c8801121bd459e2c685e49aaf09b46ab5165826a049c1a550b5814a42d4053516386ca0c928b0c025015a090c18680caa2bf18542ee515d837a06fc1a550b587de42d28adc03f00b23e8a8acc0b502a91a6e23c81550d360e02097c43d087e1664097422d845a00aa8abc5a90ab945560c985210289454e02684670a6214bc2ce84429ccb06dc73247b78f6e1e823ddc4c109d2135c3da87baa2a31204876514f8caa19fc7f3514d902a157a8a5c04b090243aa8a4c01f0485451e3b3874304c545167ca809ea287063c04d4705a27a077c39987049fc700f47f1514180d20d2a89ec499227944fe05780cca27b065c04d513b89de133289cc057092a06440ae913781363e6c0415135857a027a899c033010944c601d808e8dd31bac374512f890a0a7c0228094a25b121414c8092a25716f422c510f8066443a10cc21901a544262409108a25342dc7cf50e7807e439a893c4990336027a892c0ed0cc203ba891c3e3083144860d784a7211120660428819086d447e2f085df0c6d447607680ef0cc23f9a2d5c23d048216ac192510fa21e021288dc74f20ff082483f51198b0210da835c04b20d542be24090aea22f08442dd857ea22b009412050af8b5a423207bd0af064903c607b801501e1444e0d180aaa15b068c856511187d21e2a887c7ff0de5439602090e4a21b0164812480d8df61bcc37586ff1019442e018820901123e847d851098b421b72883c7fd0e02425404351058b421fb2881c2991f99165e2cf85968fa70fc436145938b261f4c3cf47d988c611c42fc476b8fb21daa880c2af05b143fe7d08286a1fb0b141a550fb814a01841a550f989c2110a87bc72108c143d6253855aa1e714843d28725028904be26d84df0c6d048e0978122a1e3168c12050ef8c1e168c2fc50ed808243ae270843c8133002404c50e9808a0a4404650e784f201ba38ec58d041217a438e82868993132405e50e580be01c2871c34b0212043401550e18dfe026a86fc7010135437605090db9f2a0a1a86cc01d00e1435e1048286a1ab017c01550d38a021152868c4f508a5433e15890cf0e020272867c74f05621e74007c00f050d433610486ed0f49432e231808ea19304c403b50c78eda1f72860d0c1050d4316104858d050e430e38e85e4a1831d543d250bf8906011c04750ad82e22b1283fc2bd050d40ae16283808b5f129403282af015516762ce85af0c6d3fb63f786089f9700fc7e54fd58d6e18127e5c27100dd2b1605a81508ff714843fd421984321b823c4c7890d49208e25280650155207604280010139205634c83ed0701204e0cd9035000e026a13dc2bb0c1509a6134827b0695203e25280650149203604e880780120a1a3ffc6ff0ffb) (ReplayFast.packedGroup 6 0x129c0555371862e08fa9b7c46308e217f29b6c65f1fcd43ee82c90faa6d719c4087834aa6d30f140a683cca37719bc8dd536786c23fda9b2c7af095542c624b90b0a6c7128484653618d72295a9afc31b047d437e24a90dea5eb405c97a481d891e20728a2c2bd228947e602f91f8838f0d4c0e3533d8c7a19e28dcc60f237147961b091e4a1df0a4c87752df890a4cf296ac3e525bd484e1ea92d48d17125490943db87b61a2a8f4c47f0125479e1a991e8a2770f6c8f345298a5244ea7e8cfd1086d4b761d992dca4bf011c92f410786ca041a8ecc65b23b1297623885fa94b71fa430547ad8f5a12c2512ca5b144a1b5c52e504ba09612ba07bc0f7047d4d7602f8fa2a097412c21b52ff857a4bfa9adc49d26714d662eb85dd23f216fa180c2ff06020a2a973d2e720fd4d5e08281c89f77127c7dd53558e32087a9a9c40105b54d461f182cea69f46a491e534d84f201da9a5c6e50e054d260968078a5b300fc96c534789c2455a9a2c4830f9941460239050a5cf1bac973534389061b729a0d04b09550de60ba8379034a053a99fc1a70a5a05d40a8533d8542024299dc18322614ce623e861109713e8e01f8fa2a66f173c25c53359f164844946533385763f22998c48f0dfe44d2997c1ad1aad4cb68d484b0a30f01047d646f580661bd2865c0590076023c8658463230d4cae24e8454a6530a947e6532780b6497428b5325a2f600247d8532388ba3ef2403c7a70dfe1ea43a782b1100e3ed2990c15108de029298fc73b0ea14c7624b919a9f7711f47dd531b80a21fca985c48b26154c6628e93178de220443524ac1885a2b028aac15b22a94c562c0926aa27f056c89f5313893a12e2988c2b31f91207e2d4881ea05714c4054902b25f543e602590f8a37b14b48de530d89024c32987c57323a14c362d0843e887712042d0843a887b010421e530b8aca12b2984c4f50a254c1e02180948977127c25d53058ae612f2981c61309791c1608981970e094ace24f92b2a60301647c5903525194bfe0cb9144a5bf07bc92441c7a5be071c8bb52fd890a02528ccc37523314bee05a814ea5f305b467f52f789ee155a97ac6c70d8a0f9c1e452f38d0e1a9284bc1611b3d41a68349096a5e3198407491628cef0d7433b52ef86ba19ea976c3ef05a1427e84f8816a5d7201433b52e9821e072a973c6fb01094b9628680eca5c71dcc3af52e18c8e0c4a96fc64106214b761b092db8cb63f9a0c2c0e103094b661388240a5af1a1c81c52d58d9a1a0c35f52d39f860a22968c6770d4a4b3e3e88802a28b126c8a2907ea557126c9554f8f9f1e0892345c68b0d7d48261b1865f046e0c9a823d047010d1da602980550ed13fde1f2841a88bf02bc06940fd86ce0c92059c0fd01f602cc22f809a82333fdc08c471d857a1c7285ed0370e8521164238845005511ae0d18173217a023c00e846aa06b0fbc9045027807a409a7cbc19b206a3e5c91452cd876a10728d1c09f23460b6a965c5610ab54b2616c835505b54b1e1048fb0828b099c2de8710816702cc07d8144a58b019401552c382ee3f5a960c2b1257f3ed48d182d8a56f011495b52bd85620b6295dc47f1fb14ae6022829b01214ade14d8094a56b15cc25b52b38ae212da958c36506414abe104860925320a1a956c7af0fde1812868c4a321a14aae94e809ca553017c03952a7a2f21e9a952c4a521694a8e8da84aa832b014c0ca809aa54304b403b529f89ca1462741c0131d054a7638387ef0c154a6e369860aa5331d543f85297893a017c22b5295893a12da949c1ad04614a461878a0ea51f1ea4258528d80b23e32945c03b1f214a2682c80a2a50f1c8c942c6eb05154a0e0c0829501194a0605c81a102a149fe1b18320a4fb0604046508182f242023f5c0a5014e063c15787eaa4f7122c25851c188ce470293cc2ff07b21dc293bc24d0b7315dc2dc5275876e1ac2939c48d096134ee03f853106f634ea901c49524054236306847d09713cde2b98f36903f11ec8464721903e1afa230c37508c21dbc39086eb1d1149c624282a1012549be1fc82dca4c311fc3e652418ada49028f0c03b093a4784930526d8076497a935c4b124d31df42f252679b7e461e8c39208a42f00cc21a52038f2e1bfc02b92030136139c90b5265a37e0802931c5a30bed498623f84b6a3af06bc40744d9881e09bc17d432b86a2475a090c64509b10466090832b0231450623f9130a25701a4895406780ce450292fc4830879495e92b8ed90ac63b4292ec49d093e13ea92dc6b90c0949664058678a4af15a42b38f7aa4ab09cc11f525384be49468048678896b184c25a524f87ca492213bc57704ed49360ae91faa49701942528454a4930dac20d4821896220840f25247a0ba1f8a922c6790f92200a69dcd3b02a9490e0099148a483127c25b523f8c26177291ec48d095d00960128242a47715948f55239892a480a91bc009043d48d64cf89a108662692520ca27146610cc52052338c7e19da2cec55101cf0fcc36340db81ce036c01544438b3a110a916ca0d143e0e2c50b4443809a110a5cdc06508ad2b965f3830f18552b7e5cd8bbf03362e5a56ccad915da2b741c58ae495b348b456f839115b148b61c6839515ad1eee29e87ba820f03a49164103820e040c0155231891e0272409cf990dfe126440947ad8e42))) (q (q (ReplayFast.packedGroup 6 0xcc0428b6f0df502c605880af0a4d3b26a02845d1d92344467491e300ca12948b88457091a0abc68f85b324f63fb43d74ec9891a0ab401980851d92129402c84570b662e1e5c386fa9d93501422e8ec9055a00cc04290950f52123425885691ee5502e76294098ad23dbaa03c3610695501615693fb891a4ea2313cd5726d6186c313866b09ca145237ac6f50f511b9e2c086e6a64301647ce44b38ad212ca7cec03f1f394c7633f8516a35b159482451a9a35246b293ec521263946d602291b486330c640784799894a4222235d27d08d51d0624b939c855b1d043cc82ad169a3452837c37523d9335e095817d01d9324e0d78c93192241623cccd95055b1d04156879908ba4c84009803b008a49f483b848d1a3641bc6878cd71fba33ba990c45d221a3434032906f894a203c8f18457035a41ba93ec013002a068c0b993208f331d04156879919ee1d045a682ac8f331e645a693c51a1946d614d927c8f3346d45a68799008a4fb23ccc489084a11aca028d19091233641598521273a1dbc86091930f4e1fbc004879909564fec3055405884a129c0d7856f20ee4de4028806305920fc42ac855b09ce146c225879d0f31500e2b18d1ca7fb19c43368558a7f714ec22552a38566082486051b59a362d3601d910c855b2d341564bbb9aae048c03b4b4d88ba4f146c64af18f3a1fa2156c2ad19692abe8da84ae855b2edc5dd93fb155e0ab430a8af0955f4fec3a081311b3e44842128077050209b482c93fd0916500c20586150d8e2abc5a6853f0a864a8aa01c2010ac212ac3d4878f1f7a35a2a00c26d1aae4dac9ffc66b0a2d4ff661a8d6aa7f71d049fcc0590262439a9fbd3e1086d4fd682e93e8a7e73ec484893e88f43124c3b644dd87ce1b1a05bc4dd016d149e29387a08a5315a479744ef89de18da0a3c15f06ea051a05bc0b70a514fc62c08fd0a7df097412153ed986a33c29f5c3f927d30acc16d515982ee45625cdc4a517354f9e14d8240a7cb0164813474d8e9a435a9f1c3bb04854f863c990530bd54f7e7e18286a7bb0f941da8416a33314848cc53db84f2362a9ecc395038d4f5e182830904854f56244848b1e454f4e117836307760c823a0c7410c2a28aa9e8d07b05b14f3e0c1808ca71316cc86552cb8b664f02949c2af21ad46c60bc8154a32b1f7c121517d8ece1d0c13050cb8c2a175a6d2c5690aca36923d6d05d091a2dbc2b287ac986b00e42c68fd097631ebc5c3c7ef27812e062468b6e8e831d045d88bed170e11745c04bed894a4a4a5d8c741191e19c4337805908b211745d88c851b16409c12e827917da30d401b8eab8b1a46c42f24e6d8b1a2efe82985e4975f129c0dc938902ad2dbe3f7905d20a60acc2f3860b0c120b6416d92c9242642f48fb47418e82322c03e845d175e2e4c5b78b6516fa10ac03287f320c62e44022927b16e24f0c3d44baf8c661884218807d00b22ebc5d68c830076362c8318279186616c42c6884a975f016403e842b276e418c01d8bc1173e2e848bf858d277e2efa3a0c7411a2a1d04755803b1b16432c933825d04f2121c23184a7012201648138baf1eee109473682238412088a7eec5211fb939b67808e6d1d3e43dc7134fdd884a4652755c7411b2939ae2c493168e834f1422e87411a19091e13382469c9711746864bab8f521fa49398e4b0c1502e605c81568e834f143a084a724ce2eaa725c6b725952eae22e8d8c8e8311749e287411a191eb6159919b24d60b6496492771fba47da3a0d3c5175600ec93384630122121c86581591b1609e402c845d084a409c5d787411d563c8c71890f71ce91d0622e8e6b1d923dc47258e870aca1eb48aa4223807216348b38741044539ae22e93cd1d3a11742128efb1cd60acc0c9917c975f05ec1524bab88ba4f1421890151b22363c93d87af20ba1ea42b2848b1ae22ebc5d5842524d61e742c485830a3a147c3f387d70566466c93b82d8a79b0acc86253cb88023dfa87bc52121ee4552371c7750dc54f262908e8aa78f02d40bc8048a78b129403284570b7a48428cdc2b3084a125c8cd86090a3a147c3f487f120821d3c3ae91670bca3ec496482d90b12160c105879f04c14846407921123c54f0e8209166a7830acc304526780b200ec93353bfa4d249ea9dec16b03c54eee1fe81e2a77305ac0b68e1ca76f01f402c803f20c544567be8e5522aa3a3a3fbc7f7222a059c73351158fee385a116c23b045906f600a911480c301840de53b582d64eba9d9c41307994ec6032880f035242d2949c66f0ce2019422d51bb8526183c2d18273237608fc1829292a75f3adc0b68e1ea75b0b140d680a2a5271f6494982c3058a43ec13ec41504fa0bea949c0a701520bd40309292a75704a483953a980664e9e8d484aea74b117467253a38cde116a9d0cd1922e2343252ec46314b94e7e245939d8a421db29b8c60f24c509be1379370a323129c02c9190828f14840c98146a73701649ccc03d1f594e5e185830702a939ae5fe845d04a639aa9cac5650ad23e0a9c9c5dd272312f42878076a71f1174257538d88ba46b29c5c4a7037202929c4c01d01494e1e3748284a70b15cc90250b980b242e293dc56524f54e0e233938188ee17f29bfc0850aca122c8fe537d8eaa1ec29bdd1fd01054de625381af01514dde00c802904794dd68df81faa6e7) (ReplayFast.packedGroup 6 0x5843a0902c8c4f16cc2ec45af9da2163474f40d1801a081406841dd86ea4b4a08ac11503ba3c9a15cc12d21cd07769e281dc855b0f841d2878a83bb04540ee82b9055a00cc04286fb20a6459c5c28b83084a342c37984930f4217942f386850b12160c3f7905d05664f045b782d9259247dc28e879e86e319fc1b8449189224e720eec115055a10c402c81dd224204c42d784a508aa42ec40793f900ee13e40c781ad03461f2c3138c3d17e230242c6816120ad1f2e7bd8e530ff63a322d7c1dd0262448402c8115055a10c42d78f9d204e01dc12e826d0502151c3e581ad0352068c6498627187a3f7460447cb8262016401980a3055e1f2c64280888f9705640fd83f705ae1d6482088108c4f0a0413681310c4d16be0ee81312242016408a8425192a325c7b38f7b09223e7488680771e060054136828120b24224051846f05924a8c1f4852102ae3a320eec11503ba16bc768917f1d9e307c60e84a500b2115c2d9919a8b5f0774252805908ae16cc8bf8115055a00cc3e580850df6414c55881dd094a016415681150f962e0401980850df61fbc82e905308ae16cc8bf8bf3092e17943048bef0b5d2fce15993531ef92e0601980850df6414c252805908ae16cc8bf90e715633a8c7368c371876466a3e5c1dd055a45fc08a84251ef6125c3e58113025a394c0b3905b0de61be43998b808f970454156805921ce1f2a0eec1dd022a0ab415c8033010a1bec9908e6d1d3d077615682b9022a00cc04286fb20a620441568033022a0ae404286fb190207745f99053084a09e43ef85350a8e021437d87ef0de6432c2d9925b219616cc29a85470c2a3da42ee87a10c0a141c2a0854315612fce67a82ac902317942c68efe83bb0ab401982b9010a1bec82985e5190214d41568115057238542a38033010a1be4399818f0226079409686fb20a61bcc212858d0b12160c5f78ef7186e30ec71387a118fa059c2f3851d0de2077440883f90d492fbe2c0812d055a045413c90cb0b662fcc0b38bee97e7160413c90cb0b6601641568033010a1be4399818f0226079409685350dee1c3c3798f99022a01f40ee83f91e8244540db8e5117df2fbc5f9919a83cb159c20081e49c2b320415680330572021437c87330de61bec3e1905300b2045487385e50a6a151c0c784250b1a16242c18ef7186e30ec3d08c7d0a3a1f9c78288030ace100435c86df03ca0d7c33c4d1f860a03ca640c2ad00660ae404286fb20a6045468f8e151d46129c05482af1cda320270ac2ad022a0ae468f8e150066021437d9053042a3b1c2a38b6e9d8f020425380a90fbe09e401f8127025a016403e90cb0cde096413586310c6610bc10891650056090412183e9017a0aa41dd91f29c2b00cc04286fb20a601648738ea3094e02a415791671903320477b4d1f855a00cc15c80850df21ccc37d81151a3e04b470a8ec69ca3160401f827927ae09e401f81130b02432c8b0866f22ca083c121824100560c341dd887f0866035270ac16702ba39440dc8e149d8f044c0c781dd08024c847368f049d47459c7804d1f855a0ae467ac11519e930f661c8c3d1aad33d602c90e700660214642c6fb1cda3bfa640c033010a1bec3f7905d20a6124c8b3860b0bce4b2416d860905b2484c2db90bd04c12e069e58ed10a6a2e040f385398a721db25c0ced11702077a63ec51f0ed92e0692b8f7e8f973c0c3d6d1cd0df61bac96342b99eee04561568033084a501422e8115057233d403284a508ae1fcc2d98cf9091a076e04286fb0de642543f7921b0f52076a15cc2ad022a0ae421286bf226642543d486fb0fde1bcc24584a500b2115c2d98c808d7f45fc79542b9822a501415bc45d1e41045615694050066109408a8b810f5a021437d86f3212a414c3f787a9091a129403284570b66073425882b72436149c2f386050d0a0ae4365856b8d7e1f2c2b541db83b649ca3d6c45d0f5a00cc252806508ae1fcc68f848b170f16cc5c3808497030ab4a02811508ba34343d6c03327f204c403b825d0f5a478c1578fc68f5b0974098805900661eb404286fb212a414c82e87a905b20abc05380a3090e06b40d484b10ac20a04a00916718651eb612e80591dfa320c6428fc904da0a041579288822b0ab401980850df61fbc08a8065094a115c8f185b3055e149e2468608822b045415680331d92021437d9053280a1174293916719dd149e08a940508ba0ab40198ec9010a4e945bf8b7b0df608543d64115855a00cc7648085212a1ea437d87ef20a61bcc2128059022a12948bf84570b66149c5c08c7d0916320615b84b098fb459c7514b81891a00cc04290950f5249ec8bf86fb20a612c42b491671e1d149e08a84a500b2115c2d982ad00663b2404286fb0fde08545c0848b27810ade90d81db8a6e181208ac2ad00663b2404286fb280a117408a81db1cda3a720edc11503b60ab40198ec9010a42543d486fb280a117493d8e6d1df504560ed82ad00663b2404290950f52501422e81151d8e122c25885631d95045602c90e7025a08540198085212a1ea437d90530de61174212927b190231f4724848d0962179c90d85e50c8610cc2c1811483b70ab40198ec9010a1bec7368526822b021437d90530bce1a1437b870f20ba059c05880cd03b6045c08a82db05ba0ae415b917c8a4f12341568ec90a6a)) (q (ReplayFast.packedGroup 6 0x188c8b24ae79d723d02538c1df27363eac8ad8033010201640c68a71014e129c5738afd0aea022437d905318723ddc8b38e9e98731174a0589a295fb09fc04090bc95cf347c9da845d1e7129c69cd80811f5606348ad827f00ee04d4190812703be0b0c16282ab278e2b9c17386b114de29c453b839518bd2b9e92482fa95b32b647a38f411d722b9c57e41df80b209fc03b811327363eac8ad860f20b2493c40791e3031e0fbc08282c30fe604d48b293c7055e00cc04486fb0dd6077c86b8c3883bf00cc04486f90e66308c9ca81dea78f4ed462f524f9f56183c02c827f00ee04d409393b90146493c17c53b9a0b20b0c162834b18ee1174645532b99ce057466c531fa33a0552736ce6d047948fe3cd8750a05f017c995445f861a117a373c0330dce183c8cd827f205e12f403b88190a1e48fa817cbf1233640bc7d58daf263e37046ff90950f524c2c702917f1c1237dc2b493a1891247aa98fd05b1b81095e8f882570695466e5f88cc2a05b0ccc98f46e7a33609fc373902ca44f27741768a1ca05b0f5c7bb902f205a4ee49d083d71daa416c84a87a9244d4ee67d5919aa7430f5c72c53939cb205b47a2502f97e240ba98fc33105a14c2683f8cf0a5c7193c3575289816a05c40aa51c3a806346275ccf470ad2158c75c502fa386330c0198085205e1bdc2678791086e1604944827f0c1e00f40968fe30bba007400f80f3229e0a4c96c5289a05e133c01980850dee1e4421b858104fe183c14b85f7007a04b47f1801d01e60efc0775265893e15b48e84a278aea289a92dc5631c11494e2b79308a427158c6e34bd397a22f4c31b51c3a692466a855c581215546be0198c08a35709fc7b9519b87ae346a8bec5691f0945862d18e83057140b61eb8e0699b715a468e4a738c1e1f623f5c27125410f5e66d827f07ae1b9e30984bd00ee143c373923e87af336c1eb915b27f62fc43f547f99f5a416403b805d09b3143c84e43d780661fe426c8fbd0b1a1e5437e808902ce05740b583d689b306bc26c902d0ff2178c04082ab031a3df453950fb85860b148b2502d99b64f9481650bd85560bd27b9c05f1fc53a7e3098f4109ae3c1268fd3b91e8130f61858d1e89b3336c26c915b187a0e240198e9f086e1e5437e808902ce05747b983d71ef93dce66d93e509b13a7e2c6858119b609fc74f861327253a7e9fd8efe987b336c26c915b0ff306bc01987f9269e3dcc74f44d997e240b466d828f09b230f20bcc17915890f5e21b87930dd61cfc1eb502d9ee640b21ebc74d041246bc9fb8fb90516191c1a783130d0e0f5c9719038a0c3102485450598cde19ac2ed502d8ff240b45f88dd0a05b00cc04290950f521fe481684b318123762816c1af00661fe46dc8c091d3d3fb6182830904791366138803f0c263ebc7d682fb09b212f403b823d00ba016c20483050696143c33785da9fa3059c6674f9382d633fa66dcf7319b53df60b38e289ee7184c5154f698ada12f268bc305280d336e9fd8d14997705941ba828b001a050a5f8c0331709071e36481c68fd700cc04286fb20a62fc470189dd051e135c7a041af9f56325c65d8cdb23c61fac0d78d139a2e11746894cdb9f56325c65d87eb035e0abc68b842508ba344c25291d7101e019422b8d21034616cc93e8cda9e1f163486b931f235d33560b28e8a8a6714cc23c47eb992e1faa579c51b02ad1fae0d793fb1ef1135e35085e6835f325c26b8fab035e34547d58cbb08ba123457986b90ac63c3c3ee85e50bce16043508d0d094a2fb440791e300ca1fac0d181ad058614845b58cd521f609be147826e835f135c7d58f691a29018e9bc82c50ade06bc9fe907700c6129c7b94f699f5632ec5798f0f0fba17942c68cf09e1f11743e090b119030abc8f18d0c95e711747d593a11975135e65d8f0f04e600cc7e885811efa160c2c484251f261ae424b8f6915e60a3c7a086a11902179c3ee87e11f861f0463e876d0f221f2c28e843509ae1ecc18086f095e709cc74193ad0d8e2bca7eec35d24a53e4e65d8f0f04e600cc7e885811efa4fec7ba4f7da0ee06bc2b793791efa004c03193fd058a0b7c9eb92649efb41dc0d7856f094e4de4009801f00c64ff4162823d060a3dce8df90fb082a470a787c0331ee63f442c68f0f1ed23bfa7b9cfab197600cc83b81af0ade4de403193fd058a3f442c68f7305ce0b7c4f44f7384022dc48df4f6989164ea2787d3fb1e0133062b184aa9977325c65d4765834e408a1e4c3c90eca0f0a65dccbb00663c3c5c28c1d19813c3e0198bef1def3eac6614ec9a18641fa65dccbb00663b24767c58d17e72fcc2f24ec9970a374265dc0331d9200cc5f78cba9d9316348d54ec78b621762751c01f002e01c2736c65f22c50fd602f8458834b06941fa4e518362155a70ac4cd003a115265dcfab1975342e2378467097133d63508a54992f184c9824c93825201e2642c58d27c23ef2640c6a102da418261ed3fb1bfd30ee155827c986f37ac0b68dae983f0a3c9af48198b02206260ec2712191302624793a697e700cc7c94bf18ff237425f7c2bd17012e1624d8b83857a20325c0c48f101b20340424b6f8b4e196c11f45798bba176c2bc85b08bd316342f44ab186ea0594969902c9023019422a47cb8cca199c302479f807a4c023c5c31b278d181e93b86068e83) (ReplayFast.packedGroup 6 0x139c1578289247e112a69cc2691a0a34e401b93f09a7309cc7418241014e081415782870dd64e549b24bf984122fe269bc4cf24bd348e0bd81b9229a2eba68fc55b09fa157a61ccb211872329e1348cb498732d441348ccf092609a461c905a992b11748d44c6d84d23472632c45d09264ea2259c4b31b410eb60c991550a420eb262fc30f19fd1ede3db84d4987342543d488211a39301684a87a91042348a5fcc0af06ea1b943a8854097ef275c9588988974702d48d84b5d99fe33645adc3750a812d4e52b859d13812d461348ce6967b09a4678428d801a0a32590c2691a291cf614a817b23d10e961ae825e84d3456c134432180824432134c059230e3eac134800718320c8439e8ba8864309a40038c3100b200c41d28c6d094e4e2c6df8c05055e057419043a584d2001c1d28c6518622bf6018937e94f305dc85f426984d201f402c8a7915b310a40209062959b068c0528a8588de055a53cc00718cd29de0b28a7580620222134d3e504d128a63ee85e4904315a4258481180824c02312c8c50436234a134c73d1f5609a40038059230e360a134c059230e0e9400382691ea51506104828a84d3001c02c918704d209fc03b81352322150470c937f1c85150602c827f00ee04d48c8848d000e461c75e905b089342543d484b124f615a47b044098a42058c1ba82c584124a1c73d42ab861e0892134c2691a7200d46b14269806200bc71241b782da0c3c7c7808883670a549e7406180fa0b148f84007a7ca0aac030873d08620e948ad800717422e8c40891e321f601e2030cfab08121cf4155800700c2456c6b3406180c201647d640618556001c00b803f1a9a2e8c5d08d3703660abc16281b71ad6129c030919104d218920dbd30b0f5e1fbc8588d6c8367001c5d08ba31a9a12342128059014e478c05184a71aca35ac87b930b1a821ebc3d381b703661fbc3cb826900ee459412d85b30c0a11242a0921a90332fe45fb834a8f8b129c03042ab85561cf613f8d8a85573eac21883a505550be601c8f0e855709fc0038d950e7a117403b8135024e085417c843105561f142c68819055e430c86b48198e7a117400391e31b191f1617c800700b22f049528d908e7b0be4003873d094e36fc15782c3058a085421882ab00ee45943a68bc08e7b0be4003873d186a366239ec21505f210c415580771f5e049c09a82f9000e016461a8bc1216a129469f8007091a0be42128bc11aba368c6c8856521ee352c39e82c321f91cf621280590146399412d85b309561ea43d787a70f3a1fbc3cb86050a8211222a4c03f1fd90eb638f87c50a910be6903800704fe183c82c807705f20eb41618bb722c90eb602c827f00ee183c1d680a28d6b1ad439e48119ace11746b24625826a01da2d7d2b100ed0be602c82c501460f9417c440988620e92003c431074a001a1ffc61f2039077e71e81651c2d001e7d5827f00ee456c0ef83d7006610c400382c3058a0ffc307905922ca18cc40c85dd0bae141c925826a87ff01dc1559165060a18843198c430b6228a44e6821b140d001e13f807700b2028c003860f075b0bd417c829725a9001e0ef83d700b2029c25384872736001c7298e21235a3972003c43122b609fc15581df07ae016405384a7090e478c03b81131f5e00cc2128ed502ce022484a87a9075a0ffc0038f0324763c321ffc059014e129c0b38089212a1ea41ff8487014604d473293a71ef61d0474643ff994e4c2c64a40078066059c04486f70f2210dc38786f30f2e096c2d9844d000e032c10d89cc875b3d9c9858f7083bf10c40ef83a5a51a0b0c250933922b609fc3098077055612f4287909d0a0a2042190c08903c33e8486b41df83be09fc03b8fab22b610c402c8135024e07845f684a5101e478c40884570fe642d41f785071f6e071419082970c1e27a2190c621060a15e417082e70d564da20f0c27f00ee049c09a81df03c20a5c30793b905e9078613f8077024e04d40ef915b0862078416182c50c460aac8b28305060e1884319826b0b62175c17082e70d560f12155c66b0cde186c3128ec683c309fc03b812703be0164039801502264e6c7d5915b05a6029c051848708de129c0c782ab081207142ba8321076a0ee40a681e105e90c8620486c707ee05541d083a506421174762939510410c8656c8a7914ea29dc3658f788557077c02c80a7094e11bc24380a304fe01dc0938073002a4e6c7d5915b01020b4c17882f90aea0c841e083ab030e0786019815901121be4399818f071204e40db86c703c211748fe93951d8907861558f79150a044c0f083ff075a1b5c3668b5b0b9a14345a9843316a10eb65668b2116ba2cf4125913b2396098a190c3ad0642117461c85af02ce05747094a7184364012190c1c507e600cc53887f70d3e022415583210df61bcc8298f990bce495c88a43ad836e055436383ad14e2117461c8ec502ce391a538ca7115b33b340b38e4e94e30aac7bc8a71150b159c7ba4a71950a2a543668a968b5f398c0b08e1a864300cc04486fb0de647f48298f990556179c7468e5322aa3dea155c5af1da2415c70e41df80b209fc03b939b1f56456c040843103be29c45f684a5101e478c4088457058604141f782ab04fe1fcc09a85070a0a2bf48b283211f6e18848e3857905ce1ab456c46238c463fd257ec3070702)))) (q (q (q (ReplayFast.packedGroup 6 0x36665c58d6380764b7a613c2d306760ce419e8c171ac62f3c16382b119a6366461382a103822a926cccc1705a60ce4197841718b20fe44f84d63982e00ec03d82d306720cbc02c906325be105c62c8c1587f220f25e8cb8b0a9206cc5e88c669827015c86e4bd182720b4c254811517a2320c5f08be58ffa0ac45df4bd1986a431422e82b117a12df615890c490530ac48ea481988023d1a359c339065e0c1c182841f078506ce1848305008e1acc0d9829b0b5209120d9c13905a61acc24181b306760ce419e8b8b00b20b1c61381c12676206460a8bc917fa0ac40c889b290331acc0d98b8b00b2309c2a48be505422df4414833b06720cbc19e881919062f8470e8c12984f05ec7124829827206cc02c854900a220a45e8848f05623ed45dfcf9521ad20a609c81b300b20144241882909122efc3838fb517b12df60d98b8b00b215243598be5054204e45be8c2718362f1c6a0c7fd177e1c1a5f2cc3f17161acc828818302f604e40d980510a9201641048be5181a2fd463b8e1917b12f961048c1b178e2fec5f284270ffa02bc01a934a8d673174882813918460b4c19c832f082e18bc31083f90d66348e183830514232814508839114452df62c0934293831ba414548298b021b7209ccc4f1a82308c69181388a9301ec72941b380f610a4023906282732f640d9854902ba021c5be848f03221bcc37f809b00a246344098339067a04e40e088290082358c4d882eb1381358e3198621105200fc2d88305136a26fc4d7821b188330cc3f98c40905320ac414906296fb15240c881b302ba1bcc24786ff013601448c688131ac62df2600c45d0dcd15265c581b31b321bcc2a48e2502b2021a2a4d1cd17fa152414790851801366637f848f1cc6366404d4e638dfe3994005848f06720cf4183830b181a45fc0e481570a361db20d9c1b3176e398c5c586ff00f600ec69c8e649cf70a442a44e6598ee015c6cc918c9cc72e2c3c68bb700f606cc01d8d39181a38940bb817b1cc60c241828c9d18ee2fd4633803708ba10dc7de858104fe090c61f4e63a68a1cdc3f6858117ea317461f82ab841200d41554e43852a06220d9cbb706720cf409c81c1193a06cc03d81911c861bfc8c68b8b18ee394e01d8d389c87056c05f807b032204e43c68b8b007634e44c88c7703120a547e6854918ce4c8c61f41b3832218bc3108307060a2e2c01d89b7136a2fd40d986b318ba0e444e2473b8522011439d4e1d8412386601a90de9b4b1e9c9394d23984635046278da51a462edc5ec8e191c3a2e2a70cc02d006600c46338c3f0526386270ec15d2272020c3798813193245fc63b4d239b4a313c6118d411a4630340c783070616055c2968bd9032e3262691cbb71c3a348a712c339067a0c1c185814f233a4e5a70ed05b212a1ea437986ff1c3a388624791349c3b12344108be29c3745fc5b24e138c6618bc310863517a62fc45d64d239c262fd4691914b18cd348e5c5845d1a4646ac6034d2388ba01fc6918c769c27384c5c58c6722a22fd270cc309060a16b41224e138dce2eda6d2cc4f240e2e2a669c3070616063c0c881971806334c6354d99a27a063c183830b181a334c64c4d6d86120c1479d454984e215226b1c7f317213556183830516d62dc45ba8d4b861e0dd45014d41989e34fe1348b8a9a730c24185842b21a9348e2158309061600f486a4baf8a5a2eba56cc05915b1334e2968156994f0a8497e4c05852e09cc2d19371077e08fa5aec06116ba09a46864b5d80ca1fcc6028b21194e2d746d292730f52410469f4b5d80ca1fcc1348d3916b9329e5908cd3194d3486005921a99a701943f98b5d0f524254134808519a300cc6824b5d891a09a45ae4c1f816a0dec8d84c05980a01845908d8d1c8e123482d90950f5220847b74c0580ca1fcc5908065094a123413484570b663014668927b255a1ae46694c0584d232d4246826920b642543d48b5d904249ec690477d8b1a415a030c26919ce01841348c05008606cc3be934514f2307c24190f90b0217943ee8cf11f862d723becc0500c22c84021842104d21df468d4c1f808610841348d1a8efb124c134826f008606cc1348cff19b63474255877d09ad30160308d231642329c6a08c390b42124c1348c05183d35061348c1f0df6414c69fc5e50b0230e269cc7a9212a307e042808700623e4c60f8cf09a4709a4691826f1641348e1348d051642124c653826919b641221ebc45d07ad30e60258c3898bf057473f4c1f84e616a460f4c3989c211023f0c04303651f162df85d68e7709cc7f6406184d20184673444b88ba30d2144c2951f99018661c828900c209a468291031a3501861348ccf18722c84030828908ba2cf401b849304d2346c1048485053202440098c6d0ad212ac3d4874f0f1e10dc2c08a731aaa029a144c269199e30e40308b2104d20a2459e844b04d234143f685810bca1f8439d80350412317c112444b852a3f34682428988ba4fb2030cb5104d2333c61c9345164209a4030826f88ba3412030cc391fa609a468d8c3916420a443e6804504e61194231934521d2124c13482890312336c25587a90f1e341403087c50895018601b911904d23a0c0de826f014e2e3c030444b8926109c68c90f719b10a263e6846708c64d1414890e9008a34e49c581b9175e348c02880a906e6) (ReplayFast.packedGroup 6 0xb9609880770ae612f417282511852174c2e485170a320b3c94b84c522423e2c0d484fa98530f8c1f78f36906312144184c2789c24262073c5670d7226f40738a488f8f152c3e38604983f14c460f4c2382ce400c82d4c1b85622032604c05f08ae1714039478182f61e02603c1831fad300e15792d28133100404c4bff82f64ada5fec05926e51dee1ba92d30ef60e6a5f5c19123192f9e07d927924b11d8e36b93d889930c443b18260862b0d44063831482131b2451140dd8212052c06e84c897a3029c1f780a4978700fc8a480748b5b16b40268240975b05f489844cb894a4ec2085c4cb021602f25ccc04523911c9639287551d112e4609c8c6295ff0f9c579c3e10d392b9609c8175035e2b7c5bb8c1d02712b7e02682731ad91d062418fd882eb1d040ba8c66943b0c14185901e931748f43d493a70e9e238e0028fb082eb238c0ba4007800e1b9a471c1391f562e2a460c29304e6168c11f479b860a0c2c0218cd6886b12147ec417582ea2e2a184c18124e106ce03e8309061610ac9624175993a05d4009802d007a00fc0d9843517222fc43cd443597221e6c5c88ba1086a48f4381d11b0f5110d62478425060e0c2c22e8bad1c360af410491452182063c5798ade83672e4409c81b30e0623045cc8131086a11749e28bac886b0c14503898b018e030c21a48c19182021437d905d027204c403b825d11c632545f548c1810a1bec82e813903662304098807704ba238c64a8c0691c744048f148c1810a42543d4813922424d3c22e88c1090e129463f90a3190d23068909089031e1fec9e28c7e8e0704e48908ba517ce31545ff87fb031e203c64a8c4a82eb32745c8813902ea1c0c886879b97962f243d68b9682eb32745c881750e0604e40948c3d099e0c2c18280ed02fe05c40ac843508ba1e6c6158ba518962ffc01c808322fe1bcc4098c548f3710d422e809706760ce416782a30562384c4608d38886b10948148bb682eb025c64e8b9106760ce43cd82c7143a05d45d08ba50562025c21a845d175a386c69c807f15be45120baca1d091e04e401980850df61bcc37586ff27f6117457282b1013a027c028818f02ea238c098807504ba3f22471cbfd224e310221ac43511c634e2572d07f185528761828a1c8f373274572870386120c142d19180886b00e421a8c09175910d601c848f02723e7c38087030dfe1e3c3cd87a7086a48e48f584cf09ce1584098851295cb025c64e8b9106760ce418282a3058e2bfc6228ae513ad2e4609c803b090a3f4c96f83c59fb2023c0b98c3f181a31741e28bf497033eac09c4b6b84d204521e1c307060a0a541e14acd890620c60b9913082eb0c1c18581748e831d049868c9c8e831d044188bd88787104c1e1483190620af40168b809063011c5db474180822e4c020804d16e2011c5b28139002600b40258b690e821eb45b9417582ea053a3a0d07703662e445b58d550e820a5c41846b38566168684882d8878b0c1c1828d4a83670c1c1858acc827312a409c82d30d66168408a81b318de2b645c941b382720b4c35984a90b420454184830503662e2c56c8c2f007e0f1437d905304f246521e2c5a1171606cc09c82d30d6612a408a8ad9185e4edc2398c1717a2021c9068159272e300a0d9cb8b178604e45e891cd212a1ea43798f990df61bac829821505a61acc25485a1022a06cc19c832f060e0c1402c8ad9182e49ec63584a70156063c0dc8c03054e179c65d869f078a31625e1cbd1239a1bec375929295b301f456c45a197b204e415885a0973f1ea43d390950dfe20722d0c5a1173e1d6484a813905a60cec19c82c7065e107c4f88bc318352e7e3ab86ff0eb242540d98b9f103a2f1a5e1c1b3027210040ec80871785168609c82d306760ce416389fd05b60b6412e8c1b0b4204e416986b303660cec19c82c713aa0a9c1848305173e2f1c614848f0db620344ff802d0b9a090a60dc139183610044ed8bc6983704e45f189db891e201c25846b38d6642543d48c23091a12c42b48ca28d672f444ed813905a6021c8e68159187e0a7435945a1a6a6328a240c4810b4217d24edc139184631741fc82d313b60ce419784171a4617c450f49db8272308c60d82d306720cbc20b881913b5306e09c8c2305a60ce4197841707f2276a5e8c1b3176d0f1620f83c4943b0a742d1909a83672e2c2a481b302720b4c2548a1d17a2309c60d8c16984f2e2c50e8c27187e00ec1848305053e168c1224c27895204e416981b3171628745e885490076316c6138c770912366462c8bcf07f20ac466991a29b330c24182848917a62f845e6938f0f521ebc820905d0bca49bc2c093ee98b730bc6198bd3179130b602b8828984f00ec1848305053640ea5e8c03b00f60cbc183830500b241948319131012211b441d8839210e4f7441e838b17a2045461792b918b12f467e992df185928765c58549007606cc03d813905a60ce41978307060a2f446138a1d00b2418c96f883b1072105c41e838b18b6117441f4a1d827206cc5c58bd1184e152450e8c1b98362f1c5e9c4890ffa1bfc3d3938e943b04e4169833b06720b1c0d98b8b17a2309c2a4832f1b32105c50e82b113e20fe462d845d13e5287609c82d306720cbc5e881b31716309c6cc84170a9218cc31786210c6a2f4c5e6845d07f2287270cc03b0121)) (q (ReplayFast.packedGroup 6 0x1fc0a7815322a647cc00a801d08de119c889808f138e12dc1158e4f1cae36bc05e8e5a845727dc61b816d045527de6ce8da11b0636542b18a4084573d1c7a18f41017b158c15889f680ff056403f92b1017a077c7bd8045011e02342318465045602a40158051109e28dc51f8a6d1492420c6f54a6da4463a2a524c84f14923a4474a856313b52926427846708c6058c7a38f431aaa158c4de4a3f9c2e393c72b8daf0a42123c8674a379e2a38d40b18e78938f3c5471a816d1ae926ee66c8cb502ca33fa427c46308ce156a2acca370ab2271c29d89ba905f41f47a147119e8e3d0c2b18f408ab314f429f8a3e874b0d940e883a4882f07441b283e3074b105c5368d1681b307bc1f281c4817b0d9406c80bc84731b2454b422d841e090203fc07f00f6077e0ef8e3d1cfa05846bf41d183a2213c176882e83a30d9411c8325025a04ac1c0822d05da0b9c1b282391fce41348748215064a0bbc16992f107ee184c96a924925f60f9c1d285070a1e17342e385590aba3a0c22c899513c626c40e89226874b27244ea89eb13be092c1d2835d0c7e494230dc06119c91336335866f0bb108e6116861b0cbe08e407282ed01c202341c092d525f604ac834899484730bbc17382ed07024bc41b283052562292496a855d21d23a0c0de814f1f46028c09b840d237e1c444ca81df1e6a08e43738d7e84733cd42de82390c263d0211cc45d19f908b6116865f25e208e495880e50882038432a865b0c360e0418285dd05d208c42fb808d150248d42664239845a195411c4a4983ea04dc1388fa31d060a440c6422d86ca0c94095822c847309cc2ee85db04722a0c17a4a37949228dc2a289bc83a3074480a8ae71a8e05949d28e60845b0d94192812d045929962d185dc845b2a3c92483e306ca3f9c11685dd04720bd2266c6b11eba2a74228cf350d423d6a116c381209a49241b2832506860cfc1f38a8f045a2a0496a85070a1e29942ac8d18845b0d9419280d901ca41347f392f1060a2e64897829108ca119c23486b1045a141c2668211200d08b67f383050bba176c84e822d0b3611442664a8f86ca09cc7f344cd899a1a7431b4a8d8cda0f9c68b4a8387c619bc12c8d1695030f9420692fb20d129b630d812b0649077e0ef8d3d02c635220efc16d03bd02f6192861f0179299e53e8a810d9e2a0a34dd31f029d0e061f0924903de07d41c083e10d362b145af469b88de11cc34d4a6594ca299c5468545152d299e29f853d151d29965338a650a7629b21c0c36507c20c9430e8380845b08b49b64f7b808a483a7b4d10905493bf6098805f2429038e24180e28d37119c34d4ee79f3644f274bc033216e44f2743d1bf2639003e3a7879d0566003a6dbc19718b51a5634a86c0982709e495046a3891a18c64108f2e844f415404342218c8245dc35188028327089c0028220828f1834989400da576010c2108f7b032618c400686a1182649840a38613093e482a0a3cf831e160dd40a38209250d304e0c98f7b001a1a8423f92c31d2900360c98043084211fc961808f02b23dec95d863124c23fac24e84a1093e304c00682091ce2375c77e8e1d1e19304e250849f182636dc77381911c1536de74b81971b6d304e24e84a1090e3da47438c131b6d3da624f8f811dcf0dd494381468c633d9476a41938fc24aec75b87e108fe4b0c73e92611dd208240c940e381c6497a0c9c61326263ce47f58f69090e12847a18deb0326304a2becee706ea39a2299c61d0c5616c2109c029042618c4315857d0a653e4e082855103892ab615e8aac98270af46094f7b80861f8421086b10c262952728c1831ef51a6e5af8381016a14c434d4813867e0cc414145bba5763b5a271c47f248102de27a84a3025615bc05b87f324a6434428b84e30b7619fc31b80670a5639420aec15d1025369690d8da49027204c379924c89b7136c8ed47658ade14b43b24c6798ce1fca7c7d26924e53e2e93f8a0698bb11fc9594c4b8c1a4c12097c4670852463c09744db8082426426d85730262317403b8c4b0ba24c9a297c5310a5e42ca7bdc48505424c1a7b8c36325b52d8e1f281f303912d06117914e87d32d8c5a083e916890fd602f804121ca01cc28085c507e93d9e89e8f3ba36e49ea79bc0411e1f017c03a4f0382ce38f25b1c6b716c5094e0d982528923109c2484ed183d64f72265cbed099535b6213919284f7126c13d43c383020f0a1f5c0b507d519360268d6c862b193418a481195b22042763cad923fd3ae61499370873b178c1ce4219806a086234dc07f0d353a7e24b92ac9d1b16747f780a89d1304c494b80770b9212f2732c6131ed112d624f856d0969398e0b9920e8d671acc9634e53a00247ea70ec2bd1f2d386e02085a904f2110411f92f120e1384e0d1880e9b3314f47a14d55831e066c2ad8f428f43109c3d04d4b800a460a69cc45d235d335e02f82790b5241c436e904f08c6434a669d2cb173532ee08990e6992b017c7ce4c7f82624d3263bcfd316d531ae0be90e8900f123c40384ae98cf004c986447188e217d2613c04b184d317623d92b498b7126c8c24c55880226e2625c04100e107ee00a90d8825304a40bf81fa98834f8c1204c3d84d60964319834a9853007c00b807296c72d045b183e98da20fa25b1c6c916850fa636b8b6287930cc420583e90791) (ReplayFast.packedGroup 6 0x1fc1d883af0e5a1ecc3da831b073e185c34d801d1f391ef6216842909c91ed603f83af076226523bac26904ce107a396c01706ca04b47f946e38d3a2b0206cc07f075e005c06c85cf13d1141630785b089ab053c30b40d980fe0ebc1d880d91329041e1f182e7083d036603f83af076627b406c826500fe0ebc4f540d980fe0ebc1cf89d9020e01fc1d789c90d0e191403f838901b20ddc3bb880504730d7433c40d980fe0ebc1c480d909aa27ba06cc07f075e0d9406c89b0820f142c132807f075e0e7c5598af715c20d74343823915f21b2408342398a1601fc1cf83af15c20bfc1328af70cc60e241b28a8d0a0a03641248af5154e0f641bb81010dc5041e285807f073e0ebc570826515ee18ec0e88239102d03661f381f90aa2041c1bf80d9183e04da395c017025a482220bc63b082e4bca298c5311b05131e2638d828c2f1fdc6a48d3d02b63562132c0170b9a01fc1d789e8802f005c286826489d3040429e819d0e5a1cac3de877509d2185c1bb404f807e013a132c07f075e27ac4f283b313da005c1cf838904c91ece022808c84cb142c13246758daa278a2ffcd9f1b0616346b4456b807602322aec557109d1356322868706ba1b2496844c79c82059c75e426787ca0f8c05d401784ce005c03f83af073e0ecc1c4836503f227ac4ee89e513da277c31e8433098e1b244f789e90a0a3ff44f082ef0982272426a835d0f6a200c33c4267802e01fc1d7839f07660e244f589e513da09964f186d504ca4b3c2ff412184e2156200bc07f075e0ec41cf83650cd619542b58017026e0c9c0f7840b0aba345c13381bd029e04822fbce59212e3a4a090c9dd13ca27644ca89df136210cc09d8e7e802f01fc1d98507002e0ebc1cf80bf01ca0c6c22089dd13c227944f689d913be19a4260864305fe1a1c21981211dde3d6c3d985850de115ae32a807f075e0d9409685ad064d131e4f689eb04ca190c84f4443822a3c7a18ec9ed13d627bc4d889e30d92110a132c9ed13b227ac31d92f2820f0f940838b62809f0994116401780fe0ec41d784c7063a15ac00b804e863b00ec97e4017860a0d9403f83b3073e0ec41d78017151a131c18e938326de054c1f2936b0aaa0724083c269083d013e03f83b1075e2654182807f07660ebc00b8a8d073e0ec4263831d0ad617dc1b2860f0c1a442420f83e5009e04b43fb85ad020e27da2b5c07f07660ebc2fb8305073e0ec400b8a8d098e0c749c1936f0ad60f9430685568b5b09e42acce831f390c769c181f903de102c0918153009e0c72263c017151a01fc1d983af27060ec41cf85ad03f207bc2058153009e345c18ec66b0ce215646088ca9098e0c722b5c36500fe0ecc1d785f70c1e15aa2d6c365026e01fc1cf83b3075e4e0c5d18e51076232d499589948aaf40f42ba401780fe0ecc1d780170c1e17da298cc5f1d7914466d081611cb5131e19f843b0276268c36a89aa8877286c36a8a14867f26f436a89c4863b26a450c813b138508d64d186d5135101b623284750bf9005e03f83af07664dbc00b80690b7a115a00bc07f075e0d9419f841f00da005c116812b00fe0ebc0838365083e07bc1d9856b064e187c30e86550d86013c27d8510809f4dbc42793810ab5005e1b2833f00fe0ecc1d7841f03de0ec42b5806d26de0e7c00a801701ca053c027831d0b5a00fc11a850109ca18b426386c30aae156468c4235a4e234147fd9234809f01fc1b2833f083e03941d89271020e04c4027406d867e01fc1d983af0bee19d403680e5046a14c40838309009f10ec02746758cea099c083467584da01fc1d983af0bee0ec497e82ef07ee0c14220825d067e0d1c123867519ee32d401988019c9a021233aceef1e364c446c1456b83f2107a298c2ef06ca107a221c6830a7e0f7c2b5437787b20dda20bd2eb102d07461c992f280ff074403f83651f9d0e96443884900550e0643e887f005508e640292ee80ff074403f8a6b202506164d0863f135102ee02c80a280ff02ec400818500fe0e941f28a8d07024bc41b28a7d23122a04536823914fe29a454d8a8915322a4429f8a49082d08e65368a81017620040c2807f074a0f94546838125e219d42218a670a62271c11c8a9288874bc403f80bb1002061453684430ceb18f43248a8a88874bc41c08a8d074a0f9403f80bb100206145408a6d0cea266c22189a9082e26b233aca870c92110c33a4531954614c454a8417153d29b61b281d114d92a060e8822a882f1b3c20b4a7d80fe02ec4008185132929b632a832514d704ac20e4a498c7e191454f43dba06e0f6a0c2c1f5030929068048a3f86ba092c1304a3786ba48ca400c3651002476496d912f0d61200603f83a507ca2a340e8841d03ea07e41b2812b25620c940228655011e213c4d189ab1002271e36a86cb154120062218f828a632a54535853f154502ee1d283e503a20e0405d84670a62054a05dc1d1017614c60fa841c8177074411583a507ca01fc54680bb0887268c4c8853f135902ee1c083a507ca054c0a7836525f60c9432f865525e202ec2988343060a4ac4221901323e601fc91a89a9134626ac36a8f608ceb2a4c53e8a97082f19d440083da80ff074403f822b83f2107203fc1d100fe107205ec2b315a101fe0ac83a507ca0d0c20b8a8d03a20e049788365060a04ac95883250cbe))) (q (q (ReplayFast.packedGroup 6 0xb3c5d9431b857a00c440642298452313c035833b0c5209fc18d84bd267201dc24e84d88453313c035833b0c520cf20a3cc4f00d60cec3148229028e0cf69ae827106fd051e0c38c4f045201ac19d8629067a31bc23e827f028e0dfe9c8909c867b08a42f1831b830e1884627806b04fe4e442bc42cf9702313a114cc4f030e2e046314187989e2e2c0c38c270451061e0c382299f560b3a0c3c26904520204035847b0972342c25e8487093e158498281871c4a185c6518bf506720cec1688e25067a072418d8bdf178e0a0c5e2431b993201ac18d8bfb03362ab218dc19713210c2e24f908e860f15c425d42cf8272322a11dc18f0ff508a6114823b176d0a0e35c83ac830f0ce419e8307061615cc61381c902ae061a11dc06b06720cf4183830b008e120c645800d1f9a023c14a823b0ae649040c484b91a1612840e48156847701ac25e422982722edc023848307861cec1e241d1815e04fe10490cd00fe1b943808751013604fc14541c783e602920c2c03517f101ae0358d3f00d6184c645806b0c6618840c281d1038e1cec28281390e761e6c1e181750bc612a43178621060a1ab4114823b18e62fa461786a1252108a60ba82290b1a2dc2114c1750bc6188431786ad060a2dc45ba8b9516d21a841878b32838f01ac0c281d102ea071c11485e50fca1bf48e68b64845306140e8817500d6071c2c68229174d071e0ba8139038e06bc5b241d180d6074456f8c3e83a30744114d1cd0df61bac83f8bd883a307445ec81750fda160476441d1830a2d920e3cba715ca30ba0c2c1391f5601ae035851106720cec164928d171501ae627818517b2144419d86330b7e18342e085b300d6071c2a4862d23b607441588c4309364aba0e8c2bb093618243f4909520820c6c5d09167174d071e288860d0b8216cc0358b9517260aec24d8609038e1fa45b2904103a21fb45b8916716ed071e0e3881f17e22dda0c2c1851715071e5b8803120da473437d905d0fde0b6c366827a830b06145ec82290a22183494b849b038e30cc6418c87279a4b1c7df8c610e9e1f743ab91db0fd20b6c2c0860b0d9a17aa0e3c22906721444306833b059e4a5c31a833d13aa27cc4fd82a7088e11fc4fa924109f504de8a0813725150616035803f0c5a3fb42f78185042a0cec19c82cf0c5e18841978307060a173420c86ad038e0a0c55b8b0f162a2c6c58f834f0c8e0dfa141c307060a10ec1aa867716262c645948b2507161904141467786aa0c1c182867716462c5c588824d071a191c2644677860e0c1436b87631e8e0e34586443b956a2ae43b18aba838f071c16a843b05762f320e3c3390c5e1b0c1838305038e2d1c5988b4916762cfc565835d0c760dfe1c88283849a13220e3c1c71446092c183830505062cb459c834f0c8e0e4426442838c7628fc364874b101619da0e3c307060a2afc5618ac715920e440e3418580d618b401f8fed0bde160410a85110536207c1418be1030a2fcc5cb428385062f047df8a28850709945f88f5a84530acc15e8bca80d714442e485cf0c1a0a0c40f830500d6127422b91ef04520dfc14d869a86ff0dfc62b42298a2217242e9860d00d6127422b805104ba0cec19c82cf0451180615d849b257d08a619c862f0d860acc16c89ff13f628043ac860120824afc5f08be30d92179a035c5110b92173c306828304f20cec19c82cf067a0c2c0358b73056620dc41a822913a91a6e5e58c4717e22e92141c33b065e0a0c94b91db067218bc361825d059e1cac34d872d0e6216345e484d518651cc65e784d518c11cb65f084d519051cae6158c4718ae163434dca4b13f2180c527467b8be21b2449643d5891a1f743e087cb0fca1d7437f82bb04f645ec04f82db25920f5469085430ed21a243904675891a1f2c37f82bb04f645ec04f82db25921a0c1ea8d210a861da4390462d807e4f5a2cad2770aee1f5c3e485948aa70fec16d45118a22322a29ec7dd1f864b1a288c1750bc61852274d09105ad135602b8495258110ee18383050e620c1c182838d072a2af220bc5e520863ed21bfcf2f0c5e188419c832f060e0c1420c86ad188a1a840728d22867f215c3688852863b3e54918431b810a47340198c2e84cb17943ee87e51f861bf46a5808484772e441e18c58846b060485f41d1808a4f5a0c2cbcf0c9a2f220a0c48f183504de0c082a481cb283c1c58a1a81b3154c1f9810f06fe18b427d407f8e9e08243ce801102820a2a00bc07f075e0ec411d8365002e04dc07480d904ca0e7c1d989df132a27b44ec89eb063a18fc84f81d0802f005c03f83af07620d940c291b5011a03947f9418580fe07bc06c8265002e04ac18d850107660ebc1cf83b1081648241c48185046a0c764f6867513d508d60e685111d2a47cc0a98fc5063906160c2823513550c6e00b812b241201fc0f781cd01b209941d783b1073e0ecc1c489950636285450c8a13136e10ec29e85111d2a47cc7c1431b863626bc4e189c5067e0d7420b431b82760f6426a84e90636291a26aca3d06371a1c09d83770eee201418d8a45148e27441ae863b0cf10c6e1ec84e9139e28ec51e835d0daa19ea11dc131047506164d08993135606144d4899b25e64b3c51b423b8f6a01fc396831b0e56005c1d783b1073e1ecc34d83e50476007426a423b847601ca34dc3650eea) (ReplayFast.packedGroup 6 0x30547a34887892a429a354c5a30d511cbe23a8465052e1cba1b8d1bf06e121fe098921490fb10ac7b74849907e2124214842b10fa344c684487d80320084812484988ca11b495a48358302483a40bc4291eb920362b2880ba4e6201699887a68757009c0a883ab02ad06860d391f28173068405c4801891633023a8c1411c811c9e3a8872702d605a469e45db84fe176a174c2e900ed1fee30082bb00023f1a3fbcee720b51fd621287a48faf031c277477986d20bbc7fe4763853641423a8d3af1ab10d9647786d711d909d613a803f00ee30a41b2823c8e4f1c9c7818d7e8e4f4ebc6a8471781f60f4c3b342e387c60b8c20f439986a2030c32383990fe90cae07f832a8e2717cc850464b845e49fa30fd22f010d05be0b792d68aff111c68645138cd20cb43df84ec89ef385c0a08d48833b04ec0ce44f38e2e046a0b7c7790e4e05ba277c35125c1136e062900e899303240628860897f38440a084bf1aa51316325821b099112fe0ad8d4287bb0d841d7841887470a54945436f87a2092c1aa914685f31464289867d09dd079608981e485cb0fec9f942878562088660d800500020a1c7ca8fb4823f4a34128933481f3097401e85cf0ba609b42e49297266a03e4945847f22820a941e283ab07820eec9208389030605ec0e1811f0442381c6f093cd1ba5088617282f906de3b540c889b9138a26d44db89c308021a1c110436f8d6639c217cc2f9044639ba17cc2f906de4f34753436f832226e44e289bf136a270c2c6876285f30be40c88c5485f34f3475042e59d5a10941728f231c6239d424d90f685cb12547958e7921ee38d208fc1c3059637c475e8f1b056227c44d98401032e3d8207cd335252e00f407c82e500620be41b793331bea047c6de436f9e2e197c6ed42f980624cd49888bf11d563792172c2e51dbe3b742498033266a2e0c6e442e5807a3bbc1598033266a0b9408f8bf11bb10b960198e9d225236e208fc401100103e601e8d69023e03e46b782f9055e0af49468d2881f30acc17c90d71b1203e46a9411f9aba35e46d392c7056603e620084e8807b15cc25e80f90c1a00f207cc5731d1100f62b984bd026201dc01e820105de1f5c1b7806b0fee42a490a8071007e0a9c25f846f05ca172408f80f9207e13dc6ab411f826215cc25e803d040201dc1b7901881f304c403b820103fa01ac75187d7039a0e8c1d883b9207e1b1c34e85cf0ba6355c2bf8b0101f213cc31b8639098a279c1ee811f159e2b5c56d8a5f049e0d7c5f343dd87be0f7456a411f93120bf41a8811f0e261c6c3b3880b049e19e456944c5954a2aac3018aa8807b15cc25e813100ee40fc2b981310fae01dc25e806b007a187c0878d57021e06c427d85c9252d048e78d91071be100f60878573097a01ac09880770fae136c2e98519098a1fec27d84e5036200f409147318ea21cc23fdd0bb09c91fde2b9846f097a0d0410083e7207e1fdc26285d30a311fde27d925d0ab51f5e33893fe88df11bc23384b68f6700c43c9c48f265919d68fe91cc8bef122c2b1932c835343240b0c1a9265d05060b085f7028239e22fbc16102ce399c7d58cd8828305840ac81671cce020405f81df19b21e4c7458c0f181a00bc3d985f7010a1bec379909520a641743f786ff0f52050473791671cfe010433a8e85091212c42b08131064236d48c6818f20420fdc208840b05ba097490e467598163b1c6da85e704f649cc365867482834fe40a047b38f6639bc01f8279053a1f262d187b59d063fc23d9d1091cfe473484a8c650f523a148bf8e9124e6158c74a4141828236d23c9c16702c2399c05f808102b2077c3c98cd88f371fa48584793981e3034098857300ee07f4101825d07ee104c20883e51cf242a4038803f1cde39348e6400b8dfe1db4005917a8f1319c43378452893b183424e91ce8eeb2e6c2d9848d27810cd623e8fb286630cd419881c88627032418947518ea22bb43648aea8ea31b443668b068e632c2c57786d7161104f609e876c8e5f1a9c2fd472d8d4e0a8403646a98d4e0a7403646a78d4e1aa4560472b8cb60c92070c0e1256106761ec9039033a1cbc3bc47158ada3eea37ec52d02a1074601a81d08cbf0af48b5412184e204846148077047a197c826431d891e0af4406800500020c7414346e5857a2efc9184171a15a068c0b8846f20550dde34383768d3711743c6879124061eac2b093a0838b2f440e24677894e499a2d0c5a1258d18d63d486338e9e4b1a1eac2bb0fba1f9482983d50f821d743d7827b05b61b4c939462d9f9a390c85f462988f610fa2f7c8e3010917ae81a80a48af30114047454988363fdc1f081528a5707643c491dc8a230fbc871450586ce195407b914e862b0c5438a832a89b314ac2aa43bf877e3ffa25dc3b126cd049600b836b024a3ff207ec65501f905360a69044893f19541b3832688770ecc20c41038206005a1e2c2e92599047607f84c1018e13ac7fc811c878709fc95443ad802a0542091c12300ba016c5dd412380e201cc136812286ff0a643ec433b828e2e2a167c49b0f4908a6104858d1f7a32147dc879307224a120a3c33b0452051c627826906fe0b3c0d7813917e22f521bfcc4f067609a4114814702ea2f5419ecbf117650cee62781870c66188419d8e7b240e15242d885bf00d609fc2eb42cf8452)) (q (ReplayFast.packedGroup 6 0x12ee36991df117d0eae2148e3917d21a9a1acc0df0156477c1d5813d01be02ac2f180c1085e10ac25d85f104d623641ac86d112e625ec31e8577248a164225dc47508ca17e42be897c875704f406f80c10bda0eac06f80ab0bc610a4216866d07e21a348e984bb0b2d04f609e854d119119ee1af933c8a9b04f406f85f1125113b62238920897749944c940df815604f42f180c101be268c21185bb0b9e1724396874d114e24ac33d8925125a12ec7f786430aee1b5444b85350b22248c3e7854d0f722484223810109d9229e06080df0846268c453857d115726143668982914f03e4055897701bd2246214842b1e2e0fec79940df815604f42f180c1085e10ac45588bd102e23bc36c8f89117222cc45b85cd0b3a3fbc45688b5112214d42a686430aee22c42c8844702021f3c3dc84ec815704f407c80c10852008423680df1156229c46388bd11de1b64459859d0155231e06f88b901be17c445240ab81560b5a409c69325c519ee495892f0cf624a22bec6d70da2261c2f8898081bf04f406080df0afa2384409842306c9204e060881311e219b4353833916c1204e36888eb0ba623b22bec0df027a03e406084290afa204c463866b0d4e0acc623481381f210a4010846d0cda204c35380ab188e0ac45e748c7918e24a449785c90c06249a463c8c70da225f42f888d8918f26042f888da90270fcc5b0457d827a03e40608429004211b421182d7015612ec27489830db61b444b3859d130d13a606089910dae1b342ce898489770304496892b0d921b54497859d1245037e09e80f9018210a406f842306ca262416b442388ea11942e985d10be90b5e78d82b11be1037e16b80c101f204f406f84650032108c04842a387f63c6a06fc4730852008423680270546266c4d188c911b23dc436d86d111a2236c40a80df118e055c05584bb0afa3c4c6f393331af5108e2f8885085af04f406082d710a217c441942d78b4611d423285f50ba621f209ec0f9085220b41b48995134604f420c841d07c20b5c13c822f19f6215441d839110710b5e23280210546204c89881f5242904f6416899513460fdc07c84730852108c013842b053a0ed41d0815509d23b747758e6913520acc24982d711be21e409e875689d3009c416899513460e8423983b502aa03e4214842b09d23c5c7398209135226ac4c48dda9357124c02b82bd21ba237c09d887893530f8c71d44e987ee4b1c15984e8934711d423285fb0b9e01b24cac82d06d203e421480290032265420c83b907660edc65388d700d617b43538245189230c49888ba8933711d423285d30ba217e24cac3e307ce21442f885c911aa236c30188c2932705d463149918dae1b644b2486390de1b5c4314989804211b4053497787e238ea49ec3331f9d23be45e86cd117d22ee336868d158121f642a88530dae20f21b2c36511c1205e40b88bc9093174411e474d8e9a25e240bc8ab0dae22ea3a6c9770dae249a396c91d127a1b5c49f46e188ea11cc1b68aff083516ee4bf897d0dae24a225ac4291a0910e64b1897f0daa25f21d5c9810da225f2112c8fb0da6241a0a6c9810d9a25fa07cc60f10a10306060883281c300a400c8021004e2112060c74d1a3a030400c80f90952038207cc81710fa31947bc40e1994632949808f78818310ac7b7801900420eac06080e11f5a3322070c0f9102e44cc37986ff0066038423280571d2e44e48c6818f029a12d474c40c1902e03841d582970dce300414791330dee1e4437d873f0de600cc211802108563dfc7828d131c0608242c6843904fe3f8c02b86e1044a030472a43ab9e5e38248878816829b11cc1d540e181c23cbc42886130299038642882d3029a038430682a8829b21f47bc814d1092038439685bb1e5e3d1c23984290042009c4778d891bea05ac0438d090de61bfc5f5918d1d02063c0a8827f1fc60632477c0e1180236823a6c0e11b411cb607088490852357c76088ef235e37020a6c8491dae21247a38c6d029a3cba2ddcf4710920b4c0a6c3f9083a20f2070c14d01c23de22abc4650032024207cc8491dad038668e80e11e8e0e8c945829b00324b7c214802108da482c07c807281c30384236908c81c300847ce914110924a2c2ab92cd1e5e038460a85bb1c45038640b91412516155c7978849259a1cb4187838900320084236920b00e201cc07085cf11e623f41fc858d1db51cb68a088492516155c9668f2f182a3a9a2abc01900423eb20a6c72d1e5e0064210872d1e5e11943e6814c897723241c588c4829b1cb4797884908ca0064048808f052a3d1c2ab814d132220ec41e84bb1311155e3968f2f0e9a119400c8091052a3d1c047882b0aae20ec4ca89931079262641c8391131126560e9838b1335155e424872d1e5e1d34232801901220a542548815132a155c41e499b904a038441c499588ca0064048899385da21422abc82b08e600a400c802108da009c0ea81d3108a155c412499188ca0064047814d10760e344c4c6b110a91d363968f2f095221242158ecb1db61d340308dc68e9b0af442484291d8223bc3968f2f08ca1d343e68ea68e5b212476b881710a21cb425482d30c29238e232801901220ed4047472d90920b4c4718849027210ac7288ca50e5a16047b7848908ba412c01b8e5a91df2124214842b1d96117476048e3883a) (ReplayFast.packedGroup 6 0x1b442be85a702b202ac232842900321ac43a886ad1026023c26348138b4e056423980271026055440bd33f0d89204e0ac8465085200643e7c08f01bd1ee644a80c911311ab64a880c9120d0ea632d869307521ab2396c0c10b4e0aa4495872d02b202ac214842d0d621ee432c84e50f9e071a3dcc0ab0d62169c3dc87cf877a23623dcc94d02b20064013890301ea03243a8c4291c811cb60ac84290032009c35389650cda1a34396806b1582196432d80f5129a240c3a6c0c91c810916014801910920912396c6db12f91a9e35389690da22592353c6db0da6261231ec5bb102e173c4b886d712dd1896367892e8b4f169c2fcc2a91079175601480190b9a174c62045a790a2209c21480c10156169c22885d507760a8c2fc828f1e36100475e817f053600a400c8f5b1b06390482b85810ba6090a151c2a3018117e621480c101563bbc2fe86d90b2e17e44b1896d1202140c4ab821b1172172c49d844712e917f6214842b1e9517e6055859701821b64214842b1e963bbc2e985f90b8e17f410d88b3116e22b42238503116117f647d88ff11ea111c28188f88bf310ac2148f4b12be171c4b589370be7111c28189548bab17e42ea85f308523bbc055859700422294312849f1fc634122fcc429018202ac22886d90dae1a7c1548029003217e462084bb11b200a400c8429004210ac8fa85c312c625d4287850321ce3f7c4ab45f98baa17ce2e988d68bab030436b88d88b4f209c42a80ab0d620f04419459f804211b42ce80a48b2f10bc21486510b61164621784290b6217449bb45718c9e3f922a8c6530f79153628480ee897f10a406f42a9855221421dbc3b7106510e61d98fc087330c2c26e432f88ca006404742a985520e641548439096a10740608473004e20cc96683af07420edc0aa832e887310e425ac2ed106510e6154839900420db4083846d014e174c2e680ab085200a400c841d05ae3f84461439988ca00644718091066f0bb420e42a98156119400c846d10660bb415488e3011e40cc25b8614855320cc055833705da0aa401485cd0032174c7f04337906602ac19b86b107310c5607d831487330cdc17680ab018211942148029003210b41cc843907ce406c20c83dd06d60aa47ec82a50486169c94f439988523d6c00c8021045601c442a86a119f50cde17680ab08e6009c1d783b507420edc0aa8615081603042148019004e20d419b80c108520064013857103f21b1c07680df111a222c364888e866f0cdc80f80de866f223444586d511090cbe2148019004e214c42a88270d9212fc42b80ed06d63ff2163c5510d89071e00c802701da142c07a40f98c4a229206fc7511b0502ae05580f9066d02ae055832f058e037c07c81c713120f8c79f8106838f03041cc81c7087310e425a89690d92259a25ac6cf0daa261a21cc983130a1b2c4b241c7804211b40e34399804241dc26e433788520cda055c2c701be02ac12e84290be217b42a692dd0c4a3bba1a3d3f50f5d0cbe163806b01be03e4214866b06da0cbc2f886a72246262416b88c2865f0b1c335806b065e19f4560432f858e037c2e6847508ca17f41b680f908e610a4010832f07421a747fe84dd20ee0cde16582d7106d0b1e06f80f90bc610a423682c706da0cdc19c8993261e107a19bc47508ca16442fa859f058e037c1b6866b0bf602ac12e80f908e62b0419783a10d3a3ff409e84b4865f0db423a847310362bcc20c42c788ea11942c885f50b3e168c06f82c701f203042168439065e0e6419b83470b2d0cde0608439066e10747f381f90ba90e6606f80ab04ba03e4214801900420ce45bb841f03f201ba1a3c343068e0b2415988ea866f11d423285fb07420ed41d780c1087211cc34e83e7083e07340fc81f312fe24044368889113e03ec1cc432f88ea11942fd80df01f210a400c846d004e0cdc197836b06c22b042ea83b50542104469d80ed097e22222eac0c1087211cc2328019004e107481981f302a203b404781df1111164641980df01f210a41db859106da448c4c482d711d5164607c80df076e24f4055825d0be610bc21585bf0ba915f632c84e48a9b00a400c90f084d710bc215826a81bf037c41e44bb9276173439640df81be0b1e07c84291e35037e06f80c1058e0d621d5c38b130e1b4c4b3438b8db21b344b4435990aa1b3442b42c78182037c16386d910a90b1e01480190042009c42280ab05aa03e42ce802108da0294165883685471b5c42942259322260c36d896681bf02ac07c80c10852037c11282a3058e1a9c6238401182d0b1e624840118310a8e12e813c844b10a45bb8b790d4d037e055825d01f2030421480df19f63c4c2008eb3027b00640108ff081bf03e40608429054502ae07c85e3018210a423680ab01be04f41ac866b0c9e0eac163850909fe47444c986a71582204c346822509b20e2c25d88b28717174c2e5838b1e861ae44c042c787560b1c45785d312950eae3358029060a1a9c8a785a3075614142f888b887572d044cd42c78cd6153432784290756174c2e582c70afa2b043468981127625d4369844712c6140c4ab457d988e0fec62c42c784a2178c21486a70672264c9b182c68a9b10a42158c610d4e22421c5c389071622444858915088e243a1d5c66b0852006401388a9097622cc287885b01e6031c1d583fb1c5d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167436386810d3214d428785d3039e03a41e981d7115e2524433894303a624320ebc433116a25ac43589551226074e1aa824d01fe111c17f8512839f22b4498893710ca24cc485893906aa093432280ff0cd2130417f83cf04ed067e08d80ab06b224ea08dc0c107ee10bc21685d10ca2170c28785cd029a252c45c886d12ea140c7f483550cce09344ab8917098203fc17f83cf065a1efc27584470975036615180c10156046c06c85090b3a05342e6816f928225cc219895081b3030436c842b07561a3447380d912a6174c060868d11660d5412582d50b8e17344b0895f126a111c2dc87db0e96098a08dc2a301821b6408d868d11ce226c2e988b305aa030434683ab085e10b42e38961126a199c1bd850d0ca621a47f480fb12220bfc1b7411b82360a8c060842f085a0534475889f0a12140c1e8894b12ae19a40b7896d0ba2194445c850f1fd20d5412582d510da245c0e982ff071a1c5c3c1416f815610cc49d411b8546040641f85090156210421985cd109503a644e84331131032606086d90dae00640138159072e032405f811b044a190416380e901da21bc18f835703ae246408084e91141040607d837709e61dda074c15901821b6408d82250c820b1c1fb80bf072e1b5c0f888a1039e05bc1e980e90a02240c166895905fa0d3497089190cd204043af87610d321b143b387290f0a1f4c29a819f08060ad41b2416f839e02fc1cb81590032009c07a831f12320f3c09d816e8237046c286850f06f624d208dc0bf02b203042178019085a009c89280ef0a1213fc1d5868d10d240fc4a98fe90b8e0d5c0eb88b30cd203fc4888961049a046c17f83cf1f4d0b3605f839702b20064013890301da0d34970875f0ee60ddc45081f187e607c47c940c981920b340ac80c1044a1904163866d07ee16ec0358397015610ac7238e3d065e34f430b838b1c521aa472c81af1c6a443c2cf8dae871734f42158e4701820fdc2dd86d701560e2c72c860d06250e2e10a80c10c820fdc05584290bc606bc2c68e3512de18f416a85330fa60d92166c0c9059a05642328019011e34f21bdc0ab01821a344a285cd0866257a1acc96d0866252a166c0c9059a0e5c0ac83f7018200640108e3d078e0f341ac8ccf06f6387c2008fad1c690dee0558ccf06f6108c09e437b810239640d782a686b310ac72380ab018200841478e350802443c70f8daf20ee1b141ac42cd82b219ac060847508ca11b4182865501fa12fc5608d3b0c2e0b341bd868d0ba604f4667437b8856391c05585730627319472742cd88ca056425f8d3c81930564060847508ca11b40648305054619ac2a8865501fa12fc5608d3b0282185c166868d0ba604f465a42cd88ca056425f847508da03f433583050caa2b0469d86170282127c21480210856143c2b990e7062603141668930862710a421582cd10c9032606086d906261544154850f11f603244a243138dae0fdc112890301860324431850b12990aa626488f70186219a06fc94b01922402055c0c108520aa42d3831309da037c1bd80ab07060e2c72085090d590e2e06080ab0bf2169c1bd80df0d9a24141c586a710e10e2e18980c109da02ac154850f07070eac497892d0d96248a055c3130c9e0dec2d38159015611d42328429003211b435886ab1a761f3a1bdc0df0626169c0ac8019004e1d3206fc3130b4e056415480ab018211cc23284290032009c1bd83a902aa1ac41de809501be15f41c188c90da623421c1c019004e143c2a6437b86f603042768571062605342e985c708520064010842b130e24fc4bc86d312ce143c28180751fbe256a1bdc429018213b42b8847508e60c4c33583050caa2b0434e85a7072e0e2c79a837b070515c6189866b060a195456084ed0b4e056415480ab018211d4232842908da24bc49686cb12460e0c7ad8d3b0d423cd2276c3130b4e05641548473085e10a42168027085615c432d872d0caa3fa40aa89090bfa39fc494813b0b8e225c48e892701b213b2396c3130b4e056400c80270e5a1d3697280f48e5b0aa42b8865b11e624b418985a702b202ac060842f085210b422883c71fd2194c3a6891e8ae30c4c05585708cb70c4c2d381590032009c32d872d0a1a03d43a885a702b2006432d802706261cb428680f5085224143a6894e8e5b1cb42d381590cb6006401380ed0ea303042d383970cb6056415484291e6a204c1e684c71d7a0a542008f1a8e5b169c0ac865b0032009c0768871120a1a9e06187508cb70c4c2d38159018211cc2178429003210b40108027085619547f4815507061a342e985c70d4e1cb403a80df01de13fc32d895b127e3f7c4bc472d8b4e056419746a786260304214842b0a0e196c4ad893f12f2111c7a5468d92fe1b644b1465b8db217f44a98935088e258225fc49f256e03f21c1c3130b4e05642328019004e143c28480ef093e03f495b84be8627030418982a910f90c7e217842d07060c7c7f442c788e6009c0aa82c702a1190645586d70da2261a189c72d062602ac15480c10d620ef42be86d1119115f6182865b11760ef446d43138afa0c4a312c66d0d1a01ac560457d8b4e056400c802701ea196415480ab01821aac0e3868d0d4e189449143138b4e0aa40558429085a206c47983530c821ac41c491e710061d84189857d123d206e0608429085a) (ReplayFast.packedGroup 6 0xb22079c06b0112032403680d9015603cc4c2816f12e622fc31d80fb020e23c41258111120e1984074841f023b0b4c80541118436044408dc50b10e50446520867a81f725cc4c288bf06d60d8443989070cf6086c40485d90e9209ac51f88f081e703cc064806d011210741c480fb06c2214c416884b14e220e2079c4b50191022605580f30a12022407fc5cd01e90226079850901920db4335806d01b202ac04486e108360ce41f38ac10ca205ba044c0f30a12032406c80ab01120474518816f12a2241c2e885c30a06143c45f897b12ba21cc1a780fe811301b406480f306da3ff433580ab05a60cec39781110a12046c16f80f501e603241f3806d0ca216448f282c70112209a08dc66b05a60cec39782f5051e165c07a41118a1202ac2e880f5909620fc219884081e7214441f80c906da03d408885cd00d619ac064806d01b202ac23a847302de241c32980f30dc50446064806d01f712d47fe40f581920db403685cd01b202ac07a84cf086603ec0b740f581920db403685cd01b202ac07a850d02de3ff417688cc81eb03241b6806d01b2044407a88731ffa0bb442e41118b9a01ac33580ab085e1874329816f05f23f6a07ac0c906da01b408385cd00d619ac06c85d31582171c3708389105a03d44b980fb9ffa0bb446940f586a21314070c24b049a23a2063c19b1ccd02262328019004e142428780ef097e185a036c0c9029a01b4284808901be031c317856f1fb5037e06c8856818f104c205838903ee009c28481f908e607cc0a8836d0cd600842818111069609241c3883b018e0f7441940c7804e0064077847302a2031c44a886110f6136c47b40c7804e00640778465011e11cc0a880c709ee04ec41540c785fe220443a885911060f641a880fb0fae19a47d4408983ee009c00c81f901de1194047847303e605442b081df01c101b60a680d908e610b4236842b00da0d0419c83e707ca0f84074840b12d2246c451855b0caa13ec483895d07223662036c0f5029a0db420c806d00d602241da88d6811301ac3108305003228743de888901be2fd2036c0f5029a0db420c8019004e214403683b507ba1d3447183b5029a154401383a108e605542e680ab005200640108089074a2204219838081131194236842b09ee12dc0448141055236546c681ef08ba1ee409d890a8113391c1898d3c80db05342ab85cd00da02ac010846d023605640fa81eb076205fc052824511a22314469885d1126191c07d8551119a031c2198429085617fc01980890de61e5c3dd8daf2472391a08dc0d9029a03d42e6811b06da19ac23a847300520064013842b079619542e985c7158204f4120869d064e049407788d5119613fc2bf88ce8237009c46d8817023503d606c80f513020b4c19d8413081a05341b6866b08ca1b0c3638fab0732067c1188623035602ac060842b033906ae23a8465005200842fd85f505be170c12d419f88e611b40d592f6833b24ec0ce86a11a3506767258f4081eb0b4c19d8413081a05341b6866b01b211cc01480190042009c2e682ed05ce0bbc12085570a0a03d40ce81eb11b6171c40a825b02ae0d2c08884ff20e9067600c8027223a067440a88da833b11cc0138155033903d60a685cd082600a417682ef0a0a155c0f781f5029a11cc00c802702a207f428680f5033b077c43b40c9819220f20a6c0c9107a030442986d501b200a400c8021004e211406086d501c205640e68473004e07cc0fc81511056215c412814d023620ea0a6c0fb0d0e0e4c0ce853509b9038607081f7104d046e1f3838681b3036442a80c10d92214a079c36107c20e7c20d40e988ea11cc1a183e10dc5036635b80c101b203a4079811b023b1424182814c8237030407480f30a12252c05589010a06143c4ab893b10da0d641a885c312ea03fe223811c81e725fc365896281d3173407489710d6e02ac2398019004211b4215893f0866253c0cf85c70ba6143427f896712f201d44ad85550a76111c68740e98b9a01ac06c86b701821b2c074895f0a12053428785cd11fa24dc284894700320084013842b10d603cc06385c70ba625ac03a85f3199903a606086cb0d6e19942398019004211b421580e90236067c4a2850d09fe21a42e989530aaa171c459807501fe25841ad8447049a49dc5bd8d0f0fb61af43b8419f80d6036435b8509029a143c28488f7033e086c0e7419f8a12140c4a185cd033e073e2e988ae833f00a400c802108560974121807519de111c2e38948823724d4284893081d30304365806b01b20db435b80ab099e10cc49a85c70ba624e4456814d11ea03a4281893281d3086c1a7824d01821b2c0558433126a190c34184c102361bbc3a580e90622097c432838905a608aa0a6c66b08ea11cc00c80270a1e1954560869d07c20e7c8f280ef01f9046e2bb86650c32180c17e82ff11ca23d448582e7073e448a074c0ab08661bbc38d87d70656232c1c481cd066d036635b80c9015603041c185091252247c2e6892508662472064c0ab01820fdc06486b70d9a0e0c320814d0a12173449f894f086625c2064c855018210bc21586d901920a8c06c80e9110a0eac3468f890fa617344b0861d0d32257c2e9891111660e341aa824d126a0dec26288fb06ce03ac19285d5064d03a606c82a30156142408d819f04d605bc28183f10fa6)) (q (ReplayFast.packedGroup 6 0xa86254806084373b8c5e98dd283fb0fe440c41d783ae07f4884821b1b0509ae31a84b08437038c09c91091e363bbc10d8be51be1099e319870084374424634803b090a01649f28d8b1c324b7c0388e4104da192c79a916507f20c3c1338a0483fb075c65a91051a09075e07181fd0436122413581d71ae909ae13580e30a524e343d386ff18a6117415091751bc10a8609c84a90cee289a10dc4891ad23b8c2428bd3271e374c3d78e191b164174150825d24de3ba20fed38d0f521d3c67892c719ed076e7418e1a81c7038c76241d3a5360b6a0cfc5dd0b52413c329827f187219fc28690e717863a0c147832481c7074c07184a9033e0c746e040e383a6076c071831d1b75038e0e981db03fa038c673821b0bc612a4750934d04f216a48ab850d22bd086e8e686f30ffe37020fec0e303fa086c66f41fd83a6038c0fe8ce90f5a42bc66e40198032144212bc01904ad040e00c81028573006434742b5803211e206bc01901ad00ae00c802a83b7076c75640db8032010413c80750b52413c06d820f042216fc86541db81c6074c6738059056a16a413c915721ce0ae436e850b0a1a140423184670bb216cc24484271c3e00bc8d381db0df63b4c3f78fd50aa90ad63d68ea085532eac1578bfc854709c401f8f9d269201e400f8e6d1d0509de14e926284d712240eb42638ffa096c380425f8f52096e84a874f0bdd093e13882690526183c2d191b905ea013c7d2424b80b20ae2124d27f0b5d074e0e98d5881c7074c6ac8c651d7901de13f80e300ed091639287f483e30ca450341d399ce074c0f8824483930c3c0e441f19f9a0a549a28eb71d4207c453c80031c3d072693681c9140d000e18790bf02b2120c13f86dd00ee497c2c08113099e0aac35a800283e3120c876862c83a73b1412281d303e23ab2122c1d31d8a3af4121c45d047f45d48db923c8473158c2a9822ba0f612c20ccc2bb20de1bac7e1874f0e0e1dbc3ab87e918b645ec893852505b64b2430581990ed20fec39042258f521e9c3a786ff2649074e0e98dc083e3422c5f28ea083a72d440f881d3091a339c7628ead217e3f342f1822502f6422c15242259cce089414d84270272309475092a30a42499c2538ed2844b120c876818883e312a40e985e3022a3af20e9c1f103fa074a10dd1091d6107f68848ed483e3074c0238cdf19d23f4c96f8cdd19c208241728cea83df0dd410487a90f4e1ce43a992d3043e07ae16a839a83a7123476284a903a607ac7e98c771d7d07ae7568ea11d7a075e963937d271d074e66f8ce919c63f4c9c7863519b9073e159923d073a1ea4820874f0eb6179a0e4c4df0651071e9098dc2835744bc242829921de09cc75c85a30bc206aa0dbc3fb27d106ae1df823e833f09a430d419d85662bc4858416f88d63652086c66106c60c9a082c65d1d85039e78e81151bc502d600c80b5008645640a883eb03920cc4082810d224a0c8c07640d58d9a1b4452c40cf8a6a065c073400381aa000c067414da36e36da08ec1670aca4dea087d0a50191040650b89a7071e283207fc93d26a103ee00c83f104ad03e61dd80fc81eb09a478b40c187aa1792055c3970a5500860bd8ca68033214400c810101562104428806b0042196445d80f9067e030200cc019018100a61ba8e768033006407a883d0052211a07ac0210c9e03d442340f9803220f207ac019107a008436988510c4a215a014c6db10a5009e30686b0803300a407d802706c210640148021004e0d8408e8857202603ec055884101ea209c2328019011e11cc216846d08560d041f283eb1a3e20ac27d814d1085009e07c80210156210432c80f5004d03ee07c80210156210432c80f50766009e2148019085a009c80f84e481f3008401483b7083900a61698021067603ec32c88bb10ae05bc236885105de0bb4169833b004203ec32c88bb01fe030400c80f5085e00a421680270d9e214c33585cd0a1a13fc8fa863709b24b7407c80ed104a043c41c8827018638aa0b7c84701ff02ac42080f5004211d42328429085a196427281c707664b7487786b081f702ac42040f590a200841dc9011106502ae42884cf033a008421784290156214c1ae80f50cae17b42d885c1042a213407d824d10121d2413040f5899e03d2055c0ff0155043e087816e833b133c41688510b9e03d607a80aa821f14d429d810f108505be29f882a829b1514417414585660af46ef410f885a10ac08784fa827b17ac053413b9bb611746ef4125806a06da08fc269023d04761f3843a823709a467f41118b36445a083c3c1202103ee31f823881e701a40a240b1860602c2074c4972331038682c909c81bf122485340d98cde30f2064c48d104102260e68b5c80db125c63e402190aa0304044806d00520064010802710a61b54422406d90a20224064806d01b202ac03580df06d20bbc3bc85c905c6107c4c2897b11e20f941f080e90cc618ec12788a31236173c0b78661120e0d4c5f3811a81bf0224064806d01e6037c41685c101f60dac0838ffd05a6214c31d80e1201503ee2e088530c760d7407d824b023a3ff420e8361104a19e44018761071220e441984ef076a030c41340fb8c7603ec16982e711d2093480540fb86ba18ec7fe841d06c20e2407d88dd10be19e440188c30ec20ed427780c310f103ee7fe833307ce) (ReplayFast.packedGroup 6 0x8245f28df122423d6429081490e461cfc375877f043e07ac142432f808a3412119cfcd219208cc3f6432d83021d8a195c1c91e290ca60c08ca683e31b7418785a503e10c9e7e682351ed10c0e380803522e5086e11a9328808b020422280450099062601d848525be062404740458436011411f83031b6a09a466c4303a1d2056439d829100ea1224213923d0f521e9c386939f060600dc057904b0b0209cc92a8e83061a032c0898fcb1986018c68c43039b5e018c72b4045843601142f18c7f039d086e022821b186a0b7e7d58cf08437178c2548115186a086a048cccb04d236a2022c09105be3f4c7498d1b00ea3f4c72c8037015e1f34233846321d205640228291095231dc1388e071c3a3e0434d84370b021ed216fc4a905be04541818f2c85bf3f4c048c0911f56336403a81ef015e05d46788d1b225a0c240ac8cff064e346403182df19850c9e21380e883df39649038cce8123024467b80751c6a3cb47718309064e3c52048c0750952109c0488115061207bc890907726f2336402882af19e2333c67f8039015e0dd4104938683df02445a684a9022a0c2403a8cd919e2333c67f830f02c600e40f791c32741024603a8bd301210c9e1878f8b21910246661803b1b5e381c6e98485061244c40488deb061e43249e98a068627201c78d41cf8952045467b8807198506ae04b82d722d64d34777411b8626375203ac11b01021114026817d00ea44b47d58d1a80eb43ac08d8081088a013425481cf03562eb42428f2d00ea0c0e5e98e068357046c0d58d1a839f0c7c5d68d048237073c0408445009a1f8463590eb023611746498d0482370c8c134811b1a0a08a467841cfa1d60204222804d01a211746828f1b217243246f8825d09a903462f184890952109c91e87a7047e073c235811501a234149ce82c7a2423d620e7d23d0f4e1bfc6f08303236a073c163432588a23d72191c23f060737c417ecc351ba5073e22281ce85cf1b9478441ab8102111421a804c82730a749af40d19b6a045473f4075822a3d6a026c00301c6013403a80d11a5e36848ba91b701910346071908b01a2090c8ba86ff0f4e03247ae40d19be2117491e87a92082330c13c80d11bc20a443ef85ac81a3117491e87af20ba1ea43a79041008a4fac7d885e51bd608142c093e680eb0134001807501a242bc6cf40d18006013403a8d9f0006013403a8d2f1b062f4c0688d7481b7013c10887c481a309cc4608eb90c1e0a4c8dc82f507c610e203ad08b01c63f4c7038f5b254e0bf2026c00302720b9c07184a91b3a01842b28d750356178c93983030f52360c02685a9196a016406d8279209e01d469e84cf022603420d5cd9f035615949d087af0fde0acc8588da085cf422c17385e309520c0c9ed8d0485cf422c2548fd305ce3d6a06dc07d00b2036a09cc00302724c8465a40d18e1a1d3c7d8800501a106ae8578d8282730c8c24181ab095201842f184a7027212a408a8324864706ac84584a90bc60c8c253813906490c8e3e68114835706ac19143259a0a31a49334323894e422c09c8fd318e2499c683431f890a120c7ad41ab895206ac24282e6835712a463b80e319b606aa173c09705ce04520d5c4a918ee038c9d087a90f5e41743f7830303560c7c5ff8cf727d633fa18fc78f0e9e117410a8489084e33643ce8cf7171a2e24292852320de4f0467f85b51ca2333c01b9225086e19242c941c186920d0c0e090788553129c154431384523d0a188cfc3060b1f748cb85e48607018408a42ff8912117401c904a85f30acc3bd421d83fa3cbc1fe8f1483af4a64858400383ae000c6b4865f05f1085e6b4844b1b062ed45dc8057084e45ec15d83d5018213542f38701255616042c2858b043a085c3418d6d187200440588d3c85f3075c0018d2f196a038c6b482691aea4b1c37587af01923682177c5330e250b8e6e682691db90aae7788b6b1ba904f614a817b0ad502b602c813c80ef375c5b58ef280070b8c07182ef000601dc24186dd0b0217948bc87dc80ef197c1218eee800704e478482f909061b740568f2d00ee42fc3168e5902f6000c7a240ad8b02328402b8489084e08247da82b10e021ce43a7828506e643ac72c803521be0aac0088e931e8a02b4297817b02a90be664f8c9b09123d6c22e803905f23cb413f82fd0f521ebc3d3878f0f861bfc3cb84371f3e065434585810b6617644e68f850ce60dbc2b486030dbd0bf622e848922fa12b217cc05709123ed4158870720ba4d4c7c242ef85c6038c17c82ff0606497c24186dd05de0bf46f080771f9a36bc14a80031bd50bbe24182ef0db90bf601d805905f90c0e17c844b1be209a478d82b30b4209746c542ff807612a46e9805916d63bbc24186dd24be0bf66c580710b8a173c2808a511456111c51c42f9807604e42548ca11c0e01645b58f5b09061b7492f813d1b1601c425385cf0a163e042b28a4285c70b8c32f8cf085c70b8c2548cf105f2018466142f999ee341468d8483008e10fc177c5810a7a1792171c2e319e10b9e0308e0685c74e343d4878f2646346a166c4a9022a112c70342a1802a467a0ebc1d701c60a849038d690c1e44246c1803908ba09a4697805704fe122425987a90f4e1e3c3cb843721561132150c1d705420b3216fc0570dc90b3666180570dca33c2163d1751bd5))) (q (q (ReplayFast.packedGroup 6 0x134244898a8247319402640db800642bc06d8175009a000c222812302da059c0a080e3050a31a479a82790b4606f2142c04d005e0a120dec29d037a0de410f428588ba46a40264123809a319472040db82461114001829304e200fc2d1860f01b60902091c003215e01340018445050a038c06f93f902450a16026828520b642543d4802f021e4e347ae42859c82037e06f804c844f059c72c40f189c204b4078421f84f200fc09890e7243a0174208831706e107c6883804c81634fe46f8404d888a02c40e6804c817f147c3ce40b18162111405f80e28163089c22280e3008a02c422e8d83008a35d4001821f008a07c413c85a9095234bc3fe82bb0e0e1fbc9c485268163087c0584227844e01141378003050a093c65a4285808a02c422e8d82816301140588057105235d2137d0af000509b62d18e82804b00540124227888a038c10fc1f127f2000a0dccab11b6902c60228d2e800f158c7c74003816211140038003017f01147d58cb4800f02fc0dc9133016202fc22e8007212a1ea466d93a08373111407180b1017e1174373800722660b4c19d90950f524e8403191c2817f02c405f81b91dde33c413f82271c5204b4150906b02b2021c244821e844f122482d821fa12a1ea44108f0a842f37541348cf283932cf46e941b9816202fc22282df01c502fe05f803125cd033684a87a910423d7205fc0bf016212a406681cd00c202c405f80cd0912473484a87a9030f208470440cd888a038c7d582d3030e3bdc03191cd212a1ea48e19272817f02c425480bf039a01846f840bf816211140e480e2816302c405f80cc816302fc13780bf008a32d410b80b1088a02fc001938d0f5e417422e80450372368210bc0b105fe02fc21880450bfd06e68648a2b13ba09742e985f105ba28b436b8a2e817f1224058845d275102c605f80b1019b01146ba40b1817e33dc05f8ee3043e02fc113844501c644247968031189e122421391cd20da1bec37986f7212a1db46288c4d18a61a14829870f0f52146c2f2927b0b0216142c58f2b187206e471a81670162085c066805100ae044c8388de1050209b48ae82a8844f087c05f8321063a378210fc0bf1e35086684a87a90d45085e90d85e50bce1a142c2858b037202c410c40bf842e1eb405f41b989861eda05fceef042e02fc10f8cf0817f12242138445059a0b9c0718cf100b20c4c78381b9017e43b461c84e11fc604b414284670ba2145428c90950a9e0aa20dcc059008238a47be802f234e089c9bd86fb0de61bdc84a858120ba486c387904f20be146c26782a9227e06e473743138aca4efc9968581005e30e471442e7859a0c8467842cd9ba602ae24480570ffa0aec6a087010e0e4aac5cf9095208235b482e84b1010e179c34482db25921b2c32180aa842f085c0228d82842f085c2228003008a0c8465a4217808a085c6cf91091969085e0228d2f0ffa0aec02b82170e021bfc9558d6d0f4e14dc9394285a10a48347748f071c524204737426f808a35a211fc627089d07c60228cb483d7122414341cf8a424a8a09fc5631e3903469238706808b073c09f804501a20204222804d02e611ac0d5912f1c0e30b479641cf81a20204222804d18fe422c137413f81a202042228045027e01340d5c17321d104fe0408445009a034463f813f0bc6073a09fc081088a0134022846b01a204fc8458df0827f0c4c84580d1827e034422e8445010201346828131007644346f88fab035504fe0408445009a04fc0a48fab01021114026813f064e052209fc081088a013409f8fab01021114026813f008e4a0c0e881eb19e104fe2228081027e0132068c1f101a201140408445009a11ac0b9823f03a244b46f88c351c0d08fe0228081088a013423581f101a2330c5668831059a37c20f8c0d1008a02042228dd308d601320e8c173217d03460408445009a01140b980d1225a015c173804502e642fc04b832283933eac68240d1808a201c0688acd19ed03460688045185a33dc4188f2c8293441468d407588863792022c081088a013402281490466052403a81c91dc609a411f8dd2839301140a4823303a104fe2f1821a80eb01140a490bf030201d410a831f03920c7c01a8045029242fc0c0848300ea122421380af050a0c9413481f11bd6015c09f41f1842a07c2192c21500ea0caa142c21503a307442f1828500890c7e0e88045029201d418f8e3504d208fc6d7431f842a178c142c2d3043507460a4804503a20a12163cf2d1fa63b8a142d08b043f442478441d183a201140a490bf030201d410a821f0393072473e421f83a200d40228149217e060421380af043e481c1348f451c0e08241ba80571381087e10a8045064e05220e8c045029201d48848e588293011402381d102924a0c9a28cf1008a07ae66c8cff04120dd4188828a829333640228489084e052467b8cf1155e201c19684af0a42330c67f87a71a320dd460193788293052411a8035015e122467f8163061e12bc3d4870d1a6e034a0e8cd1b220a01120a4c075199d01160408445009a011473f80751c821224213832f007605242f181eb04d24a0c6f88f3500ae07441ba8eef052227641c2832513d907ae0228e7f065e12242138f1b155e201c29082c71be1052601d80af1eb60c7c90383291fa644c478d8f351dde05641878375006a) (ReplayFast.packedGroup 6 0x295c16b86c90d96294c5218509146a10cc5154049a4c60a7c13b8eb901f2168c75c9263059609dc07285f501d6168c15082771d72498c0e281111486012410f822f05a9044633584770a12140c154867d003a447a07cc0f91e5e0b1c6c98dfd17e23d4207cc1110a8e0b2c07c83fb03e2051458e41f187f60b2c00181bd09622c743d482d7212a44cc6c641119e82000c7998d7d17e237a207ccf2701e7000c79040e588d2498c75c82cb053e168c150827701e6044416680e501d73d1c79782d5045e0a12072c2cb01d61b1407c81c51682172c07284530e22140c52140f985aa07c478a40eb838a19ac33f8067040214342848203009203ac07c4201838a19f43358467040218dc2788e148403071423484670d3a0df482282370256080428184530b960b2c67b82d593a6287c16a89fc859b00fc13c91f914c90b1e0018d9b1c06443c7ab4285850a2952024c04914850aa628184548543118c23840498092087a142ca1f072a2832137ca4314a61b3c52b4263810226ea125d2f9199d04163388104819b1224066424385aa0dba090c03f024108fe07e922c846f077c0c589a6837b158c7b5414f8ade43d2024c71107f606f45a186c50d962d12012c049004a053a024c025009108ae019937a837b0fec0de414f829e077a113c05f1fe108961158225044e3dd20f5cb5503d62d5a115c13b1ef1089e2b38ecc844b15a42b18ed2843f3cac2b18f2684273ab42b28f2a80cf019c8c5834a83e3287c50b838d14a907ae3648b5883b7287c0ecca530da2295a0e2ca5514a61b5c50f41bd966e2cac1c88b42833f3d0478a8f4305ba122c1154109944a03540848a20830f19c49d1413f827e3cba072ca1101ca0e341ca8a0282cb33546ca41558aca339a09dd3951dad02ae0cb816b015504e60bf8318825b0714052412384d23c82078c05f204d008e011821281b700ec01040d1891e4b02066c48b091e37e2063c1dd1d1502c671a80b1006a0b1a058ce7917f20b1a055c567277501860cb80c6809b134426987e6808b03447da4003809a0c7400180ab268e0114026848909522e2c6618ccf016201848d38063212a470c94740b1809a0114667802f01b633dc042906d0df61bac0268003042a122421380cd0161036e0018045015642bc68d40cd837a0e4c8f640b1809a000c10a8489084e096c0de82b30eb21ea43f4860b0a4e0b6496482db24e616dc13081d90da61d1c20340ab808a048c6824045800603349a380ab088a04e4066804d01b602ac1eb8003008a0734058812c819b000c0558271009a0114244844501e2055406685a902763074393818d01c6021c37990950dfe1ea48c688211cb600bc0cf82ed26f607544ce40cd8156111409c80ab009a036c1eb81650912033482d416581e2013406d80ab07ae122471c9085212a1ea44108e4482ab03c400180ab009a01142228c1d01c61c9c82380ab04d212240c340f1809a0c7400180ab051e09c40aa80ab088a03c409c41558b521562096c0ab009a036c1eb848902c903c6055804d01b60f5c1348dab20b642543d4804d01b602ac1eb82690912037e4108df48157000c60980aa816305ac056c159025a02b479a812d0f1614c2056c4e120d603c48278237054102ae001804d088a02c405580ad189e09e42d484cd02aa05040b6816701bd05560568e3481bf3c5407182790262087c1508378815b02ac0ac80b1009a000c22285a90dba119c056814102da059c8d380e30de64fe437f82790262439c1508bc31d0605440aa818f074e46346f540ad83d6000c9908dae8157122405880030b52413c13c80ad00ae0134055802f01061bcc3cb8225212a1ea489b818f03b6037c2b084b0815702ac71a41db888a038c0558489009a076c04340ab81b6013405580ac81bf09e409890e70a2e2f0c74180f901fa0ebc81040ad809a021c37b870f0162000c13c85a9209e133c05681f1005e04c411380df21cd089e244804d010e1bcc84a87a900064fe42d486dd08c6413c13c84b10ac21e5c09890e700a20894900925b1c09089627384ff047d07c600193f91b5d02b6244804d0162000c04390950f52111407188210159037e02c924308be36d2056c5a90dba118c13c864d1c1209e4266803f015902c606f8f1b016207ae0f5804c81bf090c058c12301be000c02280b1098d037e02680df110e3c6c0f880de83b742543d4863081bf000c06f845d0162037c22e804d091211140718165819a021a06fc4890c3e013206dc0df01b64d1c001413b8b52076a09ccfab01c5036e001813904e2036c02680df0b5204ec9c9828f1d06461a09dc445009a036c09c8fab01c63964017810f1f0904e600180df0b5230e400180db009a111409c8285044e038c9fc82631c0d04e606d8f2c81bf036c0918f5a81b7000c06f829304e2458406d40df84de036c00182790b4604e406f845d02763c6c0268003088a0acc79a816502d6092c09690e71cfe038c6f88051237a1ff411292ab1eb21c0493985371ad904ee026800309520a141258087238a04ea142c04d000608542448427037b0acc04386fb0de6425482e87ef0dd61db43d482d925920b6c9e0860b23da49cc8fb86d30a6e0f6c3a140df809a122406f82850006168c13c8139009a11140de8f1502d6038c9d58d391bc1037e026848901be0a164c58f1a837b)) (q (ReplayFast.packedGroup 6 0x432443f8e55050200740be911c82b7056c90f41b9884a06e46db413b8006360205cc20f0092083c043813b022a08dc05c85ff176a030469740b9992a02e211bc13b022a02e41078c951d9e08da05cc20f1f0604ec65a848b017104ee0438f5c801704ec005420f9f06083c04381151ead08ae0018f6c810f021c7c241ff8aca30840608dc0827709ec2a18c5a810f021c0ff821b1ef23e0c245813b262a1fb20ffd08b010f36841158f791f06122c001808703fe038c2b286751df107fe68e80ad80be43940ff83f5047d021e7bc8003045634747c1848b049a038c2b2927b265a1ea40179095010e421421880ad1c8d08fe280823f0db9093666b8d1c84573de41158d1c848f000c6c6422b8456368211fc46308a908de0f98dd284570c84115422f8aca3562115c1f31c11083e6ff8207893207e2100ceff061e393a0fcc1f91b2907fe21e84630082302422041f9850e37fa0f8c0031e463b3c0f88ee483ef07dc0f98dd483ef3b3c0f98df283eb076c6b541f38ff6097415d82650b02175c2d985270fd21fc484a8709103907c601f8279044d077e6c281151a61076e2c680c083b30aec29341d78076094a0e9c0031ed5071615d849b04ca1fec8bd827b0ffa316c9648609049a49dc02983df0ed506e638482ce836f1ae40b78a570d2a405c24041ad88020696159825b212506760b581938066043a0b7c0250aea0894521414189ce16cc22c41199b2a2fc46ff41018d2a1b0434b82b481a7097c93d40ab894a019435c848b0ac61e9c0a98e9f0f460abc2d988232432116a040c0ab02d6394a012c1011eea009408080810346000c7b587991a3102060808f75020200940698f43010204641fd8d9d1d2210d47e98e571e0e058c18782f88233009408080d301023d0c7958d9d1d220a64210801306ea4eb457140819e860204417811907f6000c04386fb20ba0b6c15791e31ed5046679582691a31034e08083091b3a04040698f590066021437d909520ba1fbc3d4848d0566074c93940d3820205bc795829708260674069848d0d760e240e686d10da608ac0a0819316062bec2878a6106ae04620cecae903270a5c795416f9e3a0a5c4f4416d856603da080c1a502da04040128193084a05bc9e484970339040608081a48353096c3f441a582da3c9c012816d1641067e265829704f9064e7a9816d804a4d843638fef01f206b4411814580063432080c2b304b61e6a07fc0031e9503e63638fef035a02ea069ca5709ba3fbc17b409f8352203a012c09f01a603e407f8f29192200947808f4304120b9207fc0d301f203fc1848d9681ff034c07c8e0117e23d5207cc0d3013e03e408086b9028a0c247a083fb02da3fbc07f8b4482db2c9c26e8b1c8203034c04f8f2681f3034c04f86b9092e040407c816d028a03de07b92c682db05b45ea80251ba105b60b68bf11acd05b619e802481f3125c35c80d30bc6264c6f7802501f23bb2080c09f038a034e0698e050202027c15d82cb13f9040604f810101a6000c7918efd19f1034e08085e302ea0094069816d0612122c2b184b10f521ebc3a7905d036e4b1c6e5416d8916158c15d830909621e9c37f9127047233fc4188e7c81a7027c0698de0824b0af40eb907e81a7027c2f18175004a3b8c24585630e0612c2059c30f02da473437b870f0de63e6437f86fb0e7e00e405780cb01a602cc2198193024a081c38c41018202067c7028bf11b39067e2b1848b033e069433a8d2e834b067c245856304d6067c0808039013e158c3c98d74833f178c0ba80251ba6027c2f18175004a122c2b18ee303170aec0b2c4b102a71ebc088c7ef216104062f18175004a080424684b10f5242540808d85239a3bc2080c201091a12c43d787ef013e0b5c85840e9815e03a204fc09f053227a207cc2bd20fe03de94c860a813f3eac04f8d14818f126c10482bd2181027e04f8cb5091a02e68e186f50961027e65782d306760094100848d09621ea484a91cd19d900967e9802481073de4024c0031edd009663f809f0092168c4f4829d004a42bc16580f9202e020c13781db03ee07cc15689a725f64d8441740838596193c35786930d224a240418a4d13fa28ac16b8433238607c451a4025809227a414e85a3013e42bc16580f9202e02e413781d903b615840fb81f303f2404c15689a7004a0974080819e81730ffc1659017042a073432780fd0d5e1394349869101720db420c83e5018e054c0fb81f501ee470c08840f7937a263451983151411031e165818b03be265c4d289a101ee267a05cc66b046e02e40d2824705aa031a07bc43305ad020e0a28082818f08fc78a409fa15e012414985a3013e09cc5b78413082a103407b820f05a20bd204fc049052609cc2d18a732382230412782f3205a08bc888872b2512299413982f3055e020c8168b6f01ee083c16883ef0d5e18ac741809e81073d040b28cb30372020c06386f2837300cc681409f8bae16fc0ff8159196a123466880830de61bfc04f81b91bd5027e04f8cd903363462117c2730526168c539824f180a299413982f31d06345413980030bae096416883ef1a1a07fe15484550a0e07fa100c5631eb107c62848a42838b3c64072cd7317e2377a024d0af01ca0122088c14513f9039675c82cb0b46039407ccf2f01d70acc4fe40e589ba0b2c5268a5513fa) (ReplayFast.packedGroup 6 0x1b403a9121009a001c035802521923cbc2e9821f02fe04c4864912127aa0adc25587a90f5e1e3c3f79217099e1454338816101760abc8588f2a804b009403ac0750163013478d407580ea00ec212804d10fe014403b85e3090a20c496f8bad01623c52041c6a11e5901d603a804d1aea000c7978f2122fe087c019813e80eb0134072406d9e4e01360268b4d009a3bf4041804d00da01d46f8406d809a00ec041842500da20c496f848d03f2000c63a8c791d0a066479c406d810607e40018f6d18fe2df477c404d8106001c03580bf009a000c04f8f4a809b02fc01280bf2242020c02c8007217203e424684250262439c86485d30b9e039c6c68bb9176a34f46ce8da11ad2117435c880116962d3c53187a90f4e163c2c3835f0f1e01b433c9225009a200a073c0031ede3be40de8674817f02fc6c182211be102fe0418003017e3634697848f22fe367415d8da10187158c0b240bf8106000c5f88df71c12123402f813122fe439c702810d1ba5020e0418b4d017d01be03791e2817f020c864887f1bfe0974028860081073d4c0038f7902324484035809f0a8e01647ce8f751dfe1ae40b640778c2a001a012c00700d6027a003c0252212001a012c077000e020c8bf802480ef01dc0798f2700ef001c8848007010600948908031859603aa003c00700623cb2003c08300ee001c05f80311d8e381c020822704ba45fc076848f018502fe03b8031045501de7bb8031800e00c411980e7000e01dc01880f30262010405f40e79e4e01de0038321026201dc0188041000602fc0f4824680ef001c1908dff01d245fc1034031800e086c003812b1d8e020c073807722fe087c6ba8ee3006204fe3c98de08257039c03b80f281cf01dc79340c58006359203bc0c5000e0c8409880770106039c79b917f04ba04a46978d9d0ac6030a094c48f091634c2073c0c5048e01da062c007026201dc04180c501a2017c79b917f01ce43b42708463209e171422b40e79e0e38a401785f681a3000c77c40c5864204c401885f7018a3cdc8bf825d26663812062c003064207a203bc007064236546ff8c8d19123bfc8e6805b8df60714379400780ee3cb403b8f1b00ee001c02d91b50d62020c8da8cf51e29016e02d8077000e3bf4771844b1e4101de03b800700b63bf41154077800e020c03b91b500b63bf4062407780b6001c03b8efd01fd031600186b114aa1a8479c407796d63bf403a90c904ba01dc22e82fc80ef088c6e74075a192097443f805101a1001e02d8077000e3c7c03a80031e4a35e4019808322fe3cc42b18792800f01dc003805b026200fc05f80f2800f01dc0038d6f1dba00c402d8083018a376c89080e701f21ae41538b04818b1e4c001813f22fe3c5a003c05b010601dc0628d610b1a000c6b8917f000e35da062cb6b00b6020c03b80c481df122422e9341264503160628ecf1b91031601987930006158c0f8917f1e41030e25887af20ba4af203bc0c300ee00fc098805b017e08aa03bc0c300b6020c03b8d871de6000c7a7917f018a3d7a03bc0c300b6020c5b5800300ee34cc6c8848f22fe368c2b1818a80ef030c5b5805b010608ac8bf80ef00ee0314705410d8ac619d2077d17f091e03b433a84b101de3c32076c5631f01030e06180ed1b0503be15d815281db016c00180c3010604c40f980ed007e02fc07740ed821a45fc9e280ec821b000c6f68eeb224200c42fb8f4c81df37b48908f4d01f24d82076cdcd1be6031601885f68187030c02d80830262031402f90e722fe2dac0768d2703be163400340ed9ad22ed40ed40c58186091c02d40c38106016c01985f716d604c4061805f22fe439c0fb40c380b6000c5b58df7039e016e7938f771ea6080c1078181236a016c09890c904ba03b44c789a701860314506810d146903b61118e2680b72dac09882030076020c7ec817d08ce023410781fb10fe007402d80ef01da0ebc1d3812b025245642b7850903960fcc1f441fb807605f40468131077a07ec0764203840637fc08a8f528407080c8bf8097040f081c7ba420f81063d041fd86a1143e27a493a8a548407025c0744083810608dc7bc41f9800637da041c0831e5d07a60e78df681073de40418003224245fc6c98dfd039f123c14340e99e4e3d8c6ff849503f1020e0418efd01d101be02f82cb101e48440f4825100dd03a679782032212080c2a3820f010612148988181175a3f4c4188f4702b2073c0018f4b1d0a3dac21280e8839f390472b8e291c2e10940e740299e523b8473b8e3300524f24162420f8406020c242913103023f4c418910902623d04107887f00a23d5c7828e8f084a0612110c2bb09360882041c2032212020c79782031b42017c09890e70bc63de40ba8253013f2fb404f42539eba3e0c2128f0b091a473433a86f30dfe382429c8c5a849f14846d24203810e3cba0bfc0031ae104ae095817f0405071682e87ef0dfe0712126c20d262d08fe0018d2c83ff0fac9ab878a817f09e47874009882e1f7400493de81732ec493940879f0a021c7ae8f791f06045405c8425091607fc6e08bd717b6159493d87a90f5e410482e926b0f3a02fc2f393eb0b06162498c41ff844a276a05cc0b918fe347205ccd1d022a3de47c180b9046e07fc6e98ea1029b053493d41ff8b1a07fc7c7423780063bf47b7420f8076)))) (q (q (q (ReplayFast.packedGroup 6 0x5ec03a8d0d19ce0af4059848d21a21fcc2d9809322d2149a049c01d00a2450c37e407580ea330a046c07500a610946618ce719b20234044824f1a3102360018d0d091a43443f985b300a246cc38387ef057a149a03ac0030096013467b829500a601d40bd8781011a024c0098463014e0abc04492730f5e1fbc29385b317363432044c1551a3101d6029800300ea3432036c0211a35013665a802109520134169811500da12340198089010a4cb437d86f320ba1fbc37f87cb01460aec02d8c5b05b607545b640a3997215a46644089804212a402682d3022a2fc4663404d800601b401084a919ee013468880e30112028a036c053004212a4169811500d9008600180211a1902ae15980be804302c468c80210156121405a8e51199e0c24673927b0f521c7c3a7915519b22ffc063d2c719e102d60588d19004233fc05a8ce707f20d1c93d40b599fe02c468c8021091a02ac05a8cc3057608e468e40bfa28a031c2a180f6816b33fc21a8fd308d6333c678840919b102c605591711fa6330c0588cf0804312a42188cf7016a02ac0258e5119ee014c24685e3084a45c43f9801300a2008467381ef1986336409591b3015e0c0c67840ab996a013405591c3016f097c93940ab806612345c390d0809b32d40118cf70096014c05580b7084a00cc05f806f19ce34646618d1b02aa057466c8ecf1b4a4dec678851b02b201347e840bf8952008c67b8053015602dc67380891a3502de21884a9016b183c0b78d1c8157008c8b8806c80a7014c0a2406f891e01ba029c04b19ee008c19d8053052a0604049846708c64a0c0098015082602d47098379250202ac0a840b5a506004c14a81810126118c22a84570b66061c8da87e108261fcc05a85bd016e0f2417b85c905e102de9749374816b10948f182af19b249f468c40ab830e08c422b845505e216f4816936a80df122c662405399ee008c029804b19ee008c19d80bf00db466c65a40638ad212aa025c04b19ee008c19d806300da339c0558cc300de02ce68c8155011f065c405406f9986000c6868b8f094602cc68d84f500de1fcc229912b031e06ec0da8013003e023c1188cf1052208f41208d1705a245b2059c0031a1a04c4058c00301623432047c48d000634348b387dd011e1fca055c0031a1a339c032938b1a3202ac68e408f80a24382036c04b004632d467f8ce7033a3472031c04b19ee336467f837519ce018c0368cc303220af471087010e3e1d3c146814280db000c6868cd919fe0dd440791e3208a285c17089d880c733fc673815f19b1012e67f806d009633dc0118063011e06ac2358d1b19e2330c2c68ec8811f109468c8cd9091614841ba84610f4a05643aa90e905160824678406380da018c0b981a703421bf400a808f102a15bc427406399ee012c19d8cd91a36018c6618d1d057a135c0ee87dc80db012c67b802300a732d40d78d1a809733dc025805319fe44b40b98fd3086a178c68c8cd903de10246784053809633fc67b8421002641dc016912d02e605647e984350bc60734011842519b2330c0f78cf1015e0c3c15e81850412077402a80530e161cdc9aa80ca809712a467b8023086201b4076802319ee012c22e80b32336384c686406d816633dc06b806c8167008c0598133196902ce65a833b004633dc025806308ba073467f8cd91a1a330c09580b719e202cc667404b816a32d402591bb19e104ce1318cff1a323364246852106ea0912076c60f026501b68de848d00061d94307806d01d904ce0b78cb6826304ac67840b58dce32d2021c04300f605dc961808d08ce02d205bc4a30f1202da097c565038d04b610490ff226504ae149827304da1fca08cc60f02de34d2087c16f1b41008e67b80231a0904360cb880c8047008c0a240ed996232fc18d8cee806b082483f80350dd1028e658831d197d01a60018d10809733fc0258cd9034605c412580a2809703b453b40238096008c0a48ce719b61fb42c08f8e8047074411a80232206336467f8cc31a360af40ee830480970cec65a804b021a330c667802f00d2339c7e8810f1a39043665a804b199e00bc5f7404b8096452c68d404b996a12a40258ccf063a330c0448ce700d3475c7098d19101e08ec66c404b89520434661808919ce132c034804a821b0c7465a407f80fe1c0204ed0db0139042e0018dec81f3000c07c91051ed903e60018fcd05220c4483f8ef881bf42543d480de81db3e845ad40eb80063642074c22f1b39039e79780ab81560322051ca751f42028a072c2bd216101a627080688097012c5cd40bba05a095a034c4cb026604e2025c04b09c2452c22085c10b5230ea033c4a30fe613d42b7878900d202ec0d88e8700cd035e2968baf102a053a051d0d70a820abc1b980a3015200745424023a3c60b0c70991d7094a019403e8483008e4d143a080230056042c92540bf8c1e067a05dc4a30ade1fcc27a90230026006c3c3812e80df128c037407580ea492a058d31b0dc901de35c8ef480eb129403284f909ea04b2037c7f309ea14b400e855f07da055a036c27314ca03f4460406ba2ce410c62d404d83fe05e2014c4a700b201f4242916f037e36fc8988189059238ec839825501ad0096003910900ed001e058807700ea44840268007007612144188fd3061210d48988f1502b201bc0798028800f) (ReplayFast.packedGroup 6 0x112404440a780a2008c00780031dd64734051d0950f52000c01180c91ea102260078023239a3bba028c00f0092005c0178021095200e61698025010e038a017c003095200841698025004637b46de917f01e237cc01c802e8093005c007802300420144024808904d23c6a044c02122fe008c6ed8df3007209c460e8f731b7a00be6d58565005e059c9bd4051802e003c011802109520b8c024917f00a209a40128f1d15fa3aa2028c049004245fc011801705c6003c6ed8039011236f406f91cc8093005c0018023004203d46f64017863a003e01084a9002e01240288025014602b405381d7091a38146e0927b277e1ea482085e70c861ea43a783012082179c3d787ef20ba0acc0078fb127d61f2c0a9851f0a3a0932053c0a3004212a40538b6b03f102b605980a380a2005c05680a3272a276a051c48f004212a401280b70146089425840b7804212a40128ed2815b005c02880ad091e12a40108025042612c43d386ff01063caa05ac7dd09ae3cba056c051015902ce02884a9004202cc5b58de08167008c78d40b18046008425482e316d63722056c4a90042023e0128eac8107065c71040639e2a020c79740518042012401d801704d20f0c066805100c602b404784250112038c058813d0fc236d487b8dae8163008414882a2815b00841348e0480c7014400b802104d2012401d83c300c6023c04480e31bee159407781c8811f008401d83c304d2008c0854063804209a401d83c3019a008c6f982171bf24c8c22e87910f56023c07180631c19023e0108269004637cc01d83c31bf21174941811a80a30084024803b0786023c8748159015a022407185651f3a01e40288704815b005c024802100760f0c0e9408f802e0124010803b078609fc047808901c63d9c0288072811f008401d83c304fe000c77d807300a21b9203fc03b078602240714049802e008c01084a900922dac03f80250006023c69281df1a5a49ec64a87a92786349a047c4a9004201fc01280490006005c04780ad192a05fc071927b1ece065c3d880510e6a439c0f28d92815b005c024807f011e02b493d814d0f524f0c6b040ad895200840128d4f173a076c6a6408f800600845de8d771b1e32540fa407f804212a40248b6b00fe02b4047405380a60bea056c10d1a5d024e30281410a95023e00b8d9c80ff005c01084a900922dac094807f011234940748d5f011b12c415e815280ff00847d58d5a8093005c0118d85091601a46a980491ade49ec00187af0f4e36043f7800b19a634aa024c02300d2354c2b2802104d2023c69540398046122c2478df2802f005c04984a9004245fc00c8003022a37dc4ed802122fe12a401280e3003b000ca044019804245fc0794017804212a41698269028e023403d803b007209c43e6829108c6119c024934d1f3a0a8c0938135003a007c02e813d047a070400b82f1003203ec2ae4049852243a401d9283024100e6056808d004200ec13f807300a20f0c7d580e32692109413480d10b1a00e4059845d1bee123c0248f39027a02c403f8e848093008401d83c32692391c068802300f2044c1c4830f04922fdc50582ef0092283a059c039004200ec1e184251f7a1e343ca86ff045202cc09e80031e7102ce0108269016236d46d780af04121bb2058c48f000646cc74240ad8042023401d83c3014f008c07f40938006008c010917f1e950236010917f048d02267d5802080eb01a4010917f01c501c60288cba80df008c09d406d86820d12034c021004612a4033cfab000d016e8bf8f0c80931a8402440238006008c02d8069004212a4134802501c631ec56c80670aca19dc7b540698046008402d82691e4236342548021004a038ca0480b680cf120c02c80410dba01cc038925f0a16173c521405b804607e4011800300b6008c0109109000603e47908c751eda465c060405b863a3632029c40f20c1008e0568021804234140298021004601b4001806900ce2dec5bf8cbf00b647348d38cef268e3332033c05300ea019c8e1806e80cf0084011809300cd01d6029806f0042008c04480751985014e029814480df1234046806d000601a433a84b10f521ebc820905d0fde17942f38643190201ba046c021004601b493987a90f4e425437f8085000245ec661406f8042008c00182d90b2a149a036c14500da02340378cb481471ebc3d387ef00171bfc005406f80de01a4010802319861fb42c08009856200242f2408d80da023465a409380ea2d9a046d08b011901b68b88cb52116011c03480210046178c25481b300d90236010802300d2178c85f8fcd008e120c21f82d305960a941da90d10b82171416a4069811a01a4001808d00423404882808d0042340404990af19dd024e0468cb100421eb4011408d9a36024c029808d215e00840118cbd044232ba046c053011a330c65a8cf123861eca046cc670119024e882808d80423412043c1a90ee901b6169821b0906129403e87ed1736492c92f85990b8617040828087057213f4112810103d5014e010802305a64f12026d3d124e500ae2bd802a8097071c09785691c190086029804b00da008425482d3022a01345c481db19e2023467f829b0596185405e408d97120f5426b8d1c80eb1fcc86880510b6645ec8b481d880a70084254804b05a60454661404b8006014c025804d011a)) (q (ReplayFast.packedGroup 6 0x9a435f801d800600840918006802f0084254800704d2023a007c4a90042001c134802501c6006c04391711d5d001e011800f000e006c00b812d22660acc10c40178042006c003800f003a325400b8dc9035a3762011c0210036001c007801d192a00a42b2848d002e008c33a8dcc801f006c2548021000e009400b80231b7a003c0198c95056604b46dc4007805214d400b80070952183c0db8e088053005c702802122fe013a00ec01b0006005c6ee81a5080237f200dc017000e008400e801b03ae012c01480491ca2036c93d87a90e3e0132024c0490052008400e801b03ae005c025927b0f5e41749f58dea8053012c0148048809b36bc8aa8db48097008400d917f003a075c00b8e048093008400d801d03ae001c90380171bc100a600d84a90042001c00e9207004a075c24680171b8e0acc061401b89520084003801d240e009401d80e3009a013c00d93e51b1600a496f825d009212a4010802501c6000c7248efb00963d0a027c003002e37da026c021000e007490380f280931594159804c803b008424684a9003a0b4c012824722fe03a40248b9b0b6602e2024c0171a5d007601080070bc605d400e917f009209a404f8d4f01ce35da024c02122fe013a00ec02100920072027c007002e12a401181191a510126134817e8067005c01084a9004a36ea00ec017047d006e7e98006802f008400b803f042a025c003801d0066168c13c82cb18263e749a685591852006c9218103053a08748b180fd139627c431c8a2105760afc7ee40338042005c00382710526168c3078a7325b2084400385a31d060084027803f26b1007601084a9003a00940718c95002d007600b8007004200fc138829326ba1f24071401986623b4200bc017091e012400c801d272a09aa00ec0190092123c135802122fe007400b4019802e00cc0e6848f0032084c25887a70dfe020c01980191e55012600b802100920534068917f1e0d012e0e6802107120fe418781690492275c50292cd13310126019800300423b7c8bf8033002e3b9479d801701063b92019c48f00660c6c0108007240e12a4011804922fe183c08740498042001c90382468067012400b8003091e008402580331df2017c8bf8f070aca4dec9cc8f7c809700840039207002e03148bf810d1ad50126247804b0636005c001848f00460084775805f22fe3bc42b2819724f601dc024404b802e00840039207004636242b4806f00be123c8bf8d85032e1ae406480498f5e1e9c3f787a30125005e00b8bf100d2005c247802306363a6a00bc07500d2005c0248ed3084a3a8424780ab1d5901260118ebc802f01d40348021000e481c25480230c1e05bc6af400f80460084254806701c5001e00380210952003c5b58e070092012c00b8007029a3e02025c007004245fc1154049891e008400384a9002e0b4c01280e322fe3b6415d8050802f005c0038f2c802f008402a80170952003c5b5800704e2012c60080491bf63dcc6d981670326383a024c02100aa09c4003848f00b601248bf8f731cba0af40618e5e80b7005c02580550042016c024917f0109016e0108565032e1fdc0388c2280ab005c01084a9001e2dac003807f0066000c02a8de51e4a123c078917f1c6e0474798405580fe0084254800f16d6001c024805500b646ac6d9405b80420124003848f04fe3dcc18d8e2c80ab008400b807f009245fc00784a916d6001c82d90950f52020403f801720b61be439986f30dfe059c010804922fe016c1c4800f000e123c0ca80850aca065c89e8c232456078c02a8c9b193e045c1608193080902160b3800f000e064c7c3405b801e00842548b6b0006001c7a2816b23f642543d4805b1bf645fc040d27b1c15016e00780071e8a0084024805b04fe3dcc0ce8e5e80b70084007917f091e05ac8fd86f30dfe065437c87330df61cfc019800700b60c3c04485650102065c3fb8cab195a0212044c00f000e06747c3405b8042003c003805b01023c42042d22b277a090c91b407f802e0084254800f16d6001c0258de5091e000c792917f1e6215940cb88050961012e00b80210952003c5b580071c0e000c0038021009600ec1e18f6c8097008400380eb22fe368c2b28007004245fc6d1848f011a369a024c0070455005e01084a9001e2dac00380170092012c6e280e3091e45fc76c82bd00a3030c76d404b983a0082024c00f004212a45b58049000e012c6e28ea5091e0c6a025c0211f56005a024c017004201fc003801700423eac6ae402f80764a0a00bc007004212a40128eb0801f001c0118f5a800f008c01084a9001e005c0178049226642543d4927b000e32548bf8ecf0555001e0038049001e00bc89986f90e6612a4001802116d6005c7678dcf18264d346d6811302ce37f4200856903cd001e0078049005e001c019802109522dac00b805104f207e48bf8f73091a012c9bf8db08097059c025937a80a3003c017801700a2021476780b0810b00848bf848d04fe3dcc0078049005e00cc00b8023004212a47678091023a0aaa028c00f000600bc01084a916d6005c7678dce80930084007802f000e038c01984a916d6005c8bf848d010a42543d4804b0961001e0118021095206bc003402f802e003c024802f00a2022404380211826008c0018e3f0146416a044c0510042008c053917f091a) (ReplayFast.packedGroup 6 0x2bc0068035002d0036144804b0fc2016c01b813d004202bc002804f22fe007402b82950ad60564026803b04e20af491487010e1a0044102823d061a3ad49a6400b800a138c1d18f2a8013001467b8d191cca006a002c0050012002c00d934900cd0026047800b001a4aec23f80050a6a005404b8cf701e2010c6038f211cf23c5424880b4800b002c0008005184e43ac02f400585a6026c002801b05a614d401c803300120b4c04640058016126429a8015012e4aec01481c300c20124002928b22824a840c18c13078a020c7338eb71d4214847b280a0800b002c95d800519cd012600582bb257600a403084991a0a4a8412e91a4800b005400592bb00c211fc0dc800500d6148473792b91cf900a6005847f2585002e04780550016021c01e85730052347467b8d0d0d720aec02b846f013e063c0cd8cd902e60eb4731400b8052002c02a808f0a6a00542f18ead1dae0aec35c90b10fe2012467387091d8a4a2c8a09229259a01840bd86b11d6e3d941fd8b491fde2c7a024c08723c2339a014c055011e001c02a808f24c234740928cf080170154047800b032e184c0038d1d0d722d4c067400b8092073400a85e30052002a024c0a31b6e0aec383905d1e7a3d1c014c049011e015423f802919ee36dc15d8701014e1d3c66c8bff2611012602a808f00524a2c8f08049053601b4380871f0e9e455483f8e6e80db065c6db918d1e41015602a804b011e422c00b809d25fe008a02ac08f00aa00ec00d4055893200a404e8023084a43dc0108197011e01ec04a806f011601dc02a80971362052c15e89d500da0fbc05d406f813a008c0cb80ad011e0274011800921d2019a004c01500de01c424c80a31b6e06e400287010a3a147c82080090bce160c7354095893200a404e8023084a43dc0108197011e02ac04a9145002e2ffc1488075000a019a055c09d0046065c05580ada28a005a055c09d0046023c24c8029084a43dc010817b00ea00143e68066800b0fe4002409d8156027404780290932019c010819b003600bc77e8075003a058c21390f281570b4c058409d8162023c04e8535035602ac0d5805102e6005434f808500ea0a5420993b325ea127c39840ab802e1c7400a409d83a2012a047c08f0139029e057815a813700046ba809b1ab2028c6d0409b800200e465a408f816e000424c803d1ab236840cb85670d72023c6c69297205e16cc27387c6811f00046d0803d1ab21ae40cb8057057a027a014c029011e38d4667803d1c3e028c72d408f999e016e0008d3d000e00a200cd2cd228100163f180050ead0056059805b0032005404784e3007a3b4c83f874f0fd202b2047c0150172016c6258ce6802b02e402d860d003202f400a8cf70136023c68c409b815602e200ac0bd0936073405c805b016611fc04b800d053207bc21087152626005468c8d0d032e015c04d87010e3e455466c908d1a160dfc0538a5c817b073405c80b3012e481c6b182cb043a107415e89f08173346c059805b0032138c01e8f8125fe3b52059c0011b3e016c0598c970002356402d80b30e2a36740cb9145003102ce02d80b3007a02de0008cb4814736dc15d80a2816700046ac80011aea016c00082bb016615b46d08d9d014636da059c05b093a00640008be51b1902ae932805b80b60272047c2671b6d016e00c805b015602cc01180670036023c1338066816702ac058c039003502ae903801a80330064055805b1fa60276000805e811f023c3fe804f22fe007200cc0ab013a3f4c00c40ad81ca3b5a00ccd1b013a498423f92b91e8a450494580971e5a138c01e82b105963e0476a819707f226cc00c89f0813b000404e8d9e81470444383409d8c1a000465a8097015a000415e8d75059600f404e829d1b4210740518d7e815b0a4c000809d196902ae055801724ca3c22055c017000235a40558f09012e3b8c78382bb19e200f46b18ea11dd20b2c0cb83f9136640c44f840ab9e12481c67840a78e7a4034349815706623fdc17b82fb04a24bb2051c3fb16390136212842722fe0132050c425218e17a204fc49b253a028204ec5a304f2183401f8e83045a0cd43ec85df26b102666678c271a09024e2b382828123184c13f807905ea0bec09381350a1e0f8c06c85da811f0af48d040698bc61ac420e8d1d20ce33fa024c17b228100e601e8024806700cc024819700d2026401c404588020112046c0250045022610e8a22810f11fc2b99294810b1a84028408383fa26e2029c28f00a5002e10e841d00c63512002c7c10015000624d82bd170a0014000809c80ff059c014405da6ba09c401f86131f5a01749a64007800e01fa040c181052a47a2005c49b001501fe30984bd007609fc3fc405d897a017428780e08007000c10040778006323a03ac0031e8101c60018c8c80df000c644406980063c62033c0031e4d017e0018d9480b7000c7bb40558006322a028c0031ef1013e0018f74809b000c7a4404b80063d4a024c0031ea900e60018f568067000c75d40298006393a011c0031d9900860018e8a803b000c7b1401b8006345200bc0031dfd003e0018dfe800f11fc01d928b26260bac95440038036005c00180d30036005c01084a90072001a001c01b002e001c043801b002e003c00181a508023dba00bc021000e09a400b802301ce0072011c021000e))) (q (q (ReplayFast.packedGroup 5 0x414c2f291670b02476c6f84009800200240078e070c1a0b4c01840098006002402c8f9d000b4f9400b800504ba1aca002c2d3004a008c6c5800500bd002600193632642327465093011e1200ec3d68d9e800b01fc8854003801200046828cc300361284001920b000a32d2001c0011986006c2508005196a11fc25b80010036183468d8005196a00743f2875d0fba1f046618d1d0942000c00980651f22483c6868107092600542e68011055e02a42ce800d001633c200ac2d3004202a415782db01aa182a004c0010036001465a847f198612841698047217e3f3400a86290eb2481425c85cd0006041c0048d1d055e02a4010c1ed0b3a4b34084401d803611fc8b38cf12572347426b8cfe802b006c3a7881f018d004600d8005196a11fc008400980020b6c66180651a1a124c0028cb50036004c9078f9108fe002440f816d19e100460008cc300364e1468e935319cd00260008cc30036128431484b90b9a041c06a8d1c80070004661801b0942001465a80a51f1a01f40018047103e42fc84c862901ba00aa001c0031a36001465a8d050002006c6618f8d055e12840528d1d001a33c48b387dd0ada1f04004400d9a3a006c23f82d30af24ae40f68cff07f601a2005c01b0b1a293c2b686b91a31001600287ad19e100268588d18800b000c68d80050df6414c2f385e50c861bac3f7905d0de608545c48b8d056606947d891ed05b24b24105820d079e1a1c1c682610e861d143ea87730de21f4496b85230d4a1e843668606800b006c8d391330131000e00d800305660b6c3ac90950e9e4b1c6788fd3196a44cc40f8d048007006c0028cff00120a740014009803611f467882b321ae18343a787e91a3a006c20090b119ce0c1c68c400587f63472001c60d13d1000600180090002002c0028d1918ba339c68e84011f7e1d5c3f1400b80360026004805100060b4c01c800900460014027917f003a015c24d80448013000c16980390002001427191e11da63dac15d922108023e0a000c0030002126c16980b7007235640028d9d22fe363402b80451b41000e00080031aea000402f80051cca3672001c0050006002468c80071e550026005800308fe073400480150bc639941858027083a018c0444003801600240338075002a00342f1801b00f24d24958800300a2021435883fd166a2b741768b2e801b0a44151801a8017002c00d800b00ce3eac011400b801600147328c971da5002e002801080130014004800b001a00467568c5d1e55003623f800501024904769400b8012019c011802f0035002600280090016019c0278289027a45fc3f0804d0042007402d819100ae) (ReplayFast.packedGroup 3 0xfc149801f00a609d42d5400780020014134800f00ba0004134800f039200240038d2e80130004005800e800b006c0018cf726060004661801b000633dc25080051d1a346468e86b90036184c52b40058ada006a001c003001200349908004801b000400782b305a60b2c4ea8e090072370420081a513e2006469740058002178c1698005001e00341658137251645041598dc1054a0ed44f884011c11001602c82d3000a1284946811f00224f1415780731b1600b40098d691df23c2c836825b034a124c3668a5a8027004c0f091cc80274f346c140118082476c23d933700e50036000800f1ba634bc005d1cd0df6)) (q (ReplayFast.packedGroup 2 0x40018005028e09a40078bdd007a001c7038611240e4ce438a8d0b090e381400481c9001a4d2400082691c1237046d7800b012636d2006c001000a09a400780071c0e184425e935b052e0242005c00104d234bc6e08daf02ce38246f5818d04920ff41878a7b14de0ba41b58548801318443f58fa304e2) (ReplayFast.packedGroup 1 0x6001400380011bc2019c62988111e36051c01c93011d5a1e7c01d803f1c6a35d4771816700121df479640098002019c9b18de0800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28580 : (runProg 6 (evenMask 217) (s28580,get4 s28580 0) p28580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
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
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h22 h38 h46 h52 h55 h56 h72 h85 h100 h108 h110 h116 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z828 u72 72),(R (R Z4825 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1626,Z6250,Z1626,Z1626⟩,⟨(R u55 Z2823 55),Z7147,(R u55 Z2823 55),(R u55 Z2823 55)⟩⟩,⟨⟨Z247,Z4156,Z247,Z247⟩,⟨(R u116 Z1035 116),Z5135,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1937 101),Z6583,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z3105,(R Z7361 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z531 27),(R Z4456 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5500 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2253 108),(R Z6839 u4 4),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3384,Z7541,Z3384,Z3384⟩⟩,⟨⟨Z711,(R Z4720 u56 56),Z711,Z711⟩,⟨(R Z1495 u85 85),(R Z5996 u4 4),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2541,Z6992,Z2541,Z2541⟩,⟨Z3613,(R (R Z7834 u46 46) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3888,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z905 u22 22),(R (R Z4856 u8 8) u72 72),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1658 u128 128),(R (R Z6325 u46 46) u110 110),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2934 121),Z7199,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4244,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1141,Z5191,Z1141,Z1141⟩,⟨(R u101 Z1988 101),(R (R Z6664 u46 46) u110 110),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z3173,(R (R Z7405 u46 46) u110 110),Z3173,Z3173⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4524,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1354,Z5570,Z1354,Z1354⟩,⟨(R u37 Z2291 37),(R (R Z6877 u4 4) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3446,(R (R Z7654 u46 46) u110 110),Z3446,Z3446⟩⟩,⟨⟨Z751,(R (R Z4759 u8 8) u72 72),Z751,Z751⟩,⟨Z1528,Z6046,Z1528,Z1528⟩,⟨(R u116 Z2579 116),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4016 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R (R Z4883 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1762 u100 100),Z6382,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2950 57),(R (R Z7251 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z469,(R Z4314 u22 22),Z469,Z469⟩,⟨(R u55 Z1168 55),Z5350,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u57 Z2067 57),(R Z6740 u4 4),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7452 u128 128),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z637,(R Z4588 u100 100),Z637,Z637⟩,⟨(R u91 Z1388 91),(R Z5747 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2394,Z6918,Z2394,Z2394⟩,⟨Z3496,(R (R Z7706 u46 46) u110 110),Z3496,Z3496⟩⟩,⟨⟨Z771,(R (R (R Z4780 u8 8) u56 56) u72 72),Z771,Z771⟩,⟨Z1546,Z6090,Z1546,Z1546⟩,⟨(R u116 Z2674 116),(R (R Z7076 u46 46) u110 110),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1013 u4 4) u52 52),(R (R Z4962 u22 22) u56 56),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6534,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u121 Z2982 121),Z7297,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z497,Z4380,Z497,Z497⟩,⟨Z1231,(R Z5445 u22 22),Z1231,Z1231⟩,⟨(R u108 Z2158 108),(R Z6782 u4 4),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3317,Z7504,Z3317,Z3317⟩⟩,⟨⟨Z676,Z4656,Z676,Z676⟩,⟨(R u91 Z1421 91),(R Z5870 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z6947,Z2435,Z2435⟩,⟨Z3564,(R Z7762 u128 128),Z3564,Z3564⟩⟩,⟨⟨Z800,(R (R (R Z4805 u8 8) u22 22) u72 72),Z800,Z800⟩,⟨(R u91 Z1580 91),Z6158,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2734 101),(R (R Z7112 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z4831 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1634,Z6262,Z1634,Z1634⟩,⟨(R (R u55 (R Z2829 u53 53) 55) u56 56),(R (R (R Z7162 u46 46) u110 110) u128 128),(R (R u55 (R Z2829 u53 53) 55) u56 56),(R (R u55 (R Z2829 u53 53) 55) u56 56)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4176 u56 56),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5159,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1959 37),(R (R Z6605 u46 46) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z3117 57),(R Z7369 u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4472,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5507 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2261 108),(R (R Z6847 u4 4) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3390,(R (R Z7554 u46 46) u110 110),Z3390,Z3390⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1500,(R (R (R Z6005 u4 4) u46 46) u110 110),Z1500,Z1500⟩,⟨Z2558,(R Z7000 u128 128),Z2558,Z2558⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3982 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R (R (R Z4862 u8 8) u72 72) u100 100),Z910,Z910⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6346 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2938 121),(R (R Z7209 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z350 u72 72),Z4264,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1145 u85 85),(R Z5217 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2011,(R Z6688 u128 128),Z2011,Z2011⟩,⟨Z3202,Z7424,Z3202,Z3202⟩⟩,⟨⟨Z602,(R Z4540 u56 56),Z602,Z602⟩,⟨Z1358,Z5584,Z1358,Z1358⟩,⟨(R u101 Z2313 101),Z6889,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3460,Z7662,Z3460,Z3460⟩⟩,⟨⟨Z755,(R (R Z4765 u8 8) u72 72),Z755,Z755⟩,⟨Z1533,Z6064,Z1533,Z1533⟩,⟨(R u116 Z2583 116),Z7039,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4026 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R (R Z4888 u8 8) u72 72),Z936,Z936⟩,⟨Z1786,Z6456,Z1786,Z1786⟩,⟨(R u57 Z2954 57),Z7260,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z478,(R Z4328 u22 22),Z478,Z478⟩,⟨(R (R Z1196 u85 85) u119 119),Z5371,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u121 Z2100 121),(R (R Z6747 u4 4) u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3265,Z7458,Z3265,Z3265⟩⟩,⟨⟨(R Z643 u5 5),Z4604,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1392 91),Z5752,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,(R (R Z6926 u46 46) u110 110),Z2406,Z2406⟩,⟨Z3512,Z7733,Z3512,Z3512⟩⟩,⟨⟨Z775,(R (R (R Z4784 u8 8) u22 22) u72 72),Z775,Z775⟩,⟨Z1550,Z6114,Z1550,Z1550⟩,⟨(R u116 Z2680 116),Z7083,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,Z5067,Z1021,Z1021⟩,⟨(R u101 Z1892 101),(R (R Z6548 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7310,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z501,Z4404,Z501,Z501⟩,⟨Z1238,(R (R Z5460 u22 22) u56 56),Z1238,Z1238⟩,⟨(R Z2193 u44 44),(R Z6790 u4 4),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3325,(R (R Z7516 u46 46) u110 110),Z3325,Z3325⟩⟩,⟨⟨Z683,Z4672,Z683,Z683⟩,⟨(R u91 Z1425 91),(R Z5962 u4 4),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,(R (R Z6953 u46 46) u110 110),Z2455,Z2455⟩,⟨Z3574,(R Z7775 u128 128),Z3574,Z3574⟩⟩,⟨⟨Z804,(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72),Z804,Z804⟩,⟨(R u91 Z1590 91),Z6194,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),Z7119,(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3873,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z866 65),(R (R Z4838 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1644,Z6276,Z1644,Z1644⟩,⟨Z2901,Z7178,Z2901,Z2901⟩⟩,⟨⟨(R Z296 u72 72),Z4192,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1133,Z5172,Z1133,Z1133⟩,⟨(R u37 Z1969 37),Z6610,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z3137 121),(R (R Z7383 u46 46) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z560,Z4488,Z560,Z560⟩,⟨Z1329,Z5518,Z1329,Z1329⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z6853 u4 4),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3417,(R Z7565 u128 128),Z3417,Z3417⟩⟩,⟨⟨Z726,(R (R Z4751 u8 8) u72 72),Z726,Z726⟩,⟨Z1507,(R Z6010 u4 4),Z1507,Z1507⟩,⟨(R Z2562 u52 52),Z7006,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R (R (R Z4867 u8 8) u72 72) u100 100),Z921,Z921⟩,⟨Z1712,Z6364,Z1712,Z1712⟩,⟨(R u121 Z2942 121),Z7229,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z415 1),Z4284,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u21 Z1151 21),(R Z5288 u56 56),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6722 u4 4),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7431,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4556 u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1379 91),Z5607,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z6896,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3470,Z7679,Z3470,Z3470⟩⟩,⟨⟨Z760,(R (R (R Z4769 u8 8) u22 22) u72 72),Z760,Z760⟩,⟨Z1538,Z6068,Z1538,Z1538⟩,⟨Z2592,Z7048,Z2592,Z2592⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R (R (R Z4036 u8 8) u56 56) u72 72),Z88,Z88⟩,⟨(R u91 Z967 91),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1811,(R (R Z6471 u46 46) u110 110),Z1811,Z1811⟩,⟨(R u121 Z2974 121),Z7267,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z483,(R Z4344 u22 22),Z483,Z483⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z5427 u22 22) u56 56),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2126,(R Z6759 u4 4),Z2126,Z2126⟩,⟨Z3271,Z7465,Z3271,Z3271⟩⟩,⟨⟨Z666,Z4620,Z666,Z666⟩,⟨(R u27 Z1397 27),Z5801,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2418,Z6935,Z2418,Z2418⟩,⟨Z3521,(R Z7740 u128 128),Z3521,Z3521⟩⟩,⟨⟨Z781,(R (R Z4792 u8 8) u72 72),Z781,Z781⟩,⟨(R u27 Z1558 27),Z6134,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2688 116),Z7087,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4116,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1027,(R Z5091 u22 22),Z1027,Z1027⟩,⟨(R u101 Z1896 101),Z6560,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7317,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z508,Z4420,Z508,Z508⟩,⟨(R Z1248 u72 72),(R (R (R Z5469 u22 22) u56 56) u100 100),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2198 108),(R (R (R Z6800 u4 4) u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3341,Z7526,Z3341,Z3341⟩⟩,⟨⟨Z698,Z4688,Z698,Z698⟩,⟨Z1446,(R Z5974 u4 4),Z1446,Z1446⟩,⟨Z2470,Z6973,Z2470,Z2470⟩,⟨Z3579,Z7788,Z3579,Z3579⟩⟩,⟨⟨Z810,(R (R Z4815 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1597 91),Z6202,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2794,(R (R Z7131 u46 46) u110 110),Z2794,Z2794⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,(R (R Z4846 u8 8) u72 72),Z892,Z892⟩,⟨(R Z1654 u128 128),Z6312,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2929 57),Z7192,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4220,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1137,Z5180,Z1137,Z1137⟩,⟨(R u37 Z1973 37),(R (R Z6654 u46 46) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3144 121),(R Z7391 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4504,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1345,Z5530,Z1345,Z1345⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R (R Z6869 u4 4) u46 46) u110 110),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3436,Z7644,Z3436,Z3436⟩⟩,⟨⟨Z738,(R (R Z4755 u8 8) u72 72),Z738,Z738⟩,⟨Z1519,Z6034,Z1519,Z1519⟩,⟨(R u116 Z2570 116),Z7013,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4000 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,(R (R (R Z4879 u8 8) u56 56) u72 72),Z927,Z927⟩,⟨(R Z1737 u38 38),Z6370,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2946,Z7238,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z443 65),(R Z4300 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u55 Z1157 55),Z5337,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R (R Z2060 u72 72) u100 100),(R Z6733 u4 4),(R (R Z2060 u72 72) u100 100),(R (R Z2060 u72 72) u100 100)⟩,⟨(R u55 Z3219 55),Z7439,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨Z618,(R Z4572 u100 100),Z618,Z618⟩,⟨(R u91 Z1383 91),Z5660,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2386,Z6907,Z2386,Z2386⟩,⟨Z3489,(R (R Z7699 u46 46) u110 110),Z3489,Z3489⟩⟩,⟨⟨Z765,(R (R Z4773 u8 8) u72 72),Z765,Z765⟩,⟨Z1542,(R (R Z6079 u46 46) u110 110),Z1542,Z1542⟩,⟨(R Z2618 u52 52),Z7068,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),(R (R Z4901 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1815 u100 100),Z6494,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2978 121),(R (R Z7280 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z488,(R Z4360 u22 22),Z488,Z488⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z5432 u22 22),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R (R Z6773 u4 4) u46 46) u110 110),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨Z3280,Z7480,Z3280,Z3280⟩⟩,⟨⟨Z671,Z4640,Z671,Z671⟩,⟨(R u27 Z1401 27),(R Z5849 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2431,(R (R Z6940 u46 46) u110 110),Z2431,Z2431⟩,⟨Z3546,(R (R Z7754 u46 46) u110 110),Z3546,Z3546⟩⟩,⟨⟨Z793,(R (R (R Z4801 u8 8) u22 22) u72 72),Z793,Z793⟩,⟨(R u27 Z1565 27),(R (R Z6146 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7094 u128 128),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z4136,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u116 Z1031 116),(R Z5101 u22 22),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1904 101),(R (R Z6579 u46 46) u110 110),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7337 u46 46) u110 110),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z512,Z4440,Z512,Z512⟩,⟨(R Z1252 u72 72),(R Z5480 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2205 108),(R Z6824 u4 4),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3376,(R (R Z7533 u46 46) u110 110),Z3376,Z3376⟩⟩,⟨⟨Z703,Z4704,Z703,Z703⟩,⟨Z1476,(R Z5992 u4 4),Z1476,Z1476⟩,⟨(R u121 Z2516 121),Z6979,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3595,(R (R (R Z7807 u46 46) u110 110) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z822,(R (R Z4820 u8 8) u72 72),Z822,Z822⟩,⟨Z1620,Z6224,Z1620,Z1620⟩,⟨Z2802,Z7140,Z2802,Z2802⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z829 u72 72),(R (R Z4826 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1627,Z6254,Z1627,Z1627⟩,⟨(R u55 Z2824 55),(R Z7151 u128 128),(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4160,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1036,Z5137,Z1036,Z1036⟩,⟨(R u101 Z1938 101),Z6590,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z3106 57),Z7362,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4460,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5503 u22 22) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2255 108),(R Z6840 u4 4),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3385,Z7543,Z3385,Z3385⟩⟩,⟨⟨Z714,Z4724,Z714,Z714⟩,⟨Z1496,(R Z5997 u4 4),Z1496,Z1496⟩,⟨Z2547,(R (R Z6995 u46 46) u110 110),Z2547,Z2547⟩,⟨Z3614,(R (R (R Z7836 u46 46) u110 110) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3891,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z906 u22 22),(R (R Z4857 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1659,(R (R Z6326 u46 46) u110 110),Z1659,Z1659⟩,⟨(R u121 Z2935 121),(R Z7201 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z347 u72 72),Z4252,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1142 u85 85),Z5192,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1995 101),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z3180,Z7406,Z3180,Z3180⟩⟩,⟨⟨Z596,Z4528,Z596,Z596⟩,⟨Z1355,Z5578,Z1355,Z1355⟩,⟨(R u37 Z2294 37),(R (R Z6882 u4 4) u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3447,Z7655,Z3447,Z3447⟩⟩,⟨⟨Z752,(R (R Z4761 u8 8) u72 72),Z752,Z752⟩,⟨Z1529,Z6048,Z1529,Z1529⟩,⟨(R u116 Z2580 116),Z7028,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4020 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z933,(R (R (R Z4885 u8 8) u56 56) u72 72),Z933,Z933⟩,⟨Z1763,Z6390,Z1763,Z1763⟩,⟨(R u57 Z2951 57),Z7252,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z471,(R Z4316 u22 22),Z471,Z471⟩,⟨Z1180,Z5352,Z1180,Z1180⟩,⟨(R u57 Z2070 57),(R (R (R Z6742 u4 4) u46 46) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7453,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R Z639 u5 5),Z4592,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1389 91),(R Z5748 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2398,Z6922,Z2398,Z2398⟩,⟨Z3508,(R (R Z7718 u46 46) u110 110),Z3508,Z3508⟩⟩,⟨⟨Z772,(R (R Z4781 u8 8) u72 72),Z772,Z772⟩,⟨Z1547,(R Z6098 u128 128),Z1547,Z1547⟩,⟨(R u116 Z2675 116),Z7077,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1014 u4 4) u52 52),(R Z5020 u100 100),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1889 101),Z6538,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7298,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z498,(R Z4382 u100 100),Z498,Z498⟩,⟨Z1232,(R (R Z5450 u22 22) u56 56),Z1232,Z1232⟩,⟨(R u108 Z2159 108),(R Z6783 u4 4),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3319,(R (R Z7506 u46 46) u110 110),Z3319,Z3319⟩⟩,⟨⟨Z677,(R Z4660 u56 56),Z677,Z677⟩,⟨(R u91 Z1422 91),(R Z5871 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,Z6949,Z2443,Z2443⟩,⟨Z3568,(R (R Z7770 u46 46) u110 110),Z3568,Z3568⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4806 u8 8) u22 22) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),(R Z6166 u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2753,Z7113,Z2753,Z2753⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4832 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1635,(R (R Z6269 u46 46) u110 110),Z1635,Z1635⟩,⟨(R (R u55 (R Z2830 u53 53) 55) u56 56),Z7164,(R (R u55 (R Z2830 u53 53) 55) u56 56),(R (R u55 (R Z2830 u53 53) 55) u56 56)⟩⟩,⟨⟨Z293,Z4180,Z293,Z293⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z5162,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1960 37),(R (R Z6606 u46 46) u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z3118 57),(R (R Z7371 u46 46) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4476 u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5508 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2262 108),(R Z6848 u4 4),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3412,(R (R (R Z7556 u46 46) u110 110) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z722 u110 110),(R (R (R Z4741 u8 8) u72 72) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1501,(R (R (R Z6006 u4 4) u46 46) u110 110),Z1501,Z1501⟩,⟨Z2559,Z7001,Z2559,Z2559⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3984 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z914,(R (R (R (R Z4864 u8 8) u56 56) u72 72) u100 100),Z914,Z914⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6354,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2939 121),Z7210,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z352,Z4272,Z352,Z352⟩,⟨(R Z1146 u85 85),(R Z5221 u22 22),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6705 u128 128),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7425,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u108 Z604 108),Z4544,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1365 27),(R Z5604 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2316 101),Z6891,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3462,(R (R Z7673 u46 46) u110 110),Z3462,Z3462⟩⟩,⟨⟨Z757,(R (R Z4766 u8 8) u72 72),Z757,Z757⟩,⟨Z1534,Z6065,Z1534,Z1534⟩,⟨Z2585,Z7043,Z2585,Z2585⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4028 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z941 27),(R (R Z4889 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,Z6458,Z1787,Z1787⟩,⟨(R u57 Z2955 57),Z7262,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z480,(R (R Z4332 u22 22) u100 100),Z480,Z480⟩,⟨(R (R Z1197 u85 85) u119 119),Z5372,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u121 Z2106 121),(R Z6750 u4 4),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3267,(R Z7460 u128 128),Z3267,Z3267⟩⟩,⟨⟨Z645,(R Z4608 u56 56),Z645,Z645⟩,⟨(R u91 Z1393 91),(R Z5778 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2407,Z6929,Z2407,Z2407⟩,⟨Z3515,(R (R Z7735 u46 46) u110 110),Z3515,Z3515⟩⟩,⟨⟨Z776,(R (R Z4788 u8 8) u72 72),Z776,Z776⟩,⟨Z1551,Z6122,Z1551,Z1551⟩,⟨(R u116 Z2682 116),Z7084,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3758⟩⟩,⟨⟨⟨Z139,Z4100,Z139,Z139⟩,⟨(R u116 Z1022 116),Z5071,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1893 101),Z6550,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7311,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z504,(R Z4408 u56 56),Z504,Z504⟩,⟨Z1240,(R Z5461 u22 22),Z1240,Z1240⟩,⟨(R Z2194 u44 44),(R (R Z6792 u4 4) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3326,Z7522,Z3326,Z3326⟩⟩,⟨⟨Z685,Z4676,Z685,Z685⟩,⟨(R u91 Z1426 91),(R Z5966 u4 4),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2458 u44 44) u46 46),Z6954,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3575,(R (R Z7782 u46 46) u110 110),Z3575,Z3575⟩⟩,⟨⟨Z806,(R (R (R Z4810 u8 8) u22 22) u72 72),Z806,Z806⟩,⟨(R u91 Z1591 91),Z6198,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7122 u46 46) u110 110),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z878 u85 85),(R (R Z4841 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1646,Z6282,Z1646,Z1646⟩,⟨(R u116 Z2904 116),Z7179,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4196 u22 22),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1134,Z5175,Z1134,Z1134⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6612,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u121 Z3138 121),(R (R Z7385 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z565,Z4492,Z565,Z565⟩,⟨Z1330,Z5519,Z1330,Z1330⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6855 u4 4) u128 128),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3432,Z7633,Z3432,Z3432⟩⟩,⟨⟨Z728,(R (R Z4752 u8 8) u72 72),Z728,Z728⟩,⟨Z1510,(R Z6018 u4 4),Z1510,Z1510⟩,⟨(R Z2563 u52 52),(R Z7008 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,(R (R Z4869 u8 8) u72 72),Z922,Z922⟩,⟨Z1726,Z6366,Z1726,Z1726⟩,⟨(R u121 Z2943 121),Z7230,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4288,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z5318 u22 22),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6723 u4 4),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R Z3209 u110 110),Z7434,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4560 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1380 91),Z5641,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2325 u110 110),Z6898,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3472,Z7688,Z3472,Z3472⟩⟩,⟨⟨Z761,(R (R Z4770 u8 8) u72 72),Z761,Z761⟩,⟨Z1539,Z6070,Z1539,Z1539⟩,⟨Z2594,Z7050,Z2594,Z2594⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4040 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1812 u100 100),(R (R Z6472 u46 46) u110 110),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u121 Z2975 121),Z7269,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z484,(R Z4348 u22 22),Z484,Z484⟩,⟨Z1201,(R Z5428 u22 22),Z1201,Z1201⟩,⟨Z2137,(R (R Z6763 u4 4) u128 128),Z2137,Z2137⟩,⟨Z3274,(R (R Z7474 u46 46) u110 110),Z3274,Z3274⟩⟩,⟨⟨Z668,Z4624,Z668,Z668⟩,⟨(R u27 Z1398 27),Z5842,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2427,Z6936,Z2427,Z2427⟩,⟨Z3524,(R (R Z7742 u46 46) u110 110),Z3524,Z3524⟩⟩,⟨⟨Z783,(R (R (R Z4795 u8 8) u56 56) u72 72),Z783,Z783⟩,⟨(R u27 Z1559 27),Z6136,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2691 116),(R (R Z7089 u46 46) u110 110),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4120,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u116 Z1028 116),(R (R Z5092 u22 22) u100 100),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1898 101),(R Z6566 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3052,Z7333,Z3052,Z3052⟩⟩,⟨⟨Z509,Z4428,Z509,Z509⟩,⟨Z1249,(R (R Z5472 u22 22) u100 100),Z1249,Z1249⟩,⟨(R u108 Z2200 108),(R Z6801 u4 4),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3372,Z7528,Z3372,Z3372⟩⟩,⟨⟨Z699,Z4692,Z699,Z699⟩,⟨Z1447,(R Z5982 u4 4),Z1447,Z1447⟩,⟨(R u108 Z2479 108),Z6974,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3589,(R Z7795 u128 128),Z3589,Z3589⟩⟩,⟨⟨Z813,(R (R (R Z4816 u8 8) u72 72) u100 100),Z813,Z813⟩,⟨(R u91 Z1598 91),Z6203,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2797,Z7132,Z2797,Z2797⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z898,(R (R Z4847 u8 8) u72 72),Z898,Z898⟩,⟨(R Z1655 u128 128),Z6314,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2930 121),Z7193,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4228,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1138,Z5182,Z1138,Z1138⟩,⟨(R u55 (R u37 Z1974 37) 55),(R (R Z6661 u46 46) u110 110),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u121 Z3149 121),Z7401,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4512,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1350,Z5537,Z1350,Z1350⟩,⟨Z2276,(R (R (R Z6871 u4 4) u46 46) u110 110),Z2276,Z2276⟩,⟨Z3439,(R (R Z7646 u46 46) u110 110),Z3439,Z3439⟩⟩,⟨⟨Z739,(R (R Z4756 u8 8) u72 72),Z739,Z739⟩,⟨(R Z1521 u22 22),Z6038,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u116 Z2571 116),(R Z7015 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4004 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,(R (R Z4880 u8 8) u72 72),Z929,Z929⟩,⟨(R Z1759 u100 100),Z6371,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2947 57),Z7239,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4304,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u55 Z1158 55),Z5338,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R Z2061 u72 72),(R Z6734 u4 4),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u55 Z3220 55),Z7445,(R u55 Z3220 55),(R u55 Z3220 55)⟩⟩,⟨⟨Z621,(R (R Z4576 u56 56) u100 100),Z621,Z621⟩,⟨(R u91 Z1384 91),Z5662,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,Z6908,Z2388,Z2388⟩,⟨Z3491,Z7700,Z3491,Z3491⟩⟩,⟨⟨Z766,(R (R Z4776 u8 8) u72 72),Z766,Z766⟩,⟨Z1543,(R (R Z6080 u46 46) u110 110),Z1543,Z1543⟩,⟨(R u116 Z2623 116),Z7070,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,(R (R Z4902 u8 8) u72 72),Z985,Z985⟩,⟨Z1817,Z6498,Z1817,Z1817⟩,⟨(R u121 Z2979 121),(R (R (R Z7282 u46 46) u110 110) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z489,(R Z4368 u22 22),Z489,Z489⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z5440 u22 22),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2145 108),(R (R Z6778 u4 4) u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3283,(R Z7487 u128 128),Z3283,Z3283⟩⟩,⟨⟨Z672,Z4644,Z672,Z672⟩,⟨(R u27 Z1402 27),Z5851,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2432,Z6941,Z2432,Z2432⟩,⟨Z3550,(R (R Z7756 u46 46) u110 110),Z3550,Z3550⟩⟩,⟨⟨Z796,(R (R (R Z4802 u8 8) u22 22) u72 72),Z796,Z796⟩,⟨(R u27 Z1566 27),(R (R Z6147 u46 46) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7108,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4140,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1032,Z5116,Z1032,Z1032⟩,⟨(R u101 Z1932 101),(R (R Z6580 u46 46) u110 110),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7344,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z4444,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1253 u72 72),(R (R Z5490 u22 22) u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2222,(R Z6829 u4 4),Z2222,Z2222⟩,⟨Z3378,Z7534,Z3378,Z3378⟩⟩,⟨⟨Z705,Z4708,Z705,Z705⟩,⟨Z1483,(R Z5993 u4 4),Z1483,Z1483⟩,⟨(R u121 Z2523 121),Z6982,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3598,Z7809,Z3598,Z3598⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4821 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1621,Z6234,Z1621,Z1621⟩,⟨Z2803,Z7142,Z2803,Z2803⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z830,(R (R Z4827 u8 8) u72 72),Z830,Z830⟩,⟨Z1628,Z6256,Z1628,Z1628⟩,⟨(R (R u55 (R Z2827 u53 53) 55) u56 56),(R (R Z7158 u46 46) u110 110),(R (R u55 (R Z2827 u53 53) 55) u56 56),(R (R u55 (R Z2827 u53 53) 55) u56 56)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4164,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5141,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1941 101),Z6592,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z3111 57),(R (R Z7364 u46 46) u110 110),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4464,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5505 u22 22) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2256 108),(R (R (R Z6842 u4 4) u46 46) u110 110),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3386,(R Z7545 u128 128),Z3386,Z3386⟩⟩,⟨⟨Z718,Z4728,Z718,Z718⟩,⟨(R Z1498 u85 85),(R Z5999 u4 4),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2548,Z6996,Z2548,Z2548⟩,⟨Z3615,(R (R (R Z7841 u46 46) u110 110) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3976 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z908 u22 22),(R (R Z4858 u8 8) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6328 u46 46) u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2936 121),Z7205,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4256 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1143 u85 85),(R Z5208 u22 22),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1997 101),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z3181 u46 46),Z7408,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u108 Z598 108),Z4532,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1356,Z5579,Z1356,Z1356⟩,⟨(R u37 Z2296 37),Z6886,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3449,Z7657,Z3449,Z3449⟩⟩,⟨⟨Z753,(R (R Z4762 u8 8) u72 72),Z753,Z753⟩,⟨Z1530,Z6054,Z1530,Z1530⟩,⟨(R u116 Z2581 116),(R Z7030 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4022 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R (R Z4886 u8 8) u72 72),Z934,Z934⟩,⟨Z1765,Z6450,Z1765,Z1765⟩,⟨(R u57 Z2952 57),(R Z7256 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z472,(R Z4320 u22 22),Z472,Z472⟩,⟨Z1182,Z5361,Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R Z6743 u4 4),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3260 u128 128),(R (R Z7455 u46 46) u110 110),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z640 u5 5),Z4596,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1390 91),(R Z5749 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z6923,Z2401,Z2401⟩,⟨Z3509,(R (R Z7720 u46 46) u110 110),Z3509,Z3509⟩⟩,⟨⟨Z773,(R (R Z4782 u8 8) u72 72),Z773,Z773⟩,⟨Z1548,Z6106,Z1548,Z1548⟩,⟨(R u116 Z2677 116),Z7079,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4084 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,Z5065,Z1018,Z1018⟩,⟨(R u101 Z1890 101),Z6540,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7299,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z499,(R Z4384 u100 100),Z499,Z499⟩,⟨Z1234,(R Z5452 u22 22),Z1234,Z1234⟩,⟨(R Z2168 u110 110),(R Z6784 u4 4),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z3321,Z7507,Z3321,Z3321⟩⟩,⟨⟨Z679,Z4664,Z679,Z679⟩,⟨(R u91 Z1423 91),(R Z5954 u4 4),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2444,Z6950,Z2444,Z2444⟩,⟨Z3570,Z7771,Z3570,Z3570⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),Z6174,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),Z7115,(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1640,(R (R Z6270 u46 46) u110 110),Z1640,Z1640⟩,⟨(R u116 Z2897 116),(R Z7166 u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z294 u72 72),Z4184,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5165,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u55 (R u37 Z1961 37) 55),(R (R Z6607 u46 46) u110 110),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u121 Z3132 121),Z7374,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4480,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,Z5509,Z1307,Z1307⟩,⟨(R u108 Z2265 108),(R (R (R Z6850 u4 4) u46 46) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3413,Z7558,Z3413,Z3413⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4744 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1504,(R (R (R Z6007 u4 4) u46 46) u110 110),Z1504,Z1504⟩,⟨Z2560,(R (R Z7003 u46 46) u110 110),Z2560,Z2560⟩,Z3632⟩⟩,⟨⟨⟨Z35,(R (R Z3988 u8 8) u72 72),Z35,Z35⟩,⟨Z918,(R (R (R Z4865 u8 8) u72 72) u100 100),Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6358,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2940 121),Z7212,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z406,(R Z4276 u100 100),Z406,Z406⟩,⟨Z1147,(R Z5231 u56 56),Z1147,Z1147⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6707 u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z3206 u128 128),(R (R Z7428 u46 46) u110 110),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u108 Z606 108),Z4548,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1377 27),Z5605,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z6892,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3463,(R (R Z7675 u46 46) u110 110),Z3463,Z3463⟩⟩,⟨⟨Z758,(R (R Z4767 u8 8) u72 72),Z758,Z758⟩,⟨Z1535,Z6066,Z1535,Z1535⟩,⟨Z2586,Z7044,Z2586,Z2586⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4032 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z945 27),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,(R (R Z6469 u46 46) u110 110),Z1788,Z1788⟩,⟨(R u57 Z2956 57),(R Z7264 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z481,(R Z4336 u22 22),Z481,Z481⟩,⟨(R (R Z1198 u85 85) u119 119),Z5401,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2112,(R Z6755 u4 4),Z2112,Z2112⟩,⟨Z3268,(R (R Z7462 u46 46) u110 110),Z3268,Z3268⟩⟩,⟨⟨Z647,Z4612,Z647,Z647⟩,⟨(R u27 Z1395 27),(R (R Z5785 u56 56) u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,Z6932,Z2414,Z2414⟩,⟨Z3517,Z7736,Z3517,Z3517⟩⟩,⟨⟨Z777,(R (R (R Z4789 u8 8) u72 72) u100 100),Z777,Z777⟩,⟨Z1552,Z6126,Z1552,Z1552⟩,⟨(R u116 Z2684 116),Z7085,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3763⟩⟩,⟨⟨⟨Z181,(R Z4108 u56 56),Z181,Z181⟩,⟨(R u116 Z1025 116),Z5072,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1894 101),Z6552,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7312,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z506,Z4412,Z506,Z506⟩,⟨Z1242,(R Z5462 u22 22),Z1242,Z1242⟩,⟨(R Z2195 u44 44),(R Z6796 u4 4),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3327,Z7523,Z3327,Z3327⟩⟩,⟨⟨Z688,(R Z4680 u56 56),Z688,Z688⟩,⟨(R u91 Z1427 91),(R Z5969 u4 4),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2466 108),(R Z6958 u128 128),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3577,(R (R Z7784 u46 46) u110 110),Z3577,Z3577⟩⟩,⟨⟨Z807,(R (R (R Z4811 u8 8) u22 22) u72 72),Z807,Z807⟩,⟨(R u91 Z1592 91),Z6200,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2790,Z7128,Z2790,Z2790⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R (R Z4842 u8 8) u72 72),Z883,Z883⟩,⟨Z1649,Z6294,Z1649,Z1649⟩,⟨(R (R Z2909 u119 119) u128 128),Z7180,(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨Z298,Z4204,Z298,Z298⟩,⟨Z1135,Z5176,Z1135,Z1135⟩,⟨(R u37 Z1971 37),Z6618,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z3142 121),(R (R (R Z7387 u46 46) u110 110) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z566,Z4496,Z566,Z566⟩,⟨Z1331,Z5521,Z1331,Z1331⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R (R Z6857 u4 4) u46 46) u110 110),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3433,(R (R Z7637 u46 46) u110 110),Z3433,Z3433⟩⟩,⟨⟨Z729,(R (R (R Z4753 u8 8) u22 22) u72 72),Z729,Z729⟩,⟨Z1513,(R (R Z6026 u4 4) u128 128),Z1513,Z1513⟩,⟨(R Z2565 u52 52),(R (R Z7010 u46 46) u110 110),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3994 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,(R (R (R Z4872 u8 8) u56 56) u72 72),Z923,Z923⟩,⟨(R Z1734 u38 38),Z6368,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2944 121),(R (R Z7232 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4292,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1154,Z5327,Z1154,Z1154⟩,⟨(R Z2058 u100 100),(R (R (R Z6725 u4 4) u46 46) u110 110),(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7435,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4564 u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1381 91),(R Z5648 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R Z6900 u128 128),Z2382,Z2382⟩,⟨Z3475,(R (R Z7691 u46 46) u110 110),Z3475,Z3475⟩⟩,⟨⟨Z763,(R (R Z4771 u8 8) u72 72),Z763,Z763⟩,⟨Z1540,(R (R Z6077 u46 46) u110 110),Z1540,Z1540⟩,⟨(R u55 Z2606 55),(R (R Z7062 u46 46) u110 110),(R u55 Z2606 55),(R u55 Z2606 55)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4044 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z973 91),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1813 u100 100),Z6474,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2976 121),(R Z7271 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z485,(R Z4352 u22 22),Z485,Z485⟩,⟨Z1206,(R Z5430 u22 22),Z1206,Z1206⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6768 u4 4),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨Z3276,(R (R Z7476 u46 46) u110 110),Z3276,Z3276⟩⟩,⟨⟨Z669,Z4628,Z669,Z669⟩,⟨(R u27 Z1399 27),(R Z5847 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2429,Z6937,Z2429,Z2429⟩,⟨Z3525,Z7743,Z3525,Z3525⟩⟩,⟨⟨Z787,(R (R (R Z4799 u8 8) u22 22) u72 72),Z787,Z787⟩,⟨(R u27 Z1560 27),Z6138,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2695 116),Z7090,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3784⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4124,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1029,(R Z5095 u22 22),Z1029,Z1029⟩,⟨(R u101 Z1899 101),(R (R Z6577 u46 46) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7334,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z510,(R Z4432 u100 100),Z510,Z510⟩,⟨(R Z1250 u72 72),(R Z5473 u22 22),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2201 108),(R Z6820 u4 4),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3373,(R Z7530 u128 128),Z3373,Z3373⟩⟩,⟨⟨Z700,(R Z4696 u56 56),Z700,Z700⟩,⟨(R u21 Z1455 21),(R Z5986 u4 4),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z6976 u46 46) u110 110),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3591,(R (R Z7803 u46 46) u110 110),Z3591,Z3591⟩⟩,⟨⟨Z815,(R (R Z4818 u8 8) u72 72),Z815,Z815⟩,⟨Z1603,(R (R Z6210 u46 46) u110 110),Z1603,Z1603⟩,⟨Z2800,(R Z7136 u128 128),Z2800,Z2800⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R (R (R Z4849 u8 8) u72 72) u100 100),Z899,Z899⟩,⟨(R Z1656 u128 128),Z6317,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2931 121),Z7194,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4232,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1139,(R Z5188 u56 56),Z1139,Z1139⟩,⟨(R u101 Z1985 101),(R (R Z6662 u46 46) u110 110),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z3155,Z7402,Z3155,Z3155⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4516 u100 100),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1351,(R Z5538 u56 56),Z1351,Z1351⟩,⟨(R u37 Z2287 37),(R (R (R (R Z6873 u4 4) u46 46) u110 110) u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3441,Z7647,Z3441,Z3441⟩⟩,⟨⟨Z747,(R (R Z4757 u8 8) u72 72),Z747,Z747⟩,⟨(R Z1524 u22 22),Z6041,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2577,(R (R Z7022 u46 46) u110 110),Z2577,Z2577⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4008 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,(R (R Z4881 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1760 u100 100),Z6372,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2948 57),(R (R Z7242 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z455,Z4308,Z455,Z455⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5340,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R (R Z2062 u72 72) u100 100),(R Z6738 u4 4),(R (R Z2062 u72 72) u100 100),(R (R Z2062 u72 72) u100 100)⟩,⟨Z3221,(R (R Z7447 u46 46) u110 110),Z3221,Z3221⟩⟩,⟨⟨Z628,(R Z4580 u100 100),Z628,Z628⟩,⟨(R u91 Z1385 91),Z5691,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,(R (R Z6911 u46 46) u110 110),Z2389,Z2389⟩,⟨Z3493,Z7702,Z3493,Z3493⟩⟩,⟨⟨Z768,(R (R Z4777 u8 8) u72 72),Z768,Z768⟩,⟨Z1544,Z6081,Z1544,Z1544⟩,⟨(R u116 Z2630 116),Z7072,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4064 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R (R Z4903 u8 8) u72 72),Z989,Z989⟩,⟨Z1819,(R (R Z6510 u46 46) u110 110),Z1819,Z1819⟩,⟨(R u121 Z2980 121),Z7284,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z492,Z4372,Z492,Z492⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z5441 u22 22),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2147 108),(R Z6779 u4 4),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3288 u56 56),Z7502,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z673,Z4648,Z673,Z673⟩,⟨(R u27 Z1403 27),Z5852,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2433,Z6943,Z2433,Z2433⟩,⟨Z3551,(R (R (R Z7758 u46 46) u110 110) u128 128),Z3551,Z3551⟩⟩,⟨⟨(R Z798 u8 8),(R (R (R (R Z4803 u8 8) u22 22) u72 72) u100 100),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),(R (R Z6148 u46 46) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7109,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3810⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4150 u100 100),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1033 116),Z5131,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1934 101),Z6581,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7347 u46 46) u110 110),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u27 Z520 27),Z4448,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5491 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2250 108),(R Z6830 u4 4),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3380,Z7536,Z3380,Z3380⟩⟩,⟨⟨Z708,(R Z4712 u56 56),Z708,Z708⟩,⟨Z1489,(R Z5994 u4 4),Z1489,Z1489⟩,⟨(R u121 Z2532 121),Z6983,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3599,(R Z7811 u128 128),Z3599,Z3599⟩⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4822 u8 8) u56 56) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1622,Z6238,Z1622,Z1622⟩,⟨Z2804,(R Z7144 u128 128),Z2804,Z2804⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z833 1),(R (R (R Z4828 u8 8) u72 72) u100 100),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1629,Z6258,Z1629,Z1629⟩,⟨(R (R u55 (R Z2828 u53 53) 55) u56 56),(R (R Z7160 u46 46) u110 110),(R (R u55 (R Z2828 u53 53) 55) u56 56),(R (R u55 (R Z2828 u53 53) 55) u56 56)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4168,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5158,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z1958,(R Z6598 u128 128),Z1958,Z1958⟩,⟨(R u57 Z3112 57),Z7367,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4468,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5506 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),(R Z6845 u4 4),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3388,(R (R Z7552 u46 46) u110 110),Z3388,Z3388⟩⟩,⟨⟨(R Z719 u110 110),Z4732,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1499 u85 85),(R Z6000 u4 4),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2551,Z6998,Z2551,Z2551⟩,⟨Z3616,(R Z7847 u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3980 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z909 u22 22),(R (R (R Z4861 u8 8) u72 72) u100 100),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6338,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2937 121),Z7207,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z349 u72 72),Z4260,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1144 u85 85),(R Z5213 u22 22),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1999 101),Z6678,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z3193,(R Z7410 u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u108 Z600 108),Z4536,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1357,(R Z5583 u56 56),Z1357,Z1357⟩,⟨(R Z2299 u46 46),Z6887,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3456,(R (R Z7661 u46 46) u110 110),Z3456,Z3456⟩⟩,⟨⟨Z754,(R (R (R Z4764 u8 8) u56 56) u72 72),Z754,Z754⟩,⟨Z1531,Z6062,Z1531,Z1531⟩,⟨(R u116 Z2582 116),(R Z7035 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4024 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R (R Z4887 u8 8) u72 72),Z935,Z935⟩,⟨Z1773,Z6454,Z1773,Z1773⟩,⟨(R u57 Z2953 57),(R (R Z7259 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z475,(R Z4324 u22 22),Z475,Z475⟩,⟨(R Z1195 u85 85),Z5370,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2096 121),(R Z6745 u4 4),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z3262 u119 119) u128 128),Z7456,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨(R Z642 u5 5),Z4600,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1391 91),Z5751,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2402,Z6924,Z2402,Z2402⟩,⟨Z3510,(R (R (R Z7722 u46 46) u110 110) u128 128),Z3510,Z3510⟩⟩,⟨⟨Z774,(R (R Z4783 u8 8) u72 72),Z774,Z774⟩,⟨Z1549,Z6110,Z1549,Z1549⟩,⟨(R u116 Z2678 116),(R Z7081 u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1019 116),Z5066,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1891 101),(R (R Z6546 u46 46) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7301 u46 46) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z500,Z4396,Z500,Z500⟩,⟨Z1236,(R Z5457 u22 22),Z1236,Z1236⟩,⟨Z2170,(R (R (R Z6787 u4 4) u46 46) u110 110),Z2170,Z2170⟩,⟨Z3322,Z7512,Z3322,Z3322⟩⟩,⟨⟨Z682,Z4668,Z682,Z682⟩,⟨(R u91 Z1424 91),(R Z5958 u4 4),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2445,Z6951,Z2445,Z2445⟩,⟨Z3572,Z7773,Z3572,Z3572⟩⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4808 u8 8) u22 22) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),Z6186,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),Z7118,(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z859 65),(R (R Z4836 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1643,(R (R Z6272 u46 46) u110 110),Z1643,Z1643⟩,⟨(R u116 Z2898 116),(R Z7171 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z295 u72 72),Z4188,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1132,Z5171,Z1132,Z1132⟩,⟨(R u37 Z1962 37),(R (R Z6608 u46 46) u110 110),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z3136 121),(R Z7376 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4484,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1324,Z5510,Z1324,Z1324⟩,⟨(R u108 Z2268 108),(R Z6851 u4 4),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3415,(R Z7560 u128 128),Z3415,Z3415⟩⟩,⟨⟨Z724,(R (R (R Z4747 u8 8) u56 56) u72 72),Z724,Z724⟩,⟨Z1506,(R (R (R Z6008 u4 4) u46 46) u110 110),Z1506,Z1506⟩,⟨Z2561,Z7004,Z2561,Z2561⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,(R (R (R Z4866 u8 8) u72 72) u100 100),Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6362,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2941 121),Z7228,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4280,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1148,(R (R Z5273 u56 56) u100 100),Z1148,Z1148⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6721 u4 4),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7429,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z608,Z4552,Z608,Z608⟩,⟨(R u91 Z1378 91),Z5606,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),(R (R Z6895 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3465,(R (R (R Z7677 u46 46) u110 110) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z759,(R (R Z4768 u8 8) u72 72),Z759,Z759⟩,⟨Z1537,Z6067,Z1537,Z1537⟩,⟨Z2587,(R (R Z7047 u46 46) u110 110),Z2587,Z2587⟩,Z3694⟩⟩,⟨⟨⟨Z87,(R (R (R Z4034 u8 8) u56 56) u72 72),Z87,Z87⟩,⟨(R u27 Z954 27),(R (R Z4893 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1791,(R (R Z6470 u46 46) u110 110),Z1791,Z1791⟩,⟨(R u121 Z2973 121),(R (R Z7266 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z482,(R Z4340 u22 22),Z482,Z482⟩,⟨(R Z1199 u119 119),(R Z5418 u22 22),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2117,(R (R (R Z6758 u4 4) u46 46) u110 110),Z2117,Z2117⟩,⟨Z3270,Z7463,Z3270,Z3270⟩⟩,⟨⟨Z665,Z4616,Z665,Z665⟩,⟨(R u27 Z1396 27),(R Z5787 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2415,Z6934,Z2415,Z2415⟩,⟨Z3519,Z7738,Z3519,Z3519⟩⟩,⟨⟨Z780,(R (R Z4791 u8 8) u72 72),Z780,Z780⟩,⟨(R u27 Z1554 27),Z6130,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2686 116),Z7086,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3775⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4112,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1026,(R Z5089 u22 22),Z1026,Z1026⟩,⟨(R u101 Z1895 101),Z6558,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7314 u46 46) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z507,Z4416,Z507,Z507⟩,⟨Z1245,(R Z5463 u22 22),Z1245,Z1245⟩,⟨(R u108 Z2197 108),(R Z6797 u4 4),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3339,(R (R Z7525 u46 46) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R Z694 u46 46),Z4684,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u91 Z1428 91),(R Z5970 u4 4),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2468 108),Z6972,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3578,(R (R (R Z7786 u46 46) u110 110) u128 128),Z3578,Z3578⟩⟩,⟨⟨Z809,(R (R (R Z4812 u8 8) u22 22) u72 72),Z809,Z809⟩,⟨(R u91 Z1596 91),Z6201,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2792,Z7129,Z2792,Z2792⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R (R (R Z4845 u8 8) u56 56) u72 72),Z887,Z887⟩,⟨Z1653,Z6310,Z1653,Z1653⟩,⟨(R u57 Z2924 57),(R (R Z7182 u46 46) u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z300,Z4212,Z300,Z300⟩,⟨Z1136,Z5177,Z1136,Z1136⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6620,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u121 Z3143 121),Z7389,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z577,(R Z4500 u56 56),Z577,Z577⟩,⟨Z1344,Z5529,Z1344,Z1344⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z6862 u4 4) u128 128),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3434,Z7643,Z3434,Z3434⟩⟩,⟨⟨Z733,(R (R Z4754 u8 8) u72 72),Z733,Z733⟩,⟨Z1516,Z6030,Z1516,Z1516⟩,⟨(R u116 Z2568 116),Z7011,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3996 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,(R (R Z4876 u8 8) u72 72),Z924,Z924⟩,⟨(R Z1735 u38 38),Z6369,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2945 121),Z7235,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4296,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u55 Z1155 55),Z5329,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R (R Z2059 u72 72) u100 100),(R (R Z6730 u4 4) u128 128),(R (R Z2059 u72 72) u100 100),(R (R Z2059 u72 72) u100 100)⟩,⟨Z3211,(R (R Z7438 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z612,(R Z4568 u100 100),Z612,Z612⟩,⟨(R u91 Z1382 91),(R Z5659 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2385,Z6903,Z2385,Z2385⟩,⟨Z3488,Z7697,Z3488,Z3488⟩⟩,⟨⟨Z764,(R (R Z4772 u8 8) u72 72),Z764,Z764⟩,⟨Z1541,(R (R Z6078 u46 46) u110 110),Z1541,Z1541⟩,⟨(R u55 Z2613 55),Z7065,(R u55 Z2613 55),(R u55 Z2613 55)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4048 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1814 u100 100),Z6482,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2977 121),(R (R Z7278 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z486,(R (R Z4356 u22 22) u56 56),Z486,Z486⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z5431 u22 22),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z6770 u4 4),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨Z3277,(R (R (R Z7478 u46 46) u110 110) u128 128),Z3277,Z3277⟩⟩,⟨⟨Z670,(R Z4636 u56 56),Z670,Z670⟩,⟨(R u27 Z1400 27),(R Z5848 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2430,Z6938,Z2430,Z2430⟩,⟨Z3545,(R Z7747 u128 128),Z3545,Z3545⟩⟩,⟨⟨Z789,(R (R (R Z4800 u8 8) u22 22) u72 72),Z789,Z789⟩,⟨(R u27 Z1564 27),(R (R Z6145 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7092,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3786⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R Z4132 u22 22),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u116 Z1030 116),(R Z5100 u22 22),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1901 101),(R (R Z6578 u46 46) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z3074 u52 52),Z7335,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z511,Z4436,Z511,Z511⟩,⟨(R Z1251 u72 72),(R Z5478 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2203 108),(R (R (R Z6823 u4 4) u46 46) u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3375,Z7531,Z3375,Z3375⟩⟩,⟨⟨Z702,Z4700,Z702,Z702⟩,⟨Z1470,(R Z5990 u4 4),Z1470,Z1470⟩,⟨(R u57 Z2490 57),Z6977,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3593,(R (R Z7805 u46 46) u110 110),Z3593,Z3593⟩⟩,⟨⟨Z819,(R (R Z4819 u8 8) u72 72),Z819,Z819⟩,⟨Z1606,Z6222,Z1606,Z1606⟩,⟨Z2801,(R (R Z7139 u46 46) u110 110),Z2801,Z2801⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u22 22),(R (R (R Z4855 u8 8) u56 56) u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1657 u128 128),Z6319,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2933 121),(R (R Z7196 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4240 u56 56),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1140,Z5190,Z1140,Z1140⟩,⟨(R u101 Z1986 101),(R (R Z6663 u46 46) u110 110),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z3158,Z7403,Z3158,Z3158⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4520,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1352,Z5540,Z1352,Z1352⟩,⟨(R u37 Z2290 37),(R Z6875 u4 4),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3443,Z7649,Z3443,Z3443⟩⟩,⟨⟨Z749,(R (R (R Z4758 u8 8) u72 72) u100 100),Z749,Z749⟩,⟨Z1527,Z6042,Z1527,Z1527⟩,⟨(R u116 Z2578 116),(R (R Z7024 u46 46) u110 110),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4012 u8 8) u72 72) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z931,(R (R Z4882 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1761 u100 100),(R (R Z6378 u46 46) u110 110),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2949 57),Z7248,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z459,Z4312,Z459,Z459⟩,⟨(R u55 Z1167 55),Z5341,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z2063 u72 72) u100 100),(R Z6739 u4 4),(R (R Z2063 u72 72) u100 100),(R (R Z2063 u72 72) u100 100)⟩,⟨Z3234,Z7450,Z3234,Z3234⟩⟩,⟨⟨Z634,(R Z4584 u100 100),Z634,Z634⟩,⟨(R u91 Z1387 91),Z5746,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,Z6914,Z2392,Z2392⟩,⟨Z3495,(R Z7704 u128 128),Z3495,Z3495⟩⟩,⟨⟨Z770,(R (R Z4778 u8 8) u72 72),Z770,Z770⟩,⟨Z1545,Z6082,Z1545,Z1545⟩,⟨(R Z2646 u119 119),Z7073,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1011 u52 52),(R Z4953 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1879 37),(R (R Z6512 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2981 121),(R Z7291 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z496,Z4376,Z496,Z496⟩,⟨Z1229,(R Z5443 u22 22),Z1229,Z1229⟩,⟨(R u108 Z2157 108),(R Z6781 u4 4),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z3289 u56 56),Z7503,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z674,Z4652,Z674,Z674⟩,⟨(R u27 Z1404 27),(R Z5869 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2434,(R Z6945 u128 128),Z2434,Z2434⟩,⟨Z3563,Z7760,Z3563,Z3563⟩⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4804 u8 8) u22 22) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1572 27),Z6150,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2732 101),Z7110,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3811⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4152 u100 100),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1034 116),Z5132,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1935 101),Z6582,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7356 u46 46) u110 110),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u27 Z522 27),Z4452,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5493 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2252 108),(R (R (R Z6833 u4 4) u46 46) u110 110),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3382,(R (R Z7540 u46 46) u110 110),Z3382,Z3382⟩⟩,⟨⟨Z709,(R Z4716 u56 56),Z709,Z709⟩,⟨(R Z1494 u85 85),(R Z5995 u4 4),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2537,(R (R Z6986 u46 46) u110 110),Z2537,Z2537⟩,⟨Z3603,(R Z7816 u128 128),Z3603,Z3603⟩⟩,⟨⟨Z826,(R (R Z4823 u8 8) u72 72),Z826,Z826⟩,⟨Z1625,Z6246,Z1625,Z1625⟩,⟨Z2805,(R (R Z7146 u46 46) u110 110),Z2805,Z2805⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28580 ok28580)
