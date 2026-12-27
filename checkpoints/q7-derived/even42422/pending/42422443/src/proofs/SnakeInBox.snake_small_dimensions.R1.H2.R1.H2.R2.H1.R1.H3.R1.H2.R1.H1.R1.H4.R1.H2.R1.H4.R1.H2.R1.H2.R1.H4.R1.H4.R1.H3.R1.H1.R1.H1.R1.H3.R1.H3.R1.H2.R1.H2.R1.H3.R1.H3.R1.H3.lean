import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s36160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 57349) (lf 57349)) (node (lf 24741763391523) (lf 1080973871933161496) (lf 24741763391523) (lf 24741763391523)) (node (lf 12819325103) (lf 9150666042126304673878) (lf 12819325103) (lf 12819325103)) (node (lf 7584129065) (lf 8707709956493916209164) (lf 7584129065) (lf 7584129065))) (node (node (lf 106507) (lf 3318163) (lf 106507) (lf 106507)) (node (lf 12550791331) (lf 1035944472997429276) (lf 12550791331) (lf 12550791331)) (node (lf 1941709) (lf 999897532962947084) (lf 1941709) (lf 1941709)) (node (lf 8657969201) (lf 9445453626350655242266) (lf 8657969201) (lf 8657969201))) (node (node (lf 466969) (lf 864776900026302492) (lf 466969) (lf 466969)) (node (lf 132503030833297) (lf 9371954888128416448552) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549304248956272664) (lf 1153018270221000752) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8523833403) (lf 8191291207615796346916) (lf 8523833403) (lf 8523833403))) (node (node (lf 52229017165851) (lf 136352864796792) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751533025091634) (lf 8265006138411358617658) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025097375) (lf 8117306057544056471560) (lf 123710025097375) (lf 123710025097375)) (lf 70926621089857))) (node (node (node (lf 872488965) (lf 3375413) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 9150593950447406153752) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268019740704) (lf 1135039062928752752) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930667) (lf 936833390257324046) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1215997190170861578) (lf 3211631) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 59926403915789) (lf 9298275991627431346204) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858284177) (lf 135803645329422) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007251) (lf 9445579727140221845530) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957988797898440714) (lf 1116979578671136798) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466531) (lf 7084387488397454164012) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 1062963873282097232) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 9445723854422925869104) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 999903581619609754) (lf 1117015862554853472) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 33539064504349) (lf 1080990367291932736) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332689952801) (lf 8191291192222633558024) (lf 53332689952801) (lf 53332689952801)) (lf 141303419248833))) (node (node (node (lf 122887) (lf 3547567) (lf 122887) (lf 122887)) (node (lf 11342766243) (lf 1035920283741257756) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545760) (lf 806232303356608520) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104127590605) (lf 990882084149297166) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130304812916909) (lf 1080990365010231326) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698586323) (lf 1112503467505221658) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 8707601881097975398432) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361947) (lf 1026915282704957484) (lf 6241361947) (lf 6241361947)) (node (lf 516153) (lf 9298167914032467279916) (lf 516153) (lf 516153)) (node (lf 123709890977949) (lf 8707493781512778776584) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 9445723872015111913552) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521357631633) (lf 900805697581842456) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714830349899516968988) (lf 1117015866312949856) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490593) (lf 999876089398542348) (lf 141302345490593) (lf 141302345490593)) (lf 3260681))) (node (node (node (lf 92919001325703) (lf 3260753) (lf 92919001325703) (lf 92919001325703)) (node (lf 89462576903014139050622984) (lf 900818891990007836) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027399305) (lf 76973800013836) (lf 14027399305) (lf 14027399305)) (node (lf 8657969261) (lf 999913472794427406) (lf 8657969261) (lf 8657969261))) (node (node (lf 10182981059645553131524) (lf 864774701003046936) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 104465417232550) (lf 8855274917277769089064) (lf 104465417232550) (lf 104465417232550)) (node (lf 1108007568553951382) (lf 806241101328810020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089207) (lf 9445669802431304302624) (lf 2089207) (lf 2089207))) (node (node (lf 121506840682651) (lf 954865385248292922) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543157) (lf 8265006135112823734324) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701915) (lf 7674539163777948139528) (lf 69825498701915) (lf 69825498701915)) (lf 70927023841393)) (node (node (lf 123708011454609) (lf 9297933715856727310360) (lf 123708011454609) (lf 123708011454609)) (node (lf 9298023808194401697964) (lf 8412679184486756958292) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069)) (lf 3195157)))) (node (node (node (node (lf 155655) (lf 3260709) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 7896161310237346398232) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 1135033564967960672) (lf 17114325167) (lf 17114325167)) (node (lf 197919610011688) (lf 8707800028486463782924) (lf 197919610011688) (lf 197919610011688))) (node (node (lf 1206980094170578948) (lf 3178857) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128655344124076) (lf 8412679153700431380508) (lf 128655344124076) (lf 128655344124076)) (node (lf 15906480269) (lf 1153057303689166860) (lf 15906480269) (lf 15906480269)) (node (lf 132507057660081) (lf 8117306067439661121562) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715631349897) (lf 1008892088102420508) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607889) (lf 1117019162700349480) (lf 132504104607889) (lf 132504104607889)) (node (lf 8255152219) (lf 990895284127760444) (lf 8255152219) (lf 8255152219)) (node (lf 16980598971) (lf 9445732855025110859812) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915343) (lf 1026937272937513044) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 9150539925943575281722) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161194654) (lf 6936768480020026228744) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 116061638510494949099438144))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 1080990364607578136) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691323553) (lf 9372081028500401651824) (lf 106115691323553) (lf 106115691323553)) (node (lf 13429734148749317144620) (lf 1153006175592333326) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 97317584773261) (lf 3342703) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879686285) (lf 8855193846986918133790) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353737) (lf 135805524606990) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 9445669799132769419290) (lf 2023635) (lf 2023635))) (node (node (lf 837756402579759250) (lf 109962438246440) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639461) (lf 9298023798844391161900) (lf 3825639461) (lf 3825639461)) (node (lf 68725718605853) (lf 1062970470351863900) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 8117504244514963456060) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18144022470681) (lf 1117018061578109028) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860061) (lf 9298276011418640646208) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321697) (lf 8707854069482969071624) (lf 6510321697) (lf 6510321697)) (lf 9482770504547611443392))) (node (node (node (lf 11208302727) (lf 3260743) (lf 11208302727) (lf 11208302727)) (node (lf 11745419427) (lf 6862963500321660567580) (lf 11745419427) (lf 11745419427)) (node (lf 15369674953) (lf 806241099449761800) (lf 15369674953) (lf 15369674953)) (node (lf 8855504637150434525356) (lf 846773490995822606) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 679955) (lf 3441023) (lf 679955) (lf 679955)) (node (lf 130303739076749) (lf 8264916056523206393896) (lf 130303739076749) (lf 130303739076749)) (node (lf 981902380739747986) (lf 1062947928685772826) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712114389) (lf 8117360113933724549152) (lf 16712114389) (lf 16712114389))) (node (node (lf 2214830093) (lf 1008901983707070510) (lf 2214830093) (lf 2214830093)) (node (lf 1515687) (lf 1135033561478299692) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 738665108095483912) (lf 123709890928797) (lf 123709890928797)) (node (lf 2089087) (lf 9445732885811436437596) (lf 2089087) (lf 2089087))) (node (node (lf 123705863954585) (lf 6346391613663047041048) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399665309) (lf 1080989268317175908) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345375905) (lf 6051225687487578062860) (lf 141302345375905) (lf 141302345375905)) (lf 3195149))) (node (node (node (lf 92919001325701) (lf 3227993) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716705222821) (lf 8855247889082935050268) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695949) (lf 806232303625043980) (lf 1695949) (lf 1695949)) (node (lf 925777) (lf 1062970465587003406) (lf 925777) (lf 925777))) (node (node (lf 10268893319) (lf 1008889889079164952) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 1080973873006903336) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 990890335318802468) (lf 8120885333) (lf 8120885333)) (node (lf 991349) (lf 6936768495413189017636) (lf 991349) (lf 991349))) (node (node (lf 103914654638221) (lf 1116994971833925690) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622761) (lf 126457260441652) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 9445426594857286320136) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808609)) (node (node (lf 8265006124671624773776) (lf 7822230218754297856024) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9298023808193998979228) (lf 9150593983432754987092) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676963) (lf 8191093036038052151308) (lf 15906676963) (lf 15906676963)) (lf 3326229)))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 9150539907251877609496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567473) (lf 9298276029010826690656) (lf 70922862567473) (lf 70922862567473)) (node (lf 893035) (lf 9445723834631716569100) (lf 893035) (lf 893035))) (node (node (lf 95118293082253) (lf 3342697) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350181) (lf 9298167905236374257692) (lf 33538393350181) (lf 33538393350181)) (node (lf 184725470445649) (lf 135800423710734) (lf 184725470445649) (lf 184725470445649)) (node (lf 132506990543024) (lf 8117360110635189665818) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 101165338640520) (lf 810734804009386014) (lf 101165338640520) (lf 101165338640520)) (node (lf 8855301943827497320592) (lf 9372062974519473537064) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8255135771) (lf 1062952878165819452) (lf 8255135771) (lf 8255135771)) (node (lf 16846119099) (lf 8707709976285125509168) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014166282395) (lf 1135023663994601556) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845856923) (lf 1080973874617516096) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 8707655911099364409352) (lf 1843297) (lf 1843297)) (lf 141304359002305))) (node (node (node (lf 1122437) (lf 3522875) (lf 1122437) (lf 1122437)) (node (lf 125906229436549) (lf 9372062965723380514840) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557105825) (lf 74770213355528) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507057873125) (lf 936836688792256526) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 114909770817673) (lf 3539315) (lf 114909770817673) (lf 114909770817673)) (node (lf 15906218149) (lf 8855301933377975222302) (lf 15906218149) (lf 15906218149)) (node (lf 8855446076609906966728) (lf 1112477079225761818) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056371) (lf 8707863086577828479002) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952621714) (lf 1080956279210246184) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 1117002670294368300) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718556701) (lf 630578715562180616) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 8191345264005464424508) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293663) (lf 1135039057157390448) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221912093) (lf 1144030867007455316) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510223393) (lf 9445795890026731372552) (lf 6510223393) (lf 6510223393)) (lf 3227907))) (node (node (node (lf 9740061028098481635332) (lf 3195211) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503515783) (lf 8264916049926136627228) (lf 15503515783) (lf 15503515783)) (node (lf 116561924391044) (lf 936847137911209992) (lf 116561924391044) (lf 116561924391044)) (node (lf 8523751531) (lf 1062946276330831886) (lf 8523751531) (lf 8523751531))) (node (node (lf 945853788618670227) (lf 3309953) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3288719399) (lf 9297933724652820332584) (lf 3288719399) (lf 3288719399)) (node (lf 16443482325) (lf 806241101060374560) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 7674692299359418548256) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521677) (lf 837768496401563700) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466535) (lf 9372062976718496792620) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344076) (lf 990866690986328072) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358756543)) (node (node (lf 106113677893785) (lf 7895963151853741735960) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138605) (lf 138553901777020) (lf 106115557138605) (lf 106115557138605)) (node (lf 1153045214564843680) (lf 6051252709085342334988) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326221))) (node (node (node (lf 110512261177481) (lf 3244381) (lf 110512261177481) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 8265006121918684200988) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925327) (lf 792710508217499660) (lf 1925327) (lf 1925327)) (node (lf 7583965233) (lf 1153051255569743886) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671546503) (lf 1134990678645768216) (lf 10671546503) (lf 10671546503)) (node (lf 11216124835161333661736) (lf 8855392010868080934952) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120885273) (lf 1112492473865175088) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284664) (lf 8707655926492527198244) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 846764701413228684) (lf 1116998270368809024) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526425) (lf 8855401024664405458996) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 7674566185375712411656) (lf 69825364418591) (lf 69825364418591)) (lf 70927023611969)) (node (node (lf 2617548835) (lf 9371756720948718764056) (lf 2617548835) (lf 2617548835)) (node (lf 8523358271) (lf 9150666041026793046100) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 7674638245168773726220) (lf 134706081079461) (lf 134706081079461)) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 9150548914451132366872) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96716463925156082222497824) (lf 1117019166726881380) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925347) (lf 720660604922314766) (lf 1925347) (lf 1925347))) (node (node (lf 918828892453732493) (lf 3260781) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 59927477755949) (lf 1117019161895043100) (lf 59927477755949) (lf 59927477755949)) (node (lf 184725470445649) (lf 103366105989134) (lf 184725470445649) (lf 184725470445649)) (node (lf 111830139851395718072385586) (lf 7674692296060883664922) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437673631771) (lf 963857191340261406) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 8264952087519248678956) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 999913472794427443) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492573) (lf 8707800048277673082928) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592731) (lf 1144031962760986710) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026797) (lf 8855446067257749012544) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338129) (lf 8191201120230085984264) (lf 6510338129) (lf 6510338129)) (lf 141304224751809))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 6346436651858344083484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197695649) (lf 693629112828510216) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091621) (lf 1153009474127265806) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936836693155217544) (lf 3219847) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103915728511141) (lf 1035945572643291166) (lf 103915728511141) (lf 103915728511141)) (node (lf 8855446076609906933904) (lf 1112485875318915098) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056518695862450) (lf 6936714450018637217824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 109962706681900) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857885867424759972) (lf 9298113870836938735660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492372788973043740) (lf 6936606350433440595976) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664395965) (lf 9445732868219250393148) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625612834976808796184) (lf 1144052853481914492) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 1117010368754810966) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 792710503452491788) (lf 141302345490653) (lf 141302345490653)) (lf 3383707))) (node (node (node (lf 1188972293469052932) (lf 3342667) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3825541157) (lf 6641611578635998052380) (lf 3825541157) (lf 3825541157)) (node (lf 2670678) (lf 1062947927477813256) (lf 2670678) (lf 2670678)) (node (lf 1648386740367212590) (lf 999902477677985806) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 10182836931263069306884) (lf 702645114417414168) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 4228243471) (lf 8264952085320225423400) (lf 4228243471) (lf 4228243471)) (node (lf 778327) (lf 1112503467907874848) (lf 778327) (lf 778327)) (node (lf 991351) (lf 9445579730438756728864) (lf 991351) (lf 991351))) (node (node (lf 6241624093) (lf 1116991673299042356) (lf 6241624093) (lf 6241624093)) (node (lf 2023615) (lf 8264979113515059462196) (lf 2023615) (lf 2023615)) (node (lf 9298154428528259072156) (lf 5903651732698609958920) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1153061708849987774)) (node (node (lf 123708011454621) (lf 6862963498122637312024) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905971885) (lf 1144046260170244208) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 8117288045344570212364) (lf 15772459235) (lf 15772459235)) (lf 3260687))) (node (node (node (lf 7379454313395251101828) (lf 3162463) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828759099802173576) (lf 1008916278163537948) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14832771277) (lf 936847138179645452) (lf 14832771277) (lf 14832771277)) (node (lf 70926084186193) (lf 7674566195271317061658) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 204823) (lf 774704907478728732) (lf 204823) (lf 204823)) (node (lf 106114751783057) (lf 9150548923247225389096) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120967193) (lf 999897535378866224) (lf 8120967193) (lf 8120967193)) (node (lf 8523849851) (lf 8191201135623248773156) (lf 8523849851) (lf 8523849851))) (node (node (lf 990895282651873420) (lf 123158725263456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711622809) (lf 1117019163505655860) (lf 16711622809) (lf 16711622809)) (node (lf 12913288357932668993566) (lf 9445453616455050592264) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 70926889525345)) (node (node (lf 1368227) (lf 954873082366558232) (lf 1368227) (lf 1368227)) (node (lf 12953575611) (lf 9371954913417183887446) (lf 12953575611) (lf 12953575611)) (node (lf 16510673122) (lf 9445525676248111906828) (lf 16510673122) (lf 16510673122)) (lf 3178785))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 1117002668952191000) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 9298239994716249522262) (lf 12819325087) (lf 12819325087)) (node (lf 8120999977) (lf 9445579719443640451084) (lf 8120999977) (lf 8120999977))) (node (node (lf 122891) (lf 3342687) (lf 122891) (lf 122891)) (node (lf 15772115119) (lf 8855392004271011168284) (lf 15772115119) (lf 15772115119)) (node (lf 1679501) (lf 1112511163147206668) (lf 1679501) (lf 1679501)) (node (lf 7583965233) (lf 6493992588950267789338) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214797321) (lf 109961632940060) (lf 2214797321) (lf 2214797321)) (node (lf 106114751733905) (lf 1035953269895888936) (lf 106114751733905) (lf 106114751733905)) (node (lf 1549304248956256280) (lf 1153057306105086000) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114833147) (lf 8707800041680603316260) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022421519) (lf 138551888052348) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 8855301948771138011194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699514015) (lf 8191093033839028895752) (lf 140202699514015) (lf 140202699514015)) (lf 70926620958785))) (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 9371954879332323426328) (lf 125905692565667) (lf 125905692565667)) (node (lf 96718788228420168508112928) (lf 1144046262183510128) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 68727060930661) (lf 990876586591076366) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 88520417976457) (lf 3244399) (lf 88520417976457) (lf 88520417976457)) (node (lf 59927477723149) (lf 9372080982320913285148) (lf 59927477723149) (lf 59927477723149)) (node (lf 132506252353743) (lf 120958292295694) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007219) (lf 8117504225823265783834) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 1134993977180651550) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466515) (lf 8264979109117012951084) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 1112518864292118608) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 8707863098672456384560) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581619609750) (lf 1135030261064368224) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 68723570860085) (lf 9150666030031676768320) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 8707800026287440527368) (lf 70925010329633) (lf 70925010329633)) (lf 9482770506747171700960))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 8855193845887406506012) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595480224) (lf 1112477078017802248) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104127590573) (lf 999889283538255886) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 6641602578033813061672) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 990890334647713818) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 9445471644047699640352) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025421) (lf 1080958478233501740) (lf 33537051025421) (lf 33537051025421)) (node (lf 93696104730989123072213014) (lf 9371954890327439704108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766869) (lf 9445363544462503018504) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513899808129212) (lf 8707863116264642429008) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 123705863954589) (lf 8264843990133075312664) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187765) (lf 1135030264822464608) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345474257) (lf 1062926485121253388) (lf 141302345474257) (lf 141302345474257)) (lf 3293449))) (node (node (node (lf 110511187370119) (lf 3293521) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121824421) (lf 8264952078723155656732) (lf 97318121824421) (lf 97318121824421)) (node (lf 13960290440) (lf 135799081385996) (lf 13960290440) (lf 13960290440)) (node (lf 7584194641) (lf 1062963868517138446) (lf 7584194641) (lf 7584194641))) (node (node (lf 10182981059645553180676) (lf 109961364504600) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1450033) (lf 8855301938875533361192) (lf 1450033) (lf 1450033)) (node (lf 135254360342678) (lf 846775147242684452) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023655) (lf 8191345248612301635616) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186381) (lf 1008908580776837178) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 1035933479491600436) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034719) (lf 8117261021547782684680) (lf 53332690034719) (lf 53332690034719)) (lf 70927023841377)) (node (node (lf 7084274890716363292816) (lf 9371720692151699734552) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9298023808194401697948) (lf 8855401042256591503444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315693667) (lf 6936714439023520940044) (lf 7315693667) (lf 7315693667)) (lf 3227925)))) (node (node (node (node (lf 286727) (lf 3309861) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 8265096191712208519192) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 9150666047623862812768) (lf 17114325151) (lf 17114325151)) (node (lf 197920146980904) (lf 9445669791436188024844) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 1206988890263601156) (lf 3211625) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128655344107682) (lf 1035945572509073436) (lf 128655344107682) (lf 128655344107682)) (node (lf 14966989007) (lf 98416625664014) (lf 14966989007) (lf 14966989007)) (node (lf 141303419117745) (lf 8707601877799440515098) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 828750302635278472) (lf 1080949682140479516) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7084346957107568115856) (lf 9150666016837537234984) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6241869851) (lf 1112510066856788028) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 7674692308155511570480) (lf 17114816747) (lf 17114816747))) (node (node (lf 86441664369572614550765582) (lf 126458065453140) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845873339) (lf 8855446063959214129210) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918371161129118) (lf 7674638242969750470664) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 116061638501487749844697152))) (node (node (node (lf 303109) (lf 3424567) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 1117019161626607640) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 9372081032898448162936) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788193594314407980) (lf 738678302235164686) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114909770817677) (lf 3482023) (lf 114909770817677) (lf 114909770817677)) (node (lf 15906250925) (lf 6641602572536254922782) (lf 15906250925) (lf 15906250925)) (node (lf 123709085524113) (lf 140749501890574) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 8191345245313766752282) (lf 2023603) (lf 2023603))) (node (node (lf 981871590655615122) (lf 963862688898400296) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094074917) (lf 963880282963492908) (lf 4094074917) (lf 4094074917)) (node (lf 68725987057749) (lf 1153043562411065438) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 8191291220809935880252) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 53328528793629) (lf 136354878062712) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221977645) (lf 9372062987713613070400) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555735073) (lf 9445723832432693313544) (lf 53332555735073) (lf 53332555735073)) (lf 9482761497348356702400))) (node (node (node (lf 91269532549255) (lf 3293511) (lf 91269532549255) (lf 91269532549255)) (node (lf 15503515811) (lf 7084324429206577840156) (lf 15503515811) (lf 15503515811)) (node (lf 14295834757) (lf 792708309194244104) (lf 14295834757) (lf 14295834757)) (node (lf 9298240007368015970476) (lf 936845484885409806) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 8412490009113151242280) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 1153057304628690970) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 8191147090228696973344) (lf 16712114357) (lf 16712114357))) (node (node (lf 4093911069) (lf 1080959577745129518) (lf 4093911069) (lf 4093911069)) (node (lf 1515671) (lf 9150666019036560490540) (lf 1515671) (lf 1515671)) (node (lf 139103322218701) (lf 792708304429236232) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658083935) (lf 9445795937305731367006) (lf 8658083935) (lf 8658083935))) (node (node (lf 106113677910161) (lf 6641539518842936737816) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100906021045) (lf 1117018065336205412) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564942032) (lf 6936669403027247153164) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244301))) (node (node (node (lf 110511187370117) (lf 3277145) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121808009) (lf 9150395794262824747036) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794253) (lf 806234502648332300) (lf 1794253) (lf 1794253)) (node (lf 925745) (lf 1153042459476590606) (lf 925745) (lf 925745))) (node (node (lf 14429659287) (lf 126454038921240) (lf 14429659287) (lf 14429659287)) (node (lf 91882494649641645491191848) (lf 1117002670025932840) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5839167513) (lf 1062947929356861476) (lf 5839167513) (lf 5839167513)) (node (lf 1056889) (lf 7674638258362913259556) (lf 1056889) (lf 1056889))) (node (node (lf 121506840682637) (lf 1135009370343440442) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622745) (lf 1080973873812209716) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 6051252706886319079432) (lf 69825364451415) (lf 69825364451415)) (lf 70927023808577)) (node (node (lf 8265006124671624741008) (lf 7896017195049270280216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362592315) (lf 8855464092651374805076) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 8707601870102859120652) (lf 130307497681061) (lf 130307497681061)) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 8265105198911463276568) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 70922862567457) (lf 9372063005305799114848) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906726115) (lf 8707863078881247084556) (lf 15906726115) (lf 15906726115))) (node (node (lf 774704907479523460) (lf 3178861) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055082509) (lf 1035953269090582556) (lf 26941055082509) (lf 26941055082509)) (node (lf 22549364817) (lf 98417296834574) (lf 22549364817) (lf 22549364817)) (node (lf 1153054011597390000) (lf 8191147086930162090010) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 828750302635278472) (lf 837756401773658142) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497287824) (lf 6862999537914772619308) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967087323) (lf 1112518862949941308) (lf 14967087323) (lf 14967087323)) (node (lf 2072701) (lf 9445579739234849751088) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326811) (lf 1008923973939626070) (lf 122606352326811) (lf 122606352326811)) (node (lf 9224227824150620029082) (lf 1117002671636545600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 9445525674049088651272) (lf 6510338141) (lf 6510338141)) (lf 141304358904001))) (node (node (node (lf 11074117765) (lf 3277117) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 6641539521041959993372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728433) (lf 98415417606152) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104396091627) (lf 990879885126008846) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114910844559497) (lf 3252619) (lf 114910844559497) (lf 114910844559497)) (node (lf 12684992653) (lf 963880282023968798) (lf 12684992653) (lf 12684992653)) (node (lf 8265082710607389065360) (lf 806234503587856410) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 9445732849527552720922) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 1116985076229275688) (lf 1286173) (lf 1286173)) (node (lf 134702591025317) (lf 1135017068803883052) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861204) (lf 5903588682303826657288) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224522429) (lf 8707854098070271393852) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 35736342732825) (lf 1144046256412147824) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311917) (lf 1008923977697722454) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838113) (lf 693631310173945868) (lf 8657838113) (lf 8657838113)) (lf 3318163))) (node (node (node (lf 1188963496369373188) (lf 3244363) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1384489) (lf 1035922482764546076) (lf 1384489) (lf 1384489)) (node (lf 125358017413252) (lf 1112503466297262088) (lf 125358017413252) (lf 125358017413252)) (node (lf 8523702319) (lf 1153018270220419086) (lf 8523702319) (lf 8523702319))) (node (node (lf 3557007385) (lf 1080958476085461003) (lf 3557007385) (lf 3557007385)) (node (lf 4228259887) (lf 9371720700947792756776) (lf 4228259887) (lf 4228259887)) (node (lf 134155184283858) (lf 1112485875721568288) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547861) (lf 8117414157129253093408) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384602653) (lf 864790094165835828) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466519) (lf 126457260392494) (lf 1466519) (lf 1466519)) (node (lf 8265136760400524181660) (lf 999873890375286792) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1153061709118619870)) (node (node (lf 123705863938201) (lf 8264898033328603856920) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138589) (lf 139653413404798) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214430625952) (lf 6493974566855176880140) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3162383))) (node (node (node (lf 110512261243017) (lf 3277149) (lf 110512261243017) (lf 110512261243017)) (node (lf 828759099802173604) (lf 8855301932278463594524) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 1112485874379390988) (lf 1925339) (lf 1925339)) (node (lf 8657969261) (lf 6051252716781923729434) (lf 8657969261) (lf 8657969261))) (node (node (lf 14429708439) (lf 1143997877900525592) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783081) (lf 9150539916047970631720) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967253) (lf 936847140595564592) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315284664) (lf 9445525689442251440164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990879889489084556) (lf 1135012668878323776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711688377) (lf 1035951071677906996) (lf 16711688377) (lf 16711688377)) (node (lf 12913288357932669026390) (lf 8117288043145546956808) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 70926889590897)) (node (node (lf 11208532131) (lf 7084387477402337886232) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 9372062998708729348180) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 8117360102938608271372) (lf 15906676901) (lf 15906676901)) (lf 3326235)))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 8412724187497681911832) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228421268288241712) (lf 9150666049822886068324) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2056427) (lf 738675003700232206) (lf 2056427) (lf 2056427))) (node (node (lf 918828892453707908) (lf 3309933) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59926672416781) (lf 9150666010240467468316) (lf 59926672416781) (lf 59926672416781)) (node (lf 184725470445649) (lf 114354578415630) (lf 184725470445649) (lf 184725470445649)) (node (lf 2023669) (lf 8117414153830718210074) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 1008893187614048286) (lf 50031738740763) (lf 50031738740763)) (node (lf 417811) (lf 1035926881884864556) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 999913478498795600) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492541) (lf 9445669811227397324848) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 855771900802187414) (lf 1026943870007279712) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738222026781) (lf 9150593972437638709312) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838175) (lf 8707709954294892953608) (lf 8657838175) (lf 8657838175)) (lf 141304224686273))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 6641584557038233780252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197630113) (lf 806229004821676040) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057823917) (lf 792723697592205326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 936845489248239752) (lf 3375485) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318390243469) (lf 8412724190796216795166) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609772716176) (lf 846775146571595802) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 7674584212968361459744) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521691) (lf 954857688666898476) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098981675520925874) (lf 8855401020266358947884) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492374438441811996) (lf 7674476113383164837896) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104127525053) (lf 9445795918614033694780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625756950164884652056) (lf 5829873772398985314328) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 1144031966519083094) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212065) (lf 846753699786244108) (lf 123710025212065) (lf 123710025212065)) (lf 3178761))) (node (node (node (lf 84122371432583) (lf 3178833) (lf 84122371432583) (lf 84122371432583)) (node (lf 2751766537) (lf 7822203199355556839452) (lf 2751766537) (lf 2751766537)) (node (lf 21878194182) (lf 1153019920025387016) (lf 21878194182) (lf 21878194182)) (node (lf 201219084517422) (lf 1062952873400696846) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 10182981046451145162756) (lf 711652313672171544) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11142112670088899641358) (lf 1035926881616429096) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 712727) (lf 990890335050367008) (lf 712727) (lf 712727)) (node (lf 1040503) (lf 8117504229121800667168) (lf 1040503) (lf 1040503))) (node (node (lf 51131384569869) (lf 1135006071808557108) (lf 51131384569869) (lf 51131384569869)) (node (lf 1368215) (lf 8855274923874838855732) (lf 1368215) (lf 1368215)) (node (lf 9298167940976408625308) (lf 6051225685288554807304) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1148555360443547838)) (node (node (lf 106113677861009) (lf 7084324427007554584600) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100905971869) (lf 1135043458961997944) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 8191075021639542636556) (lf 15369789603) (lf 15369789603)) (lf 3293455))) (node (node (node (lf 7379454317793297612932) (lf 3211615) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 828759099802157192) (lf 126457260245020) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 15906513101) (lf 936825696293617676) (lf 15906513101) (lf 15906513101)) (node (lf 70926084186161) (lf 8117288053041151606810) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2214797321) (lf 783712106733486108) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607919) (lf 1035951070872600616) (lf 132504104607919) (lf 132504104607919)) (node (lf 1549304248956272724) (lf 1062947930162167856) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389615707) (lf 8707709969688055742500) (lf 8389615707) (lf 8389615707))) (node (node (lf 990895282853224588) (lf 125357748519012) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9150449853405299277976) (lf 1135033562015170612) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862875) (lf 6493992579054663139336) (lf 140202833862875) (lf 140202833862875)) (lf 70926889525313)) (node (node (lf 15235080355) (lf 963880281621315608) (lf 15235080355) (lf 15235080355)) (node (lf 12953575599) (lf 8855464093750886432854) (lf 12953575599) (lf 12953575599)) (node (lf 135255434215590) (lf 7674692288364302270476) (lf 135255434215590) (lf 135255434215590)) (lf 3211553))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 1135017067461705752) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325179) (lf 1080990369439416416) (lf 17114325179) (lf 17114325179)) (node (lf 8121098281) (lf 8117504218126684389388) (lf 8121098281) (lf 8121098281))) (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 102266259734690) (lf 9298113862040845713436) (lf 102266259734690) (lf 102266259734690)) (node (lf 15906611405) (lf 1062947927746248716) (lf 15906611405) (lf 15906611405)) (node (lf 141303419347153) (lf 6936714446720102334490) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825475609) (lf 954848892573876252) (lf 3825475609) (lf 3825475609)) (node (lf 132504104607913) (lf 8855464068462118993960) (lf 132504104607913) (lf 132504104607913)) (node (lf 1794139) (lf 936852088599216188) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 9445669804630327558180) (lf 16980599019) (lf 16980599019))) (node (node (lf 52229017165839) (lf 963886878154211412) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819341499) (lf 9298023806540972556346) (lf 12819341499) (lf 12819341499)) (node (lf 9371954918371161194702) (lf 8707601867903835865096) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926084087873))) (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 1035953268822147096) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421873) (lf 9298276037806919712880) (lf 106115691421873) (lf 106115691421873)) (node (lf 68726792429613) (lf 999883785980035086) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316510998665) (lf 3285391) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686309) (lf 7822176178857304195102) (lf 11879686309) (lf 11879686309)) (node (lf 123709085573265) (lf 135804450734094) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056439) (lf 8191291202118238208026) (lf 2056439) (lf 2056439))) (node (node (lf 102814874558611) (lf 1144001176435408926) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 9297996777246626889772) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 1153057308252569680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 9445732861622180626480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581552459926) (lf 1144037460319125600) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064438813) (lf 9298239982621621616704) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321745) (lf 9445669789237164769288) (lf 6510321745) (lf 6510321745)) (lf 9482770506747171569856))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 11342766215) (lf 9150341751067296202780) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 806234502379896840) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9298240007368016167116) (lf 1062939679260966926) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 188435) (lf 3383707) (lf 188435) (lf 188435)) (node (lf 103915460010125) (lf 900814494748737576) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 1112510064575086618) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 6936768493214165762080) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069837) (lf 1116987275252531244) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515699) (lf 1080990365949755436) (lf 1515699) (lf 1515699)) (node (lf 121510733455517) (lf 693629111150690312) (lf 121510733455517) (lf 121510733455517)) (node (lf 9335178535360133824700) (lf 9445732879214366670928) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357598865) (lf 8855139800492854706200) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557187741) (lf 1144037464077221984) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890896033) (lf 1152998479010840588) (lf 123709890896033) (lf 123709890896033)) (lf 3326217))) (node (node (node (lf 110512261111943) (lf 3342673) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 8412526031313100505116) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 806229005090111500) (lf 876635) (lf 876635)) (node (lf 7584194609) (lf 1153035862406725646) (lf 7584194609) (lf 7584194609))) (node (node (lf 10268893331) (lf 954846693550620696) (lf 10268893331) (lf 10268893331)) (node (lf 26941189365801) (lf 1026930677478359080) (lf 26941189365801) (lf 26941189365801)) (node (lf 135254830145686) (lf 936847139790258212) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023639) (lf 8707854082677108604960) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230797) (lf 1026922979286351930) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120639529) (lf 8855301945472603127860) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 8191047997842755108872) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841345)) (node (node (lf 8264866511433774596240) (lf 7084360455804573614104) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9298023808194401632412) (lf 9150548947436481200212) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852630117) (lf 7674584201973245181964) (lf 7852630117) (lf 7852630117)) (lf 3277077)))) (node (node (node (node (lf 286739) (lf 3326245) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 8412670144302153367576) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 9298240000213807661152) (lf 1581121) (lf 1581121)) (node (lf 1621361844068057128) (lf 8191345237617185357836) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 1206988891270258698) (lf 3228009) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128655344124066) (lf 8855401011470265925660) (lf 128655344124066) (lf 128655344124066)) (node (lf 14899871951) (lf 135800021008398) (lf 14899871951) (lf 14899871951)) (node (lf 140753663525072) (lf 6936768489915630878746) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 87971199107208) (lf 1116978479159509020) (lf 87971199107208) (lf 87971199107208)) (node (lf 8855301943827497320616) (lf 9298239969427482083368) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376087579) (lf 999902483382517820) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 8117414165925346115632) (lf 17114816731) (lf 17114816731))) (node (node (lf 86441664369572064459407374) (lf 1080980468466057300) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001394393243) (lf 9298239979323086733370) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918370892693662) (lf 8117360100739585015816) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304359002361))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 9150666008041444212760) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744801) (lf 806221308240166920) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788191944845590572) (lf 792721498568917006) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114910844559501) (lf 3391859) (lf 114910844559501) (lf 114910844559501)) (node (lf 12684992677) (lf 8855211861385427648542) (lf 12684992677) (lf 12684992677)) (node (lf 132505178546321) (lf 140754065293326) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056419) (lf 8707854079378573721626) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952629915) (lf 1026913083681701928) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7852171301) (lf 126457260376108) (lf 7852171301) (lf 7852171301)) (node (lf 53332555767837) (lf 1153057309192093790) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 8707800054874742849596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 35736342749209) (lf 139653412946046) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221977629) (lf 9372081002112122585152) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313249) (lf 8707863076682223829000) (lf 70925010313249) (lf 70925010313249)) (lf 3162371))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 11745419399) (lf 7822194192156302082076) (lf 11745419399) (lf 11745419399)) (node (lf 15369576581) (lf 1112485874110955528) (lf 15369576581) (lf 15369576581)) (node (lf 9298226494919463764140) (lf 990888681219162126) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 1035922483569852456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 761941) (lf 806234503990509600) (lf 761941) (lf 761941)) (node (lf 16980549861) (lf 8707655924293503942688) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241394717) (lf 1116988374764159022) (lf 6241394717) (lf 6241394717)) (node (lf 2023609) (lf 9298239971626505338924) (lf 2023609) (lf 2023609)) (node (lf 139103322218653) (lf 846751500762988552) (lf 139103322218653) (lf 139103322218653)) (lf 115457138711704186634616894)) (node (node (lf 123705863954577) (lf 6862900447727854010392) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100906021037) (lf 131956832010352) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976714698912) (lf 7674539165976971395084) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260685))) (node (node (node (lf 92919001391241) (lf 3178845) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168319113) (lf 7084387479601361141788) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925325) (lf 792710503654096908) (lf 1925325) (lf 1925325)) (node (lf 8657969233) (lf 1062971565098647566) (lf 8657969233) (lf 8657969233))) (node (node (lf 10671546515) (lf 1080947483117223960) (lf 10671546515) (lf 10671546515)) (node (lf 11216124826914795126824) (lf 7896161319033439420456) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967255) (lf 1153019921904435236) (lf 8120967255) (lf 8120967255)) (node (lf 991289) (lf 8117360116132747804708) (lf 991289) (lf 991289))) (node (node (lf 121508719763613) (lf 1008911879311720512) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622837) (lf 1117002670831239220) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938719) (lf 6493974564656153624584) (lf 52232909938719) (lf 52232909938719)) (lf 70927023743073)) (node (node (lf 8265006124671490523280) (lf 1035926880542687256) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362592303) (lf 1080990368634110036) (lf 4362592303) (lf 4362592303)) (node (lf 15369789605) (lf 9445471633052583362572) (lf 15369789605) (lf 15369789605)) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1035945572240637976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953509409) (lf 9372081019704308629600) (lf 35737953509409) (lf 35737953509409)) (node (lf 16846266603) (lf 9445732841830971326476) (lf 16846266603) (lf 16846266603))) (node (node (lf 918820095555379332) (lf 3195245) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 59926672416805) (lf 8855464061865049227292) (lf 59926672416805) (lf 59926672416805)) (node (lf 22549495889) (lf 98418102239246) (lf 22549495889) (lf 22549495889)) (node (lf 140753663295664) (lf 8707655920994969059354) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 101165808427144) (lf 109961767157790) (lf 101165808427144) (lf 101165808427144)) (node (lf 8855301943827363070096) (lf 7084360466799689891884) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832853203) (lf 1153024870713393212) (lf 14832853203) (lf 14832853203)) (node (lf 68727732019293) (lf 8117504237917893689392) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606352326807) (lf 1080981567977685078) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548349) (lf 1144024269400817728) (lf 1548349) (lf 1548349)) (node (lf 70925010329693) (lf 7674692286165279014920) (lf 70925010329693) (lf 70925010329693)) (lf 141304224751857))) (node (node (node (lf 1155205) (lf 3309885) (lf 1155205) (lf 1155205)) (node (lf 8412526040113757855906) (lf 8264852999531353325596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728417) (lf 74774776758280) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104127639781) (lf 999887084514967566) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 114910844690577) (lf 3449251) (lf 114910844690577) (lf 114910844690577)) (node (lf 15906349229) (lf 126457260261406) (lf 15906349229) (lf 15906349229)) (node (lf 8855378520966094717072) (lf 1112479278249050138) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859763) (lf 9445795899922336022554) (lf 1859763) (lf 1859763))) (node (node (lf 2214830107) (lf 810742500590780460) (lf 2214830107) (lf 2214830107)) (node (lf 134702859460773) (lf 8265096202707324796972) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839366271999406669852) (lf 6051162634893771505672) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527069) (lf 9445723861019995635772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53328528777241) (lf 1135043455203901560) (lf 53328528777241) (lf 53328528777241)) (node (lf 33538661785629) (lf 126458200129622) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010214945) (lf 720652908340822028) (lf 70925010214945) (lf 70925010214945)) (lf 3326211))) (node (node (node (lf 1188972292462395396) (lf 3260747) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26940786647049) (lf 9297933718055750565916) (lf 26940786647049) (lf 26940786647049)) (node (lf 125358554284164) (lf 990890333439754248) (lf 125358554284164) (lf 125358554284164)) (node (lf 201219084517482) (lf 936852081955274766) (lf 201219084517482) (lf 201219084517482))) (node (node (lf 5704491033) (lf 1080981565829988363) (lf 5704491033) (lf 5704491033)) (node (lf 3288719375) (lf 8264925063722461151272) (lf 3288719375) (lf 3288719375)) (node (lf 1761367) (lf 846775146974248992) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8191201133424225517600) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093878285) (lf 1008905282241953844) (lf 4093878285) (lf 4093878285)) (node (lf 1564839) (lf 9372062977818008420398) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344028) (lf 1062924286097997832) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1153061709118619838)) (node (node (lf 106113677893777) (lf 8855193843688383250456) (lf 106113677893777) (lf 106113677893777)) (node (lf 139101174472885) (lf 1117024662405972080) (lf 139101174472885) (lf 139101174472885)) (node (lf 1594332548917125154) (lf 6936696424625011425292) (lf 1594332548917125154) (lf 1594332548917125154)) (lf 3211535))) (node (node (node (lf 6198790635083801870468) (lf 3293533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 792726454291169416) (lf 9298023790048298139676) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128657491869900) (lf 846775145632071692) (lf 128657491869900) (lf 128657491869900)) (node (lf 7584194641) (lf 6493974574551758274586) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429642887) (lf 711654512695427100) (lf 14429642887) (lf 14429642887)) (node (lf 97318524493969) (lf 8265105207707556298792) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510256153) (lf 1112503468981616688) (lf 6510256153) (lf 6510256153)) (node (lf 136905708437688) (lf 7674692301558441803812) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 990895282853224602) (lf 1144019868133081152) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416524441) (lf 8855446060660679245876) (lf 12416524441) (lf 12416524441)) (node (lf 12913153249393756520478) (lf 8191075019440519381000) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 70926889590881)) (node (node (lf 1351843) (lf 8855301930079440338968) (lf 1351843) (lf 1351843)) (node (lf 8523341883) (lf 8855446079352376918102) (lf 8523341883) (lf 8523341883)) (node (lf 16443547813) (lf 8191147079233580695564) (lf 16443547813) (lf 16443547813)) (lf 3440927)))) (node (node (node (node (lf 89070240841860) (lf 3309873) (lf 89070240841860) (lf 89070240841860)) (node (lf 99517145063587) (lf 1035951069798858776) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288241696) (lf 9298240002412830916708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 792718200033984526) (lf 1941613) (lf 1941613))) (node (node (lf 1215988393071165446) (lf 3342701) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 33538124849165) (lf 9298239962830412316700) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573321) (lf 114361222430734) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056437) (lf 8191201130125690634266) (lf 2056437) (lf 2056437))) (node (node (lf 85231410240267290920763402) (lf 1026907586123563038) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482931) (lf 9150395803058917769260) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 999913474472263760) (lf 16846151899) (lf 16846151899)) (node (lf 70926889361469) (lf 8191345257408394657840) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 999887088878043286) (lf 126458870759520) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 68723839311931) (lf 9298167925027583557696) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338081) (lf 9445579717244617195528) (lf 6510338081) (lf 6510338081)) (lf 141304224555201))) (node (node (node (lf 73735) (lf 3506497) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 900812294920142876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7121298999747529801888) (lf 693629117391912968) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091597) (lf 846766893925957646) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 936845490254913676) (lf 3391869) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 130304007577765) (lf 8855446048566051340318) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 1112492472388780058) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 8117306070738196004896) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946378253) (lf 963864887921655852) (lf 1946378253) (lf 1946378253)) (node (lf 1098979476296319140) (lf 8855446056262632734764) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890978005) (lf 8117197971152999383048) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513900345131228) (lf 8191345275000580702288) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10625756967207516209176) (lf 6641530511643681980440) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95507501207548606221221916) (lf 126458871218272) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490641) (lf 936825693675831308) (lf 141302345490641) (lf 141302345490641)) (lf 3211529))) (node (node (node (lf 92918464454791) (lf 3211601) (lf 92918464454791) (lf 92918464454791)) (node (lf 3825606697) (lf 6862999529118679597084) (lf 3825606697) (lf 3825606697)) (node (lf 2670598) (lf 76969236611084) (lf 2670598) (lf 2670598)) (node (lf 1974385) (lf 1153024867290284046) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645553180690) (lf 756688309945958424) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11879702695) (lf 8855247895680004816936) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631447) (lf 1062947929088426016) (lf 122609976631447) (lf 122609976631447)) (node (lf 974935) (lf 8191291205416773091360) (lf 974935) (lf 974935))) (node (node (lf 88521223397517) (lf 1144013271063314484) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023591) (lf 9297996781644673400884) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 6493947543058389352456) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 123705863905425) (lf 1035922482496110616) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100905906333) (lf 1144050658216755320) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 8707583855704349605900) (lf 15504007331) (lf 15504007331)) (lf 3326223))) (node (node (node (lf 7379454317793767399558) (lf 3244383) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550791341) (lf 1080973872201596956) (lf 12550791341) (lf 12550791341)) (node (lf 14027432077) (lf 1112503466565697548) (lf 14027432077) (lf 14027432077)) (node (lf 62129722499121) (lf 8191075029336124031002) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 270361) (lf 810733704497758236) (lf 270361) (lf 270361)) (node (lf 132503030849681) (lf 8855446054063609479208) (lf 132503030849681) (lf 132503030849681)) (node (lf 1549291054145634328) (lf 1153018270220443696) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615675) (lf 9445579732637779984420) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 15436677264) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 9150666023434607001652) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 6936714436824497684488) (lf 140202833862871) (lf 140202833862871)) (lf 70926889394241)) (node (node (lf 1859747) (lf 1008916277895102488) (lf 1859747) (lf 1859747)) (node (lf 12953575583) (lf 1080990368768327766) (lf 12953575583) (lf 12953575583)) (node (lf 16510673062) (lf 8117414146134136815628) (lf 16510673062) (lf 16510673062)) (lf 3244321))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 90119) (lf 90119)) (node (lf 55528357404707) (lf 1144024266716463128) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819226783) (lf 1117019166458445920) (lf 12819226783) (lf 12819226783)) (node (lf 197920146980964) (lf 8191291194421656813580) (lf 197920146980964) (lf 197920146980964))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 128654538801314) (lf 8265105201110486532124) (lf 128654538801314) (lf 128654538801314)) (node (lf 14832738445) (lf 1153019920293822476) (lf 14832738445) (lf 14832738445)) (node (lf 141303419347121) (lf 7674584209669826576410) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88520954929289) (lf 963856091828633628) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030800529) (lf 1080990365681319976) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376104027) (lf 1112503469786923068) (lf 6376104027) (lf 6376104027)) (node (lf 16980599003) (lf 8707854084876131860516) (lf 16980599003) (lf 16980599003))) (node (node (lf 17044242358287) (lf 1008922874427998292) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559963) (lf 8412670162993851039802) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 9445471630853560107016) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 116061638510497148659695712))) (node (node (node (lf 106501) (lf 3359031) (lf 106501) (lf 106501)) (node (lf 99517413531813) (lf 8855464059666025971736) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421857) (lf 9372063014101892137072) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788193594314408036) (lf 1062934181702746126) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114908697043081) (lf 3309935) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685025453) (lf 8264898036627138740254) (lf 12685025453) (lf 12685025453)) (node (lf 132505178595473) (lf 129754385448974) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023651) (lf 8707800036183045177370) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 774711504548495400) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094107701) (lf 8265006130714777223212) (lf 4094107701) (lf 4094107701)) (node (lf 1810525) (lf 999920075568562268) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 9445795912016963928112) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1318945) (lf 1080989264559079524) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 9372026958916594040896) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838173) (lf 8191345235418162102280) (lf 8657838173) (lf 8657838173)) (lf 9482770506746634698944))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 15503532199) (lf 6641602571436743295004) (lf 15503532199) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 792708304630841352) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9298240007368016167084) (lf 1153011673150554126) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 221203) (lf 3408255) (lf 221203) (lf 221203)) (node (lf 130304812884133) (lf 7822194198753371848744) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 1112511164086730778) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 7674638256163890004000) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569883) (lf 1135001673762045996) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564857) (lf 1117019162968784940) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 720650709317566472) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872510601273245884) (lf 9445795929609149972560) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 106113677910169) (lf 9371648634557661675544) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472891) (lf 126459139653732) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345474209) (lf 5903651734897633214476) (lf 141302345474209) (lf 141302345474209)) (lf 3178765))) (node (node (node (lf 110510650499205) (lf 3211609) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121824393) (lf 1035926880811122716) (lf 97318121824393) (lf 97318121824393)) (node (lf 181426532859914) (lf 1112473779751305228) (lf 181426532859914) (lf 181426532859914)) (node (lf 1056881) (lf 999920069864292366) (lf 1056881) (lf 1056881))) (node (node (lf 10671562903) (lf 963853892805378072) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622125) (lf 126457260343336) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510272597) (lf 1112503468176310308) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 8707863089876363362336) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 1080966174814896186) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 8707556831907562078216) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808625)) (node (node (lf 8265006124671624773784) (lf 900818891721572376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298010295745849426076) (lf 8855446078252865290324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7315693605) (lf 8117306059743079727116) (lf 7315693605) (lf 7315693605)) (lf 3293461)))) (node (node (node (node (lf 9518673074317735018500) (lf 3375401) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 55528894341157) (lf 8855392002071987912728) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221944865) (lf 9372026976508780085344) (lf 35738221944865) (lf 35738221944865)) (node (lf 1925227) (lf 8707854071681992327180) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 3309929) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417261) (lf 8855446047466539712540) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 98417028366350) (lf 1712209) (lf 1712209)) (node (lf 140753663525040) (lf 7674638252865355120666) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 101165808427158) (lf 1134992877669023772) (lf 101165808427158) (lf 101165808427158)) (node (lf 8855234388183685070992) (lf 9372026945722454507560) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586587) (lf 1112511166368432188) (lf 6107586587) (lf 6107586587)) (node (lf 17114816699) (lf 8191201142220318539824) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357615255) (lf 1117009265485086804) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 126457260539968) (lf 12819325083) (lf 12819325083)) (node (lf 9371950412022486253726) (lf 8191147077034557440008) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002353))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 9298239960631389061144) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 1112466082901360648) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429788193594314358828) (lf 846764694902669326) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 97317584773257) (lf 3424627) (lf 97317584773257) (lf 97317584773257)) (node (lf 11611185293) (lf 900818892124225566) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353681) (lf 806232304564568090) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 9445723842328297963546) (lf 2056403) (lf 2056403))) (node (node (lf 981886983818403986) (lf 126455112663080) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568025198314593337380) (lf 1080973873275338796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057693) (lf 1153051258992459884) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 9445669817824467091516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53328528793625) (lf 1117024658647875696) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311925) (lf 1080980472224153684) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838161) (lf 9445732839631948070920) (lf 8657838161) (lf 8657838161)) (lf 3195139))) (node (node (node (lf 22541666164743) (lf 3162443) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503581351) (lf 7895981168451274506268) (lf 15503581351) (lf 15503581351)) (node (lf 125358554317000) (lf 846775145363636232) (lf 125358554317000) (lf 125358554317000)) (node (lf 9298240007367613317292) (lf 999895880608120846) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161240211) (lf 3178881) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 8855211866882985787432) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 1112479278651703328) (lf 14832804051) (lf 14832804051)) (node (lf 16980549845) (lf 9445525687243228184608) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537319477261) (lf 1144009972528431150) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564851) (lf 9372026947921477763116) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 936823494652575752) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985951)) (node (node (lf 123708011454623) (lf 8855148807692109463576) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021021) (lf 136354878521464) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564941984) (lf 8117261023746805940236) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293453))) (node (node (node (lf 110511187435657) (lf 3195229) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222793) (lf 8264979100320919928860) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794255) (lf 806241099718197260) (lf 1794255) (lf 1794255)) (node (lf 8657969201) (lf 1153043558988234766) (lf 8657969201) (lf 8657969201))) (node (node (lf 14429642899) (lf 1116976280136253464) (lf 14429642899) (lf 14429642899)) (node (lf 11216124835161333678124) (lf 8265096200508301541416) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272537) (lf 846775148047990832) (lf 6510272537) (lf 6510272537)) (node (lf 140754200477940) (lf 8191147092427720228900) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121508719730829) (lf 1080969473349779520) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526441) (lf 8265105214304626065460) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451359) (lf 6936696422425988169736) (lf 69825364451359) (lf 69825364451359)) (lf 70927023743041)) (node (node (lf 1335331) (lf 9150395792063801491480) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 1117019165653139540) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 6936768482219049484300) (lf 16443613413) (lf 16443613413)) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 8855401009271242670104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862469153) (lf 1080990369707851876) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941739) (lf 9445795892225754628108) (lf 1941739) (lf 1941739))) (node (node (lf 918828891648401540) (lf 3244397) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538393350157) (lf 9150611967044938924060) (lf 33538393350157) (lf 33538393350157)) (node (lf 184725470445649) (lf 135801497583630) (lf 184725470445649) (lf 184725470445649)) (node (lf 1153054011597390000) (lf 9445525683944693301274) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1269787) (lf 954849992085504030) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 900818893063749676) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 1153057306910392380) (lf 16846135515) (lf 16846135515)) (node (lf 68727732019261) (lf 8191291214212866113584) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122608365609119) (lf 1117010364996714582) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026805) (lf 8855401031261475225664) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 8117414143935113560072) (lf 53332690051105) (lf 53332690051105)) (lf 141304224751841))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 8855148809891132719132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 135798812950536) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307900350637) (lf 1062937480237678606) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 792721505079361672) (lf 3187075) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 15906218125) (lf 9150539910550412492830) (lf 15906218125) (lf 15906218125)) (node (lf 8855446076609906966672) (lf 806241100657721370) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1728691) (lf 6493992592248802672672) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 864785696119324716) (lf 18143888236557) (lf 18143888236557)) (node (lf 846777897163571364) (lf 8855392013067104190508) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12839492374438441861148) (lf 6493884492663606050824) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 8707863105269526151228) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53330676293661) (lf 1144050654458658936) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570810925) (lf 1080981571735781462) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212113) (lf 738667307118739468) (lf 123710025212113) (lf 123710025212113)) (lf 3547567))) (node (node (node (lf 9740061028098481635332) (lf 3293515) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670245) (lf 9371720694350722990108) (lf 3288670245) (lf 3288670245)) (node (lf 125358554316932) (lf 1112510063367127048) (lf 125358554316932) (lf 125358554316932)) (node (lf 201218144944174) (lf 990895278289027086) (lf 201218144944174) (lf 201218144944174))) (node (node (lf 5704687641) (lf 131956831289355) (lf 5704687641) (lf 5704687641)) (node (lf 3154436111) (lf 8855220874082240544808) (lf 3154436111) (lf 3154436111)) (node (lf 712787) (lf 1112492472791433248) (lf 712787) (lf 712787)) (node (lf 16443416757) (lf 8707709967489032486944) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241361933) (lf 1080962876280012852) (lf 6241361933) (lf 6241361933)) (node (lf 1564823) (lf 7084387492795500675124) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811278492) (lf 1152996279987585032) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445881521099733975230)) (node (node (lf 123705863938193) (lf 6641602569237720039448) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557073053) (lf 1135039060915486832) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 7674566187574735667212) (lf 15504023779) (lf 15504023779)) (lf 3244303))) (node (node (node (lf 7379382255801213173892) (lf 3342685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 828755251310133384) (lf 963880281889751068) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712333) (lf 936825693676134412) (lf 1712333) (lf 1712333)) (node (lf 7584194609) (lf 6936696432321592819738) (lf 7584194609) (lf 7584194609))) (node (node (lf 1253401) (lf 756690508969213980) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 8855401018067335692328) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120868889) (lf 990890336124108848) (lf 8120868889) (lf 8120868889)) (node (lf 140754200477880) (lf 8117414159328276348964) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117414157133615939724) (lf 117661167124566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622825) (lf 1080990366486626356) (lf 16711622825) (lf 16711622825)) (node (lf 12913288357932669026334) (lf 8707583853505326350344) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 70926889590849)) (node (node (lf 15235063971) (lf 9298023787849274884120) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 9150593984532266614870) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 8707655913298387664908) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490079)))) (node (node (node (node (lf 1089541) (lf 3326257) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 8855446045267516456984) (lf 125905424130211) (lf 125905424130211)) (node (lf 96718788228421268288176160) (lf 1117024664419238000) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 62129722712165) (lf 846761396367736846) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1215997189164187654) (lf 3162479) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 59927477723173) (lf 9372026939125384740892) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178595529) (lf 114357195898894) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007267) (lf 8707709964190497603610) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 1080950781652107294) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532083) (lf 9297969755648862617644) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 1112511167710609488) (lf 14967070875) (lf 14967070875)) (node (lf 68727329366077) (lf 8707854091473201627184) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843104918) (lf 1080987065535823968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 9371954901322555981888) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329681) (lf 8117504215927661133832) (lf 70925010329681) (lf 70925010329681)) (lf 141303956250817))) (node (node (node (lf 1543626759) (lf 3522881) (lf 1543626759) (lf 1543626759)) (node (lf 3154452519) (lf 8412471988117571960860) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 1112473779482869768) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091565) (lf 936838887815544846) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 936845490254913672) (lf 3416479) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 103915728511117) (lf 9371954882630858309662) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 936847139119169562) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 8191093047033168429088) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878299) (lf 1008900884195442732) (lf 4093878299) (lf 4093878299)) (node (lf 1098981675319574692) (lf 9150593961442522431532) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218715) (lf 8190984947447971807240) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131196) (lf 8707854109065387671632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521357631641) (lf 7084252369413516525592) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 1080987069293920352) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123710025113761) (lf 990868890009583628) (lf 123710025113761) (lf 123710025113761)) (lf 3227913))) (node (node (node (lf 110510650499207) (lf 3244369) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288670217) (lf 7084360458003596869660) (lf 3288670217) (lf 3288670217)) (node (lf 21878194182) (lf 98415686041612) (lf 21878194182) (lf 21878194182)) (node (lf 925805) (lf 990906273405468686) (lf 925805) (lf 925805))) (node (node (lf 10182981059645284696068) (lf 810731505474502680) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 12819243183) (lf 7822257249148155150376) (lf 12819243183) (lf 12819243183)) (node (lf 135254830145746) (lf 1153019921635999776) (lf 135254830145746) (lf 135254830145746)) (node (lf 2040055) (lf 8707800039481580060704) (lf 2040055) (lf 2040055))) (node (node (lf 103914654638235) (lf 864793392700719162) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361316282518) (lf 900825490670485556) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690034775) (lf 6936669400828223897608) (lf 53332690034775) (lf 53332690034775)) (lf 70927023841401)) (node (node (lf 123708011454617) (lf 8855211858086892765208) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084401006900703232156) (lf 8265105231896812109908) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1053968771944571042) (lf 9445453618654073847820) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3178773))) (node (node (node (lf 7379454317793767399556) (lf 3277151) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772016813) (lf 1117002669220626460) (lf 15772016813) (lf 15772016813)) (node (lf 1810637) (lf 990890333708189708) (lf 1810637) (lf 1810637)) (node (lf 8657969233) (lf 8707583863400931000346) (lf 8657969233) (lf 8657969233))) (node (node (lf 204809) (lf 837755302262030364) (lf 204809) (lf 204809)) (node (lf 132503030833321) (lf 9150593959243499175976) (lf 132503030833321) (lf 132503030833321)) (node (lf 1549304248285167640) (lf 1153019922709741616) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8523833435) (lf 8117504231320823922724) (lf 8523833435) (lf 8523833435))) (node (node (lf 18144022454287) (lf 131954818285680) (lf 18144022454287) (lf 18144022454287)) (node (lf 11584834534455804051482) (lf 9298239976024551850036) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 140202833862863) (lf 7674584199774221926408) (lf 140202833862863) (lf 140202833862863)) (lf 70926621089889)) (node (node (lf 1351717) (lf 126457260212248) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 1117019165787357270) (lf 17114341567) (lf 17114341567)) (node (lf 8121098341) (lf 8191201122429109239820) (lf 8121098341) (lf 8121098341)) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p36160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154a86ac70d0ead434e390862aa1a31ef40294393863e100c1c950cf895e2e920a3c147029e04e40a98dce828f433c0ad81471b8d433e6ec81431cf543363908972a1973d4c13a50c992ea25b43b48970a18f16b429b50c5863e0e4a271c6e509c5418645c871320c1430e20782eea183040c02950bf8c361ae285ec2af15e542ee15790b983ea0a2a85bc15502b2381240fc837103d42d60f481e506e210fa859c0f701b540fe25f86b894eb097c7be48ad915a1a62442d03f14e91fde44287f6a16322943e050af899a14d2856c10300b142ae2f084cb08ad42a644a88b910b9429e02b90a581b6428e3de87e191721f8284fc7c9081e053c84f50a186ae10f284fc8b90ff6419284ec0fd21371f3482881bca13303f450f5097806e115a84ac0a720d5424e07e80daa123161437280f309c51f8e45987e2a11f27941d189f2a11b097c845c0ff00b3008c02c508983ea08e2843c61908e9421630d9080a10711d4840c6190d711fae3f588b70ff13fce2898ff2a0ff2194400c83710013f6e3728fdaa083064c820507d818e036283dc4790b8a12ca83cc0ab08fa3e9a83bc37d051541d628f812ca0e707f41465071805e0424136807ea0df1a7c3568744a0db11e42e2906b88c212ca829c03320a541a61578fb8a0cf07d414250658b3a040c0de506383ea08ca830c8950c55417e2ca8536a0bb004c097505b88e60a327a9c2af1ea5412e01981f52095416628f8130a0af16f425b4833914a20ca82ac8370fa1414e157809aa0a322943ff504f917221ba826c5b10935412e1578232a093144c2c550478b6a126a822c6cf0e7d410e0a98536a083147c095503f965202444b9503d82d6025281dc021011540e640e8862a06f11ac23490358dca1b842c2503386a21ad42fd503182da07b2817c02100a940b61c4812ca05704dc80780c71fbd1fc645287f0a05307d4146502784ae3e72812c2ad204707d411b50218536407e80a808aa03b0ae4185501b8e420a8c0ad862b1eba023280cd00710e910b6216843906bd405e1918321003940567ae862a9137220444d862a903b220440e501390ca124a808c48901353e362428f8ca01f020401381490111403603c807706ea043a805c03108a54026013808f1eba18a2803c88111354016241809aa00700dc22a500186ea044a2c6c58d08de16227ffc47108e6161a7fec0ef09c1209e3708405104d1d5e3708756879b0f34384873e9ff70c741b5833a9ff305b42694ff780a61f4e3e988b70f753fd61a5834703493fce2dd855690b321642334ff181163fbe2498fed8fa220dc4324feb80aa1efe45987be95f31b7c57c46f78dbe1bda7f4c8b911291bce1bc86f287070c6408c8382918b0c641c148c3907223144614fe78a1a062408f4fe583aa110a7f1cf7311253f8639d85569fbf047c7eecf610f8d3f6e25f84e29fb3211c45987d6907f20fc42088c0904722d4411482d918a20b2378c6df0de13f5e36f86f29fab1b3431c873c83431b340d04fd38da20cf2412c1591b9d1ede3db88249fa31b8438187529f9f0c741ea83670da20cea7d0c6e31f413f363878754867f0c7419f4fcb863a0d9c19d41a18c721cfa0cec19d06ae06827e4c1411b8d3f1e0dd87c91f8b22e43fd4aed8dbe1b2c1b686f088330d0c5768418904f1c3c3ab47b98f72209c1a1424f849e17f27e1c6d506793f0637084090eb13efe18f86e10e1e1ae219cc31d06710cf618e833c87030c641c04fbd8e061d527ddc6171f7307d41434fb781ca04423f2c8a50fc91d1e28c812a866f0c7419b47438e8e1a743a14fb58dbe1b1c5084fb38d9a1d147d8c6ad0bed0dde36f83769f5f1b3c3a24f6f86862bb67b788388bbb1b7c57644478dc6092c2ee85fa822b1a7435784d2821b04541a5810c8887111c1a3844286ef0ddc36486f49f5b2e7c607878118253eae1a3835504ed3ea65d18c250eca309a7d3c16b1f4b00d404a4fa386ea09e27a9c0331eb51ece3d9888e95ff0b242448033012d2be61b986f695eb00d47a948118686204445a882a94331b7c50c4af3806a120c04b4a1986ee1bda465c8951172222a455c2bb012d204e46588ab102509ee12385fc84eb09d41a4827a94230ddc37a4a0b9416284450c84e714412bbe1bc86f695db0de437a4a1394262be457f84e715e5284e5098af509d22bba509c4ed09e62bb2505ca09142613a45054a0989da13cc5044fa18bae17ea7cfc6c70ddd3e76014829301163e6e1768f998f9222e440c4f9784be0bb27cac36708813e4e3e68f91914a21ca7c7c02504b601527c6c61708e93e2e0fe86b89f131a2425b480b9102202a7c3c0411f0b0b547bd4f838916173a7acc0291eb2022e040808a9f0302b47bc4f7f84aa3df601e80548de71b143794f7b8106027a7bcc2a91eb53dde03c807706ea09ca7bac8bf11593dce45b88429ee319943144821868620847b7c8c5104d3db613580789ed703ec0dd4f698082027a7b3c7c71ecb22dc3e94f63820e0d7a7b0c8b70fd53d7e3f688b90fa93d7644d88810f9d3d6e23e80969eb308547abc7cb100f22cc40344bb88da11c425944b9897211a425d4f55880a1c3c1c94f538906114a7a8c37103b6044a7a7cc1f0c022c225f0c2470bf5283627984f909da28345f08f4d81d6138236ec6dd17fd08a61b083970835086e10d82290039) (ReplayFast.packedGroup 6 0x2bc0f4843b1e5e1d0c0ab87190b4e2a428a2c28f05423bd40fa914502ae45028a2c0af005e09ac0f49123046d450e099845f228202340578d051a0e0a3c1508ef5005e09ac0fa8233046e1b547fd81eb00ea43ee21490faa283365489fc0210111117e020861101021f3c3e388951ee620a42838f2b0caa117c3a484d50b1944f60be819703223cac74c850d10a544ee0738109080e44e616e835ea26f00ec04e48a9917a22a289ac29b207544ce14d88aea26300ec029512f80763dea454c8a91ca944b644a881d05de0bb432c83f106c61d9437c841d115b20fc39248a9915a22bc454817d00fa1f1c895cf6511693ff63758b4a91533cb4456807d11523cac7fe88aea067342c457c027011522a679688af115a01f428985bb0c220b54819858b0e92282445088a91a161f74830c08b00023dea819c4691f0e3fcc83087d4a0570104804c4d908b53ff63e38f650f9e2254040861105aa2824050856f10513f9e0c488411fbf002404e4a098c220b5432c48d184ce09bc1af48bf8082116a45ec65f1e5922be796865f115d22e601d88b78f8e3d947bd48af9caa22bc45680270266023c3e388b11e1522d616a80a0916711fc80548b19eca3e1a457c2e300f922b6796829b00f92296042902a913f02048044853804e3f7a420c0851fcd0dfe27c8a0886330c641bf474d8db61d3208ec085023904860428120823f021408f40a181060282197c317065d0276041809c84530fac114408981020222046c0810119023e040808e9063210441848159082205241bc8b510a50d0e45a83428f6b20dc3da480d906e20323f9c8370fe51fa641b87e88fbb20dc3ee45d591721752427c8b9109d003e45c800e900b22e4402488d917e22b2443c8bf117920be45f882e910322044684835910220d2435c8a510d51ec645987b090f322cc4464869916621a2423c8b3108d20a645b88288f5b22dc3d64857916e227a42ac8b710f11a66458869890a722bc34c45d5910e1752233c85508cd21464298466909f2144233482b90ae119a414c84f08cd0d0e41583428f5f20a41a1400f8f5e003a3dac7b5001d1ec63d8800e8f5b1eb40074f6981063da2379c6df0de53ef62638ffc8dc71b847de424f8dc6093a577c6df15dd3e7e36f8f9e94231b7c508427b8dc609ea3a9c6e10ea51d6e370875a8eab1b843aa46f58dbe1bd2377c6df0ddd1d66370875881a30c8c068433b863a0cea2fcc6e30bf12f863718be08bf71b8c2fd45fd8dc617f27a6c6e51e99137e37284de89c31b9427044e58dca13927ddc6ab20651b761588fba8db31b6436e487f914a21fa7efc081027a031c7ef808ea2530a947dc51279a0a0a3c0fa823704661b5419d5125854a08da891c2330daa3f2a868c08b0f931f2445c90d0a24300dc23f84d1223f17d422b511d8e96309a839c51720e5445637589ae80fb3c2c8878dfb00fa3952453c4d908ce116c42888b91089228e234846f0aa5225644088a68b1311fc2318452813f1d2c32c407d813e3c2c796807d015e3cb42e3843b0082341c682847f0062162409981e903da0424083813d1d3214640c981910aa6155c795884306be134426787130e4e1364133833b0d72116c03c81fb108a112445c8239112a3bd415085e70c5d16260578083004e444c4228847117222cc3e488a3011e0a3c1508ef504d60c2c30882cf0cad01f623f910d0266365401085c7222a1344267807d08c6442c26a84d9027a022c7958e990542144c0c98747025a3bd42c480131f7e17b4229511588fe04cc2a985192229446e05781331a0e135426c8f2b0a263f3488ac13d1d313f360c981e90b1204b42148fcca22302bc88e50fb886e210a447c7090515027e796888f1e16443c6fd90fb00fa443c6fd802721f6010422d8845108e22e445987c90fae02bc04f4843808e446a04fcf2d0106022c04f828f05420b3c77a826b0d1a0c3a03ec0411b2a008422d8843116e1eec03e50fb88fe04cc26a84d91e56144c2dd8ff30aa61b3c39f813d0e063a640c9858c911f44447248e5d111e443c6dd488f9caa43ec6a6808100621bac2d7849110ba218c45c88810f92223c88a8027011d445614782a11c7a09ac0fa9115046d43ee04090faa207028c881511d83ca07b403a8197032a10dc88dc04906bd4466054903d890e40f2888d11122123c2a88bc7130bc218ba88ac5e10c0d444e020845ca223443c88490f51bf5443e23f8fa781523e9a886d0f31b2943d604190f5221701043e8c7d1106e213422e51098082125442d9107916e210c22e5105804601f2881c48702d644060168094a1f7008487d47c5906e1f1287fc6eb178143f623f8fa6a1f7022487cc7d1106e219424a50f782c21d1a87ac027011143ce02080830042022403fc7c911721ef403ec0ff00a5004603e801100fd43c6366873ea1df11e42e184b6a1db1c8429b50eb820616a40de50b1807a43027bac40d0f5108f61a186991eea20a211ac23d002a08d2839c5150d711fb645c87ec8fff42c43ff4fc58c3241ca437cfc510dd21ce8588872a1d311dc22850e7a1ce37546e5813b1bf9439e873813702a23a6a873ced3028a39da872c25f00b1438e3de8d0b91721f22684cd091a160d7a870c22b04e9437e20b871912e5437601e90db8046430286cc03708a529d60108a749eab0c7c7aa50d78a26)) (q (ReplayFast.packedGroup 6 0x28c8e5c2b7012d049e72a8dfb00fa46a477a8029024d472626c8976a3530ac48d451c785aa023c7b38f68824f01046fd8127026611748e2c8452387342c04751c191a201d28b1c4850e5e1912853c2b715e53a6672a8d950076458c0ae8e99018e01f409991bd1e16429c7f58ef4a37f0da436b833aa37b02a48ddc2c315e5458e6ca8dfb024e04cc010807d22c60aac785808f0f961efc1588ef504aa45cc72a51b98f8e023a8dbc0370be6115a8dac0c71d3146ce3d587a923631c0c3ad51af880a1c3c3ad51ad88d211c432451639bf601f48d48ef5231e3952093c07d051e049c2449163005a028c04b51639b2a458c77a8127051e2bcc0548f0b1caa3fae12a88bd0076008c7f587d6a2c7049c0ae8e99018e05ac794850b051e04cc03e8e550076185c8b150a78066008c24485f308ae132c12f80ff214d049e0938e54a3570a3c8d4c0370be6185c0fa919f047608dc8d3c3690675469628385349ec704247b1516b8a0e45aa8ced0550111466e0f7828a84030b3c36e412780fa12046fd828f1a0a341c8cd82011e160a4c77a80370be6185c36e81f5233e193423a828b024e1c1c8c5c401218908066fd820100fa185c8c551419b2a22e48a0518b80823ca403e84811bf60a3c0998d051a0e462c77a918f006211d4282919d1e56467c0938e990312164c8d1c4d908ba46862ba8f8b90fe2122093c1270a42148c7c5828aa33f12042f7864d0d9e115a8cec51f02f1466e6fd807d09020a3c099847123363c2c1498f871dea1f5401b85f303ea342c3268457046e08ec8a086cf04da0cea8cdc4712335082e305820b0c0d466e6fd807d051e04cc1008f2923163bd48ccc029232f010422e9195908a464e6858088a3231b3c3a0518b8082120401b85f30c9a192422b87130d0e132c797845d108a413c2d3853a840301f40b08e99004e031c30b804109020204147918b1dea080432e86670c961cbc797518f8082365412d902f231b1174103cf730f75080622e88451096003c3d98201040e18228c5c481006e17cc8c4c64d0a9e115a8c3c0330576024a8c1c4c301a145ee0638141023d01f603e8e54a2f30d7c22fc0ed01e2007203ec07d02fa117c6fd917b014636540548f0b226e1f5c3df803b0382120c8bc517b88be37ec8bd8fa4a3033d9404e517b80fa45ec8c0817d08be37ec8c1804102fa46163f887d90139460e099815d22763a628c0c50b0a0e3a640c98f2aa2f745ec794517f8faa02728bec805042945ee22f8dfb2206365401d816b090e01f40be910f1e1602743eb87bf22f3414c8af8ef4a2ef1c6433d862ea2e700ec8b951758bce18228b9c0ff00a145c63d687bb00a945be228916d8da617da8b5c5930a6942ae0158219215603828b4c4cd01c1459e32e8628a2cb1c6433d862aa0ef028c8ad47b1818e142c04187b1059e3dec3ea87ed001e453c0f790768f630a1c14481ef06fa1ec43f78120a2c742ec7dc82cf06fa3dec7af8120a2bf009412a8054a2af1f543f6913b818e047a796c4d90f763dcc22d470190d221c203ec07d1ca90fd601983f480fb01f4796866522be3c2a03ec45f1bf6457c78591570e0201f40998fa49f2f210c03a470185aa117c6fd80a31b2a22f43ed881d1f2d01f603e845f1f4a37ea1fac2af012501f622f8dfb1e5a01f48af8f0b22ae057474c82d5018e142c0418611109e216441488a10fe6224c32c914f108218ac38083f50e320e0489d874ca2c3213c3ea5157a2be3c2c16a807d1e5a184422f8dfb052a455c77a80a31b2a22f43ea87db0fda225432c874922c604cc8b051639e160a5477a8033051e40128b0c15d03ae3a64063914f10820df479590bb08e211cc2c54fa589063e928afc45f1bf64576054915b85522bca8acc74d106e23228abc45f1bf60a3c579512d81c208143da407d88be37ec79681a71e52440c243816b1b2a01f416a88bd0faa1f6c7f491570cca184431586290d7e44b28abc28f052a026c0198ef480fb117c6fd816b1e5a3c2c03e80a90cc23cbc2e3843b03d122f601d8f84907710ec05781ea88bf22f422f8e54905f1074417883aa2ab0b3c894513b90622332893c5ed0bea1ae2454c5930a6d14a608388d088bf22a47948f2d0102184422f817d22aa449c785829b05aa023405087d51fd2213c294862aa24f055c8aa86110102450489d8893224e02328aac61101021f1c89dd15522763a628aac1931e56452e2838828a277142c4145127815e18446828d07051e0a8477a802f04d607d411b85e10c4e1c64797843b229644ec185445f9e5a22a4794845f1e160a6c893915382ae02328a1c507109d449e16a86110f9e443644a865688bf3cb44548f2908be44348a181572282023405782a11dea09ac1508ef503ea0a3c017823704661b548938fcb0212078a8a1c1570f9a3e442c891430b221704797871922a3133429d514f8a1645360638120a21b3cb409981d903a6075c8869141011a452e308828f05423bd4017826b00ea0c2c01c82cf229311748a3c657228b2254425510d82661644796861111523ca43e787cd200e3e44886862b0e323cbc2e091439e56141c857510da21a1f1a548c02f1521443679682a11dea0a3c0eb81d9026618444548f29010220a42838f2b0b824434346826b06292a46135807488bf3cb44548f292286117c8a2903b1b2a) (q (ReplayFast.packedGroup 6 0x30c3a352db80424b660a88088a5af4adc24952d582d64842969d1810f7547fe32786490e0a47fa968c027027a031c04487c70f963dcc3f192cea597058496552cf88b649cc27780daa4fb45ac283927ca59b1cbc2e3855708e61912965c19303d14b262a886138c2a184c26884cf0d714b1e07f80daa58b10ec18a52c38fba2192960c5ab09254afe406889ca57319d495c52bd88ba184442852bb90b6124295cc0252452125495bc7c510c94ad63978550a48317cc92052b3908e217a958c629255f42a424a52ad90c61252955c021255318a47ae808aa54f12547f6808aa54b142c42752a385da0284950cf65102d4a7e2dc8556a53b005c03d529b8a3e068a886d10d10554a662318af4a52f1784389864ca52b1c2486251cb8912472a949c253061d49de28e9276a523147428d927ea51f401c415528d80820272428c84710a14a2e3ee922ca4d7040c935525f805a497a944c48702ca0252943c7190b5a14ea785cf0b01b54a162ab85530d9e1c1435c4f0b8012014a72ac0c724851c3e38784050ea937ee0528d958586025a03ec07d1caa01046fd80350906365478591e385aa478a6cacdfb014a365404b5283830a165c91c52818a46148493fc5e90bde1ae293ecf9108cd49ee7f48f709da3469491687dd10ed36561548dfa80fb365403e8ed124f300f4011918d218149de30d8474a4eb008c01d90c10f763d94918527389ce116a938c0bf1f4949be0bf9136a4db0594933526b807648ea934c48320a5499e154809aa4cb13645db5263808205fc04e87d7108e1172930c0350906497e05282a9012d1fbe42387eea2ff0214020817f001e45fa92ec5e11eb1496e07984e49ee318447b8525988a21b4c2ec84cf217d495e91088448d9b1b342fb4dfb9bf6395292ac7e910ed494e00d80c304720c9406c51e183ea4782928c4c709c546962cb91a4a49f002406d524d9a16492e0138088a49349148584f2da16200f479652478a261542922c7bd1a1644fa26ec4dd0991488e0109223216122960c0850d1149490e0c0850d023d490615e8234a47f480423a47eb8a1605fc08f87eb03754616285817f230a047a91ec0190471424e2669092a47706142ce9239a45a06ec91bd0510fb148d63dd8f65245948ce05c810d11b148c60bf809ca45f031c06d522d830a02727b3c09d1ece0222892c1f5224948ae086921f81f623626fdd21f1bf548a612d8f7ca44f0dac0895225820644c2911c7bd2443342c807521f80821f4403e900f1da14876143828b0486486e20082e0a42b1654299426f806a049e15b900480fb01f4093826f0912485490cc0350135485e01680a30129485603e82b704dd484e24482c90066026a908c48901520b0c04c4f2b8fca1f32794c7e30fdd3bd6149808a9d3307f42ef4d078d960cea682c4d908b129e626c8bb484df09bc72a4a6b85ba0a1a27fc189014109be27f8e991bf601f42408031201617a42f7826f0bba01f4240845123e2049c0208a6b1e52134c0ab84bf14ee29fc26c86eb09da3cac79785c114f129ae03e8481024e341468384cf20e61ae453587291fe509be6fd807d09fe47c477a802904de3c2c149808b241f22c43e3520d803a44f626184d284df3a640188dfb024e341468380af002201dc1378019108610a40f1913d0806101c1478284a41713645dc520982ae1334903c4d922d62a0422c52058b8e155a901c1f90039480630a91ff8c261ae28dac6dd03ea0a2c20082e10692090c8da51fd8c9611d438985050a71479636a833ea3a7031c09e8840a36b08cc11b85f106751d06343872f0c95037e00d80c304660c9406f44ff9caa37ec27f8f290e823c2c020914182ae009c04487c722373d947c247419bf63a6427f8e550062010403e86170e813f360578031090217cc15e826b08ae08d411b86d7003201d4084833a9503211c43847419e5213340ab807d0902049c22e88451a16454c147919f1502112408a91410c9a1a1c3a04a818902115c54085e90bf113fe72a8dfb09fe3c2c03e8fcd1dea444614982571f0e1f6c16a866b103a0bb27e6c04123c913fe74c803100fa120427f8fcd0892185c15591d29f9b01f424081271a0a341c8ec845689ff3a640578e55008200c403e84811bf6049c6828d0708de12347f985bb08ba1cbc2a988451096212479784cb099e1f843d9886b0cce1bac013860b04a6444407b810709fe138c88d8fcd236a036a535cf2b09b2116c424886b23fe29ac8fe51ff9e56136403e8481024e155c2a987350e5e133c3778f2f09be1bac2cd8bf6a3fb16442e384fb0dd63cba535c07d0902049c26584570aa617bc2c885c70dde0cfc79786eb0a02035406b8a6aa3f741cc35c861523ed47e6427887aa3ef120423a51f58a460e4409751f3855619228f8c48123d147be3dd91ed9eca22f28f5c01b046d08061008f7aa3d317cc86c51e786da0cea8f2c20123c711747ec8f68a3c30ac411b51dfa076438c817407f80fe40ea8eec61705560a1a8edc7cb0f7e422a8ecc4810bd217bc22490730ab218d423a51d780761f228eac5210d71474e32685431f193a6674c8e54a3a3438c045518f807a1f26010815701fe1f240444e999bf6463c74c51cf831202728a0c28f0c2e192274ccef500fa1624794820102ae45022c4c0370be61622093c07d1d32049c8e6c489005a) (ReplayFast.packedGroup 6 0x6ea32cc6591ef550f61c78284a877133427e543988da0a2aa1bc37d217550d6a15849a807f00fc0c1809ca8671b2c7fd52d3a5a6014aa18c743130550be01d90daa85b10ec346542ba4422172a14c98115de238aa13c771172519663ed88950cb148a60129228a28f451c9ed54258e96304aa11c02f224950862fc85fd0d5a3f1484383550a3e43127bcc0b3005a3de2a0fc5d70bf150763a586eb17b9081e85180d880af081c02b541b853a0cac58d5419850a505e00d812ea82b00eca09c495256e0152817c495256e40baa08c495281f217c3df90daa81b1bac305540b805a3d6a7bec03d231a3df2818c4312061502624381652201063e065818f0255501e1b48336a80b05a404954039f260232a00c26b015e0c522f8c2c70c2e4f7a2f5c5f10bd61ae29ffc6e715da182c30382530bc208d299cd339265d4ff621a84310d294b8623592e0a7f700c422a53f98e42184480a53f786d604429fac68309354fce1c48288a7e316c408192d6a7df0ac485c50d988ee43629f6c489059602629f5c40f05e14a2e8158041251621329f4c47d015a22aa8d1c03d2345047e285813b023d4f9e01682b31eb54f960a7808ea7c716bc24953e19ee63d9402088bf013a13549ab53df83ea0e2414553dd890a11cc3198558a7b700f422e53d98b6e12ca9ebc29b01154f562ec92770d714ede20b93b6a7a718e49e8c5e90bde41cc2a853cf804249260a89248a33b14dc8ce8876a79b02d425c44c9819e13229e5c47b0b7a1a1425853c98d9e134a7eecfdd01114f1e3988646a56b144c2dc92b4a6a34d4404653c588fa44029e1c48308a14f0601390f901114efe9df835b1f454efe0369000a77b122c27053bb82aa052476b4fe782863f9a9dcc03508ad4ede2d981bca76b41449d9c86109254ec67f78088937b0cac4de53af85ea0a12483c90d120a13a448352d780764b5c02953ad891612ca9d5cd0b10ba4d92868c03b21a14ea648684f312114e9e23f8456a74b16c424953a3a47a01d29d0c47f273f00c422b539d831244da9cdc15527330a74047539788fe113a9cac5470d9e1cf29c9c40b0eb14dae243816f01352ee60398462949719f433c8f128763449c84b43a587620ed41d28b569493292458a8a47072e292a58aca4907360e8458a4b21a6d62b9a589c0c7004e2ee40904a4994922c4c1d68b20a7230cac670538b98ca32040c48c5e96530c7c18e938a964b05b41f24b1fa7222ca458f839716494e469c88b2107462c529c8c39d075e2c4a868c02121a103a607381a481cb03a4072801c9fef00ec7fb8f7aa71f324c01d8c44a71b05b43998554a71705b421a873307c54e2612b8b049fcf3d847b28fe6a70f1fc4430538581164e0e33a90f8a703095c1958218a6ff0cac775537d81de00729bdc32103fa41ca9bcc1f5005e08e29bbc0d316d54dd601e910497731fc43e6808e94071b5c19e49fb85460a84774493d927a3c4414e8ef0927b0a5c1498efa918f24fc49e84ed1289221e3928887118d1ede3db89fb13fa13b450149fb89e213bc5e047b7976627ec27c8bb88d331edc34c5373868a1bd224cc59909314dc612f82571b09378e14d82950532378a9b7c7b711814db641688baa6d718145e7536988e611ac04d8015051540ce81982eea55b050c0465033a06620625fbc03b261d2fa6025901697cb0bbc40e92ac97bf031c27f4bcb9eca3da227fc4ff14173d7c420437f94160dfc5e584ef09d62fa25e5cbe509ea2fda1bfc4f706fe13c45ef4aeb9ed2329a572cae515d62f243018bd495d718043028bca95cb2ba457585ff15c94d9e26c8df4a6cb1a0c24a53638cc6125a9b0c4cd26a54d7e3088828a6bb19f424b535b8c4220a28c0c03b23021f1a9acc29b0cca18aa9abc17d0b0d4d560a2850b023d4d4e0ab932f26a33e4c29a455b8b32124a2aac55508d6156a9a7c5a509254d3609b829b01190e461c783910ea94cde6858f65266e02229a5c0f101ce01da6fdc02d1bf54d260b782bf01314d1e0098094a68b0dd413b5015a02a023a9a1c51f0326161a8e0cf63238145ee285917aa6830adc99fc61705154cf6266916aa6771fcc43b53399fda125a8e0c0af23814cde000809ca66b11b42358389266704bc998c01b05154cbe013815701114cb607d8135018e036c3ef8f6524dd4cae03b807901ce2342994c389025d37ee2448dfa8c9f1d643a983470d3a1bc2323c64708da193a993c24304e5092600e901704920d7a383c7050e0e11d2992c47f08e94c8e243816b0aa54c867da837708a94c7e3d487a70d8a2842954c0290bce4aa298ec4790b8a12da98dc3f921894c660ec83d308814c5e3688709218a0d1c20086dd067110763b283f108394c5623b900aa6272b9c5e78603178d4c4633e8494a61f12549618f7a8eaf1c0c3ab530d815a0262985c47b0961417e283905ea2c3020c0c4850d22c20272984c0a901314c1e01482a101154c163348494a60712549618f68a603178430452ff807a4bf622e92fb8cd24bd297cc60925ef1ecc42552f5a5661252979c2a503ea11cc28c85171f720a2c16f90c4a5e30aec04d52ef88161d6a336c66d09214bb63898550a5d7183c389864aa5d3154c2ad85050e264b9e41488930c5522ae01988aaa5cb11c47ff858508161d52971c66309294b862398648a5bf058428c8552a5bb)))) (q (q (ReplayFast.packedGroup 6 0x47a4013814901fa023c3e387cb1eca1f8ca7480da837f44ac79781bf0916532c6ce846108ee0254a2084b30b6e3cd453b817b120506fe0df8f3514ee3ce499e80951c0606fc79a887720aa4cba53bc09502ae380a0dfcf3922563cbca658d9d006211848748477012a380c0df846f0a3214f42598ea10162525409e94fa837f44ac79794cb1b3a118498a8477006202547018d171a2a2acc00b81bf0266052409e8ed91d4202c42e294f50972155c096863903224cac34741bf9e7244ac79794cb1b3a118498a8477037e29dca4a8e5d1d42061476c816129ea04b2559cf3929ee06fc72e8a77030a525476c90f71d4129de79c81bf299636748958f2f0062118487484cf09be136455941bfa2563cbca658d9d08c24c547cf803121d2133c0be94fb016241ec2e2934b277a1edc26c81bf14ed53ee04a8e0322563cbca658d9d08c2009c01890e909963b642ce80fd1cba48e40dd87fb80121feca7cc7e101b553d605885c529e953de8958f2f29963674230931508ee02547018133029204f476c8ea10162171409794f58972155c38481a09edb02cc7b654f38b3a53c626c8574a9df16dc25b54ed8016116aa75c47b0d1212d28f1c04123c553a60048f84a9cf0de437854e590ba4c12895cbf71cb93bf6167868326052fde88d891590b64c120e1d42b274902560e194cb1b3a02542308f2e812b44ac432880110ba2454a658d9d17ee3bf479a8487220204cc04a94798b6250fa04ac0951d4205fc72e4efda25621745fb81a710b63dcc827848f122a025475094cb1b3a00b4293813b0a1616ac29a84cb0906115c2e98f9f134213a445f8e5c97ef413c77e8f3517ee0254750850b122a51e47d2512b89264e945fbcefd0b4a3cd248ad4cb122a36720e1d4cb1b3a070c48ac0a700fa028c76c85b10926025475094cb1b3a028c76c8e5d02fe0294789912b10b5070e04a8ea129963674a7291031e6a2fdc23e93c528823ce4a4a8593122a070c4bc4bf7812a3a84a658d9d29ca440c79a850b00fa169472e8bf7092604cc42e904f215d5396a658d9d005a3b64a72807d0b6225e42e98487220215249e154e59db2025475094cb1b3a11f49e28e5d02fe24540ce848b096616dc0ba4f3ba9724e1c72a4095812a057476c8e5d1e7601f40b28f3529c74b04a52c85b22373dcc8894f3ba9963674230809502ca3cd409984cd1e76122c9038f389e77532c6ce80a708fa12d4a058f3b05521a3a79dce5d012a057476c94cb1b3a37ec78981651e6a010479d807d2582446c42d4f3ba9963674525c2b72815025672e94cb1b3a00b45fb8ed9278a01f479d8f35090e025404d80a529c65294525904ca9c7532c6ce802d278a01f479d8f35090e02540528f131cba22c442d53c5814e4f1279dd4cb1b3a39745fb8ed90b56123c293802d024e3ceca718a4b029a532c6ce802d024e39745fb868d0ba62a3aa71c02d055202940494f8988f63e2229fc53f08e9538601d922ca46b00ec91a90c09cab04d472a54df85921932917c135245d3bf676c816b1df9537636486eea9b7413c7f4853508ca18a2949c2cf252553661509384a9af217497154d58042534e53a90e327ad534622e94cf909a1f1488254cd8bc2113aa65d375231b00f48c651bb815a46eaa64c10d11b9531e01e9008a98b144c2458f8ca987514c3e554c19ee64022a5fcf9127653bf677e8e5ca97b01f4a5dc5a51fde4cbaa28c617050d46de24091b6a89f096ca274efd9db22fde01a944900fa09bc79d866317ee3bf47d280a301523674a288f1297ef09bc79d803320a607d41fa82af289211b414380a3015201f41678d9d14962fdaa5cc5a1092552de24584b6a8ab00eca2a8f84a96b020c02092bca96712fc26f54b188c212d2a57c5e7054200a404594ad8f9e401ca55c6110cbe18a2a54c7cf200e3dc28f4c29b05263cec8f48efca94f0a4c0475239830a48e2a20c48b2881529615b8f3aa947172405584b6907f1d6441383ff07c91be637c883f08391c9637e8724a1cf04f40a08e0e828f051c87354a18dae3fea7ebc54d07bd20fe41f872286731b4419c47998f320dcc7eb549f82da4912a4ec26b046d526e36286eea9331d94a4bc6f90e99525672e81891e7146068c0913e9eaf3d5c10b54938b76079a922c7330aad0156010803b248a0152a48c3690daa08b419e436d8d960db437a483390661f32407c6870f731cc4325403f901e00fc3dc548f9e56023aa46c73b0c95522e2c884969fc305b47f0478d8f1a3f5aa44c149011d502e053940aa90f1bac4d0548586e2043aa41c2f11f320232a40c6c90bb951fe3a881970b1551f65778a1900210f5e1eb8442a8f7028495082eea8f304cc857547782a20232a3ac02f066209b41195405805a028ca025473871e41d2a38c2ed06c60bbaa37c2b326d551b60b79442a8d7059404d4ef580523bd2a34c03b04be40baa33c8bd28cb3d94a31c85b26c94ca628c9328a8c31ccc347545f8e721ae2a2ec51309165172816c51902ce40b2846c7bf211951762db858aa8b70554047545985224faaa2bc8bd05aa5132a2ac7d728a71efc882545184aa513e0129414a89b4a84176544b85660262a21c0332885512623e80ab0129511e2d58496a88b00cc1628096a8870b1404d4f6b829a3daaa09c03d282551062df84b2866f0dac19b543f81fa) (ReplayFast.packedGroup 6 0x21743e38f652bb244dc0d78492ac430ae40b391eb0e8d587ea1594b8ac3b10cc18641a990ba216c42f8d0b1eca1efc89f9137035244c2b0dc13d1c31411e33c9046a1931d24864876b0ee22682a16d42d0615586618f83210519585e8d9931f14221a743ad561588761a2c18855b3ab66023aaeec71b2bb94076218901cac2713645fc4fd387ca3f4c1ef56118e325772aaad5550f9d583e36a8ffaac1b3e4429c560b859e4da2b04c3cb0515508e1359422ac0f1974a00560584c60b7418556038c22198431356018b8a11e42ab55ff8c22197c31355fd82aa01f2969c03b25a557ee254868cabf307d47dc828508da0f2c2ac55f782fa564aafac31d063e0f7aaf9c46f08d612d2af8c2cf054e0c2aaf7c71b136157b61be8b24abd70a9414555e98a264f82af3c6610c225782af2c5bf0971578e0aa9014abc31c6c80f55df8bc24092aeec6612ac1576e2f09124abb340ec8719130abaf0b3c18555b9886256e2aeac6df0dc21ea2ae9c19302be0e2483a55d1a0624fdc073c0e703d95736ae68554ab9f0a848a940e781ce07a2ae5c68b2b955736a4087aaab9702d4ae055c99ee640aaae3c6110cc618aaae2c6110cc618a2291c5230261570e0c99592ab83172425c55bf88d2161aadec7d72b77211c8154f979ec63e5aadcc2b906294e060ad9380ab6f04f471055b5854a0c32ad9c13303d1431e0a88719218d56c650088e3095e27f236dc6db0ca956be28c81670aad42fe3a887a89f8b0a347e290bea48f11e42db9246a37304f4a8e91b8ab5b1d243d2553382c254caad5c43502be079aad4c1570e324052921c25f1ef93f7609b8fdd2485569e20b81bc952b180c54a55a58a3204c2ad1c00908b9490e09b9242a6b74d6c29b4f9b9f364f5aad0c5610ca9567e0b68554ab3b4d947f68ef4ab37186c143559986ce0d7aacbd0f9115d565607f814101b550dea1b914eab274f7c1c4815f08e604b2ac8d0190c5d4aee33192baab1f4acc804558d8dca1b842c6558b85321c8431755898f221b8aac3c85f093156161f4827d07c5560e36a833aab03528419d86d10aa955fe39987aaa3ab00bc08491d4aafb42a4317507d87f610fa09cc13901f60cac83e514b8c22452aabdc7ed248550de3079436aaf31844427553781fa54daabbc96f136655d61ff8758aae73a6435c557182fa15daab7c5b90aa555b62369068aad7001c8a555698cfa0a649f55567827206f2ab2c0852aad4a7e289929eaac70a6439095618c2218aaaafd0c304a60b3caaf86290bc2408e01982af2045557e3079068aabb16e42a8555b85a608f2aacc3c90aad555e285935eaaab401c317555381960072886c31d064208e2611d10d0ade308a101c203001d5546136826506bd553e26c8574a1870a64861554da83e2f32aa5c99500de285aaa4c29921a544ee09a913aaa7f142ca9f486f837a21bc29d554790ea401c8bb52e78c2219949735545a66a18baaa1c00d01c155060b29052aa7f04ec29a553d81ce032c3a3546b890e51aaa9dc32501c54da60fa9368aa73032c0985537829606f29b4c389055a0a122bac1810a1a15d299ad53705e14176159838902c64cd49b4905d013554de7f48818aa6b0594a99c51902595476042951caa630e241f2552fa50a11d273dc13d0292055c73d51eb802647aaa96c31d064208eaa95c50b028a14daa94c43107d1549e23584730c954f76242864727ba1932a92c50b0a0e3592a91c2c10e76191a8f9c61723e55486160948ca34b05448d2551f890a19142398550aa0b11a4a82551d8a1a20a2a8dc50b0a0e3a921f3c31d063e0f9a0c5c323063e04ba090c121023a14340c555198c2e1912a47d48f01c1545e0fa918aa3ab09b403a45238a4647528c5c28b23160a1aa8ac13d01114c5e11d93170c99544e235951188e61932a87c6eb0a05543623484710c99542e37280f306bd5426242873b02da3fcaa51c13d02394fe6333874b184514a605785288df31d9437c538185464fe28c2c02b27012c5609d91848fd704ec3f5483f9fa220fa1d2c3a516292c4e09e8b12a59b121496652a985424aa2504c6651411406e040901aa93311f4a5154698d0651a2a3fc5c128fd4f9601093e4a65b008c99652ad85464ab24fdc29b13f54c661b3931894ef0ad453b43f187e252629e5c48b27954f7e15693dea7cf029c9f3538d8b8e4e329a4c48726914c3623e930ca62f0f2c98b514f8282453aa36c48728d94fbe30b93eea78700d49e153b989064ee274cc6191d31280e1b58a02aa0f03ac7ed4fbd8dca3ef2a82c4710c950cd635c83350475540e3a589b9936e25d43bb89b8aa030b7c7b1548d890a5232a7fc0af08620c52a7ec0b51f1153ee2458f88a9ef122c2df8f88a9eb14640b08556a9d302cca75549d87f60b82a4ac85d27494ef639d8d16840300ec1004f6d805e3db2995c02f29394c560c8842903d147a63f287cd201d44ae28985bb0aa540162ac87130c5d3ce63f187fc9e6b1fa44324f2f815a2bca789c0a51db3120c4554ea1814a2bca72ec0352009380e23093149b3b145c93f4d178a32059c2ac45299a2e01dc29480789a2f01240238f6311a20042559c19315653456153838505be0a12559c51f02be04aa53bc617037f0e141444095a99636748958f2f0062118472e90e9099611dc04a8e03037e02c40598ed91e26)) (q (ReplayFast.packedGroup 6 0x4dc67b8a63196d08a666888ff18de0eb418f831d122233bc48988ad19ee16ac0a8896312aa24241f58b1913460f744cd8a35045220e4416896d063128d635886a306420c7c3ae873d0c6a0a2a4cdccd1115a33dc2d583ad11fe31bc0a88909122233bc4898b1913460f7449f831d12aa0c844cd820f19c208ec0178a3496330c744aa831f12c60fac6378cd119ee054448486b1069e2c9c58c8228964f1bf441c882d118a25b608b8172915b33441d688ff18de24444898cef063e0c7429385b112c625544b686fd0d862c9c4568228964f1ac41a78b198eba1d943aa89a492db268c399873b19fe33ec910885d208d244e2d8896c9223334447f8c6f075a0c7c18e814f1222257c4a9896d073e0e8c2da85ab011a25cc67f8cf70f9e1cbc80395c719f5244666883ad0b620c7c18e8963072e255247fcb1919de0d3c1a2843d075a334418f831d11fe33dc2d5896312aa0e5c4b648ff875a0d3c1a28b19087a33bc668814b11fe0d4c18f81651222258c4af81b10336244a488c3ad069e0d1458c843d19de33440a588ff02ca0d4c18e8b2712aa254c0d8819b12212c9e1cf9391072e0abc49b48ff863e0c7447f88fd072e240258cc3ad19a20d141a98b1902de121c5319101196e31240858135243d2c6667b83ad19a20c841918fa5006a00740b18039196e031c58a8c94946b0eb4668834506a6312408580fb11d10eb6668848f075a28d45378b19017d2c8e1659010963332540168cf7029a5a5401c805f090611442658ed119f229c465b80c7162929c628f8163031529be24780bc946b123c05e8cd10b620eb41a7834502de121c5318a350a26155c3998445056657d251accb719a204d451a4a638a32062a51accf919a20d3c1a98cb7033e060451a43e782de1cec16583e6875b33442d88cef069e0d1421e848f063e0c741d68b6117020e841cf8a712d3a2c9a1d6c31f063a298c5ac83ad075629bcb4e8b2294c70c741cb839b07322c64531969d812202f2003c00726bd57760a9969c907b0a8caee47f7a00e4bb220dc18d08361fdc41e56cd854e50627c9cf930a755b2e0109384a20f441c44956c984f6507cb63c447046d4ac633192b0acd759ac42556c588de1562b61c2bf15e5504601e9410ad8300e422d553ba36e54ec920558186d65602b5fc46308a700dc23f8452aa77132ca9d52ed88fe448401b93a70bc217b4313907325d94ce62d59338ad7b1c4c29d56bb88c647c2abfc4332afd291e19582ab148d599e24296669b3b14546ce56a3804a5a8ab5cc03d256f441495b92e2ad6f0e241f056af804a5abab5ac61723ed4e5e15094890f961f8c0a4802906565a0c071800d09963d5c2f093968cdb16d433656b389b2531c3a596b1909221fc2b94d9589123652b57c1032d455aa601296a8ad5b3f445ec56ab807a4af2b54c25b1ef95a9e2838851298d580e38c9602ad4b197c12d85e725f24f6ab51c03d04b6015e02b845cad4311747f18628ad3f0564b4ec7210a75506628c816728315a6e28391a2ad334804b18555d8e665572a44c02729113cd62f395c4892316c407e84911e6a5a0a2bac5751ca95a5e0ab91531f264cf2b4ac031202d15e63a5859b09b215e2b49c14327312036304880d11214e660149398a84b1baca1256918d0e47ca441c86320991fce3758bce8aeb15d43f98882ad1f08245845669805259a2b46c6692b0f561c682568ba9220fa2b44d1c51a091d0623884690e815a1e7b98d04ab0f211cac346af8d5e1cfab32c5e72cc95a162f381492cc95a0e015814b06560362b40c4d917e903ae07584e4842f0cac10b4f5782aa0cac7ab808ea15342a4ae2567f8c1221e442f567d88e244a2633cc6718ca0d7ab3dc02f2c4959e63758667183d59de3348b4490131f944045675a9220f82b39c13d1d3559c6b36868cacdf03dc27e563f82ae58fab36c43b0b8e07b2b13c2c12c4d59ae44a8654a947031ca5153c18cd24f02b34c669254d589e3439626accf1cecad756658542598e30896618cbe227ab2fc7332b5d517e395945eaa7b059ca9e504588de11a445190450aad59767fa81e296432c845e6565b82aa04f46af5659aa4647aab2bc5af2a1d448e135802f03ea448ca1156558d164b12b29c5a72a1d59462548314ac9f583c119564d859e0c42b25c1931cd9548e134826306bd50f616f943c9fbf05fc7ef811ea9ff53fc0a7815b1dc953fe76b81511e652c5e0b6843105821cec1f49523292253fa562cac5041a2c5ab24c32b14c1591e067812eac8b0924126835e809f0844004804f01b150661c49418ac8716ec4d05641871204c2b1fc1551e6558f60aa8d9aa10314640b68389164a04bc39587390036033c840828a911f223c8c555e9891616dcaf447998de61e640f6563b900a0842b1cc2ab0c9558d63449634a0bf1c7482f563783023882b1ac47b23e553ee2db94fa97f3166c3a58bf8a78f0b049e3563388e61562a7bc1f90519435e2db90d6a92b02d4a7b41b59a1652520d5c1ab036a4b4ab17c4950cba58bab18c73b090a1932b17d17325274a4c897562d8c2e54829eec73b27b958ae2f09422ac533da4649562788660c52b12c31d064208cab11c17d2519109616f842506154ca60b39328a1df1a2c877541787124fcc1428473282d53be23c94eeab330c74acc55d98f7e48920d7c08b1a16) (q (ReplayFast.packedGroup 6 0x22dc4e4895905aa324a4e4c67d0bce4abc7b848b7994e19c416a88b692bb1aac08f895d1a2126fe05f8af292bb19f40d7803919320b54987495999d658a433e92a1218522de2078be48d570c8418f93408c4302fc85e4249875e0e745ad41b5806a0b244f841ab823e478c647419f88ca14e208fc19f12ba28d408f81ab036a498462f41b5823e329ca6b811f0356329c68593071336324a0d7c035202d06ae08f8ca7186606a462f8321063e0c7419180350906007401c82a9050a025c17a92e30466217c64987bf1f1d06a661996cb06420c7414782a1192600dc119901704a6198c01c902e823f047c0d4817f026e4e9442e933710b506a608f8041035206d40d78c3b035631620dac1a9023e06d4310808d0266062a0d5c083063e0c8c0c58133011a1f1c3e68d0b1eca3e4442e809d245a05f41f38131139626fa0d4c041023e0c8418f828f035206ac6648c59031625540998ceb050a00a416788b7011106ae14782a3054206ac4aa8cb319c6062c0b389c919d106ae1a8834f068a0c843558353063e0c8c0258c45050a00dc12441a9810e123c0268021017206a44ac8493035644fa4e5c5050b564d6ca2341af804206ba4e4c6632671188666493071966255415c828f1976053c04643e7863e0c8cad2411f8c42498408f43198576255208fc9c91eca0c6408f83e718aa00ec4f3913687cf18844e4832106460f9c4e58039006a00724e5cf6506420c7c191809d1ef605f4167905b02610f9e08f8c3b00760f9a4e4c3190f76216c4e492c1285e31524e4d2610c41085e015821693770afc0ba43198c42047c4888861063230ea430c48724bd188608f8c6513ee062c09986211eca027489b8a6e8c431fe4a3c411f9376047c63f89f910b64b0208fc34f06a6045c0cd817f0106272409a80c7139616ac285811f0fe23d84430846710da1884a2349cb826a05fc08b927518aa029447a96c302e918863108536939334a40638041162926ee1a78353022e066c5308487137649d492f8c589377121c538817f137622ac92f834506a60c7408588db01f6313c62282a9146526ee09a817f068a0c841a9831f014a042c4dd82bb00664ebcb1249bb814a0c7c18e89bb01222aac5198c4501f627344e4839f13952aae0528321063e313c14280fb05fa198c4e74a3386560a7c55549bb863a28cc4dd80fb189e0cac6224a7186420c7c18e934902de0afc1ef82f905092986642817f14c249bc04e8a6f985a00e4b4a4a619eca16c495d4a3593ca067a4fccf651ec23f7a4fbc17d063e0c8c62f8c65030a04c428f8c8083170d3c1a9831f064604a494d818a93e70af44aa49f186420c742f9823a93cf48b40be89bf863e0c8c66190591a4d25764ae819f137e279a4f5c4ef092527a63908990937f00d480b803905522bcc05292b7188125760cf8c6912ba27944df8cdc93cf33744f2c321063e0aac99f49bfa5c621746859307199a266e152895492db00a4a6c495d98d23104647819f12ba3334334944e92bb00844ae82530cd250524aec037063a5894920828f270a33724acc0210f8e1f2c6858f650f7e2174b17495584d659ea489c13302ae04f466d8a63195d08a639088f0835b009c9d8419f99a206b467c891319a206b467c819f045216441a78353063e0c8c64a81a3030a010494687d5209e1fb44aa8e55247232dc06b81312a6a141429a8cf692ab0c7c1918133026a04a465b4913ac3e31ba488c16514c522b60c0850d234520e601e83e7a81e4b020d6c1ad192a3344624831980464fc20d6c1ad19ee334435183450d6e0d4c269810f099a03f44fc805f11c906b61148cd1069e0d142dc844519fe06b407e819f045233441a28353021e164418f831d063233bc1f383e302de31bc33f943487cf16442a6873b14c633ec65b8679026a50d44e08c6f00be3e920d6c345045216e435186f119fe0d3c222819f19a21ac41a98c490226040c18c8cef035a2384477876b0eaa23ca18cc31f063a104c84789f313ee0e842a689be835b123c060822919a23124081834506a6044c2dc8cff02de0f9c5388cfb196e19e409a86971389067e66886b10d460d3c1a28353063a067c2228cff035a31243788113020627bc4f2876b0eaa27c20d6c19f19fe0d3c1a28445063a06b418c43ad82ce298a0d6c3ad033e0d3c1a2844519a20c745378b5f19fe0c8418e8323005a007464a805b13ce0c84191802d003a00e42098cef036606b404e8f6510b60c749608a6102de33da1d6c05f033e33fc1a78345088a0c7418cc953063a1ac4351834f068a1bc44ac876b0eaa25720cfc229091e0eb418c8911189233e4668834f06a60c7445685cd020620e465b819f0302272a488c31918920eb466888ad0d460d1435b8353063a138408189eb13d213a437a89ee915b0d141a9811286330c6424788ad00be4f0c05e48ad875a33e418c822919a20d3c1a9831d099622b467b8839196e067c0c0805f155d22b6668848f122204cc09d88ad196d244667c8cd106420c8c64a80bd1da200b447fc039003922b61a78353063e0c8c0d181289073152453143ad863208a424786a30d6e16e41d6805f017a134c9e143ad891e02fa033d45310bd017e02f8067202d0c66668834506a60c7408780fd11bd08a666883ad11fe08a42d88c6f19a20c64099840d213a403a18cc90902a2) (ReplayFast.packedGroup 6 0x52328d1c165058648628d0c59909264acc81551938e5e48128b4c15d242d45962f093b8a1ef4ee472e86430ab1349e018900b08a21b4c69342cb85964daa84ec5db2315423e1658e5ca0c31f5445e50478a3e064c0ae812b0026049a817c61326493f7e42291129dfb1184a204dfd88c2336a694c6171a4f18642fb4cf782de512a674c6110cca552266ed2371395336e24593d899ab064c87b45b5882616d4a9b4cc98bba1e9265dc29b28ee1f3c3e690071f22459423290c699330dc40884c8f8042023a645c1632885319624292b498ab05fc9464a6d89b2468445f4a5f81463e9252ec6ef0dee1a7c1a485fa949317cc70143a594920e945368a5d0732297a536c3ab073e29b23c2cc550f0a2e6c3b78c128f0b1db43c28baa98ab1e043bf8767173d313e6fe81411b9531066f782d51b752f9686489a497030d6c1a4811096c319c47c292c309352d7e017923d00f52d6e2f98037046d2d66017823706d255444219552964f05140444b1582860a5c0474aeb807605fc58a800325a52abe23e94b6955716b4ad34a71898e03bc0684a3380664bc24a9c2a9261123fe97a93da8353013c4a988ff1926266c0d448ff92a628cc190831f0646125442e885b1a163d9447f8a71261e0274167817d2c320a14239828f054e04c40468ce3028632ca538c0392d2a4e3a47fc8ff059e298e190831f054a0a1247fc037092a216c7b28321064623fc7bd4a338cc6013a4f8c0e109ea03624a9c96d009d25460b49212926704f48c9492b8eaa162a45bc73b2b3d046e12d8257189101fe0b493ec80bf0584531404f80fe017c0278cfb05aa020c08f811b1a5222dc62c892b190a4cbc3e38f6515d524ae18f80a3090644040d5813302d22bac6648d110faa031c285884f0fc2183c85d8ceb065600ac8b448b780be01fc027946719f5046e03f805f009e33ec16a88b70236316245bc07f00be013c67d82d5023e440c6428aeb004e1f54685808b036f0a3c4ae411b804603fc7fb404f80be013c08f835106420d4c18e8323116e06dc00e804b023633240d58c85125623f453181571a5124ae18e831f12a21ac4351815f02c23444694874512b60e7438e8953087634ba0d5c48302ba440208dc35106a6013c1908323003a012c02f811b24c2321208dc05f116e0c7418f81b712a20d441a9807f009e0c84191801d0096266c6758041023e00a408d87c701160a3c0d58a708237020c7b28f7b013a0b3c08d88290c1e586245bc04f023e0d441a980af17d106de027835106420d4c191801d009606dc153805f1a2206dc19582a519d506de02f807f023e2bcc4aa8c8519d622dc0d5c02900820c7c18e843107be04cc04487c71eca06ac7bd405f80fe017c0db46ab86a20d144f88a33057a09e20dbc1b700760c7c9f789e50d5606c41678f7b0fae1efc46e8ce128d231aa46ec03b1f1d06de5558c4513ca1aac0d88c49185a0b3c4f3405f80fe013c02f8b2713ca06c477e8ce080bf013c0db89e500be28d4b34405f86a20d140ff8273155e095c02f86b706a6138c35183450dea0c84191892b1266007403184f111b906de03f89e50902402c0ff8351068a09cc0db8aaf04ae1a0c574863b13f12abe3558c6e836f28d4014808b0f8e3d940db8f6880ff013c03f8ca7192a2abc61986830d56317c5938c93036e409a593d1f114662c660329694955f2abc3558c5e955f32541908323146a097c47f91de95570c7c9f74a3386420c742f98238916f0cac688407f93ca329a027c04f00fe28cc653407f809e00dc018811f063e0c7403f8a3318b233ac0d5912f0faa342c77a88af227e33ec147813308620f7a0d5c321063e0b3c14282d5054e33ea03fc04f006a28cc642404f806a007c0d5804f190a317c07f81b71fed013e0d58037009e33ac6498ce302aa22dc89f404f8356007c538808b0f9e1f2c40587bf0fc601fc64c832b02aa4414005804e80ff01fc538c293053a33bc4f28d1080ff06ac01d801f00fd22de3e38f65225e06de16781b18c2e58620d5c03118b20d441a789e50c2e0b84b0c418b86562b0a08fc1ab023e06c40c582d518bd062e45b811f036e323c653829b14e22174685808d269a04cc0c58c8a94e3047c45b81b7194e19f48268c8e836f06c416a811e836322dc0d5811f05c6257414781b7190a33746538671036106de08f82e312ba0a3c33e8a71036e323c9878001254d06de2d881b726ba047a0dbd42b14e106c60db906101421f3c685881d10ba0bbc0d88496836f1f543ed8f651a16207442d808d05de06dc24b4a71823e19f40d58c6918be27dc0508f6510b641324fbcc5f02fe27da537c3ad033522de51988b680d301a4030801c916f06ac08f8321063e4fbc30b828d059e22dc63a8ce313cf1a0c81348b7823e279c20782e3069e0d1421e81ab091e29bc05e88b694df047c4f3840f13f20b8c1a78345087a18fc0d5811f05c6123c338896f0182017c5c84a618642185c18f828d069e0d441704a35851e27e24f3c9e714670ad44fcc321063e4cfa4f3ccd5023e06ac634829712264eac04649cd855e25724afc09708da42ea0d5c11f05c6257c0d549cb826a51e24afc2b312bb0d441a78321063e0b84142495980461a0c12f9412916f0c7c18e895312be0e8c4b941ab8d56047c0d582e3069e0d44190831f12ba0b84142828f055e))))) (q (q (q (ReplayFast.packedGroup 6 0x52e4961922ca6b717a48fd5171807a45c29acc035056e049c9a8caf302d602fa7bfc0251efd425623b90948ec31d243b052218ed648828d1c4892345464e24291928d5700dc3554dfd88fe37f2991c0272a2910961538424a5af0a94b02528f816a5852942c5bb251d466605591988357028c0d549138292244a66dc47919b5494e24594eea4a31a1c9e351ef83ea57aa077c0ef24a134860278d208f6305043d84f0b80463c2a8f6c01324a53cce23992849e5b1c2c23a4f1182ba512227fc0c7028213fa02bc03d0046015a028c7e3249e014276bc237237e08ea72dd1ef22e5380607e923a9b3716a49a840df9cb6037c8f18f109a233dccaf4902b0ff1037e06f807d1a223b5c8f680ad0166380472d8d9b00423cb485887f90f7a1eec68595e925b63cca8f6ced701be01f48f68d9b2446343c700524d9ee64f6a8f6c0df00fa3bee7018461283e25f2689c103285134468f68e011a22366c01080df00fa02d423b8ed10ff2122c2df84b70cba1a2c04a93db0dd63df4b54884b04a63bec3d980372bb6181a688c0df00fa344c688803108c2380c72c85290ff20d5c1aa8fa109ca29e28f6c0df1a1e01f2857c5a5215d3a7e685885d269d2d8636984d28723008c2d280ff25ad037e06f8e01006a0e447998b611dae440c88c8d9b1e22396c01e8e9f1fbf1eec8824e9fa20647b46cd4b618b62124c74f8b611b353a7e42f87bf26e92d8672d885b1eca16c41c88f3301be380401a8c551d3e4a240528b611e210e462d2849326b2216a06fc0df249a0e4206fd3bb01be342c1c8cfdf1cb5037e991935b1b3600c4099963f004e22bc23f8519051e063c72d91a10ff216ec66a81931fe6154c92895330b1a132c1c887911fbe07a40f387e1015e01b407b80df12794d6e01e91050f764d667b991131cb54c8e09e8e9ea51f144c9914b6180822d82804c599201149ce2c9943aa33316fc5574efd8b7a1fe272cc47701623bf23fcc7f900fa19a43fc807d221239628aac67104ae12542f3967e916322c442d92e299bb05fc66e88b4a19700040048f0f829a424a77cc2b70c993b56343872f2a4e464a74ec48702d6414a6ffc611251e3dc26ccc6b30bed24be14a82148ff33a746ff892f014e366472c87f923de3a746ff892f014e36643fc825f01563b52497ce9d1bfe45549399155051e1fe44978e030bc23c3c72c492f8ff2366474e8dff05c624bc86587f904be3a746ff892d0bce3be2497c7f91b32097c8aa82e321c2507c4974ef99ea63be28cac4b90c762bd28aace9d15e637fa856c2af28153b568568ed4a0c3105c04a4e9d9d3a366401092430ff13cde30893589d3b39642308477201617843fc8e9d1e6e3cc614d8f0f9ee22f2e16a8bcb11253a7672c87f91492444477c493388e219123fccf0f1d3a02b46ff87f91e6224cc76a80b322a93a7674e8f3712663b543fc8f31237637fc8ca87f91e6224cc76a8e9d1e6e46ec6ff815123e23be48cc8e589d3b3a7477c93e91bfe24cc76a87f91e6241848cac46122ab4f3c6cc50618ff224cc7988ed50b523a7477c90d9283e197c5e68bbd0d16173a74ed15b1bfe0a8401487f91e6224cc76a8151011e1f1c7b991131cb124ce4998dff1a1f00d47c04d0d8d661a7c26949338ff23cc472c91d71b3224cc05a87f91e6211dc230900b29d6572c79b8743012a507c5e8c71917a124ce72c80b50ff23cc423491d71b32118480595cb012a51f4a0f87f28ff31fe476a90611b32440c6ff802722aa3a7472c8d0d1e1e3e1c49987d49a1b1fe476a90611b3202c4230803108f2402c6878d0d2b9614a404a947d06aa3e843f950618ff23b548ca80b51e1e39648aa8e9d004602ac6ff893320c1465601187f91daa455474e90fd1bfe04f48ca93daa4e70adc79b47f9a2aa3a7472c817f01fa04d43fc81bb018e11e462a80410faa1f5c6858fe90fc2211c939932d01b6403c6cc802b1bfe11848058ef9281617842f993e9051e3cdc7b88f0e8ff305fc3fc8f6525194cfe2a493c2a4b31bac4775155a67e3b548aa92791b31455628c9155264a11e46878d0d0062380c2309258a2ab11c472c91551b32380c230941f23c625f40598f0ea2ab444c42687dd0f8a01047c788bd1ed23be48aa8f0ea69b029ca0453498c721b3299fce59267e02c405a80ab1b323c3c6ff9341804203fc16a8ff6a67f39640b0851908f217142ab8713031e343c6868fa51bfe009c99f8d990062380c23085e10972197431c8f370c22189c44e905526824f5c7875341a62a14a299fc027009a03fc969817d1933079464c81e8a1730ab485c4b95ad2e0a8c14b8f2692831d846158b948c47250c4a3862312814ce63758bd4a66f056c9cc53278052022a984c4d90cee2fd297ad11325e3451495dc65f0c22195a95ac4ed17794a86204875493f7004c00b8078927b27ec49e529b8032005403c523d82ae599291cc29305363c1a91bc401051530ae6148fa9175330a461547618ec23ea461492368ec31d9c3b78761175130ae3bd8c2a98531e043b58c28a46f1d9c3af8ba498531ddc61452218ebe1da45ce4fd3868e109c2008fd2a43f51347bd521985ee4c9a8d2c59d287d3d7e0c4917b1ebe4a32768c03d299e531a43bd1a502a23b4443b800120aa4b6290bc2b31cb906b609e81aca013563c2494f8ba0123e2ca7952058d2a) (ReplayFast.packedGroup 6 0x6b46f78af51a2201f40d385b101fa02fc038806f13a6286c3008d029fbf1c4cae34d11835a37bc05580a71d8a44dc7f787f8835b021c688847f035a00c40588e0308c211447628e49099613442678027029203f47ef87f90ff7061491d87fb23493f7e23f8cf119de144c24593d508e934466c4932d1c9200ec6888fdea65b021c0d6cdef00fa06b405e52d19c9249ae8d087f8835b123c04380bb004e11fc72491a100821fe428985bb24d6037c0d68e8d02c2064c66a8ff320ea03bc38485870b1a41143c892d100de524a968c03108fe33c4677900b08a2133ca6c91271dd106b696881aca5c30594093526ba4d649cea5d8f0ca4d74f04240848f026604f474692df0a32464c04a94dd0b5e19fc37586951815494e0418f65105202742829356a47f040ca6391b189b2212443592729a2702542df8ec50dd6344a43ec87d149637ba43ec47b0062380c23085ef283e1144265887d0d0a025437787f290fb12d443e848b1e1a1fe443b8ec52b820254a3e9678a26f16dc2459095221349e46c450dba2421cfa84dc7bb21b53fbe7688d8890fb494c3fc84610972170c2e280951d8a39240c285792b7621f27d8c28f0c5d3ea60558afe9f174a2c72446c58dde3e7c36286449f074b6c0a8909a9e4f090400e495f855e257a385c70b0ea53c9626c859b09f53c8609981269e37090c1704ef3806e07d489482a52b3611b430c8ecfa24e0ec435c86d70475204640882da8433171c39785548427185c14440058432001410947118e22462a74bce971dda097c6c04e9784ae096c6c64e538b3a14340c0954f1f1621ec004957a9bf31a747d845258d661ab42924d9386e61bd2680c68b0c6533feb06889899fb4c7c1894b0396062c1c3018c16960718142ff8b02955f3ef400e80f509c9269e34586f68c6716f4557444fa52248fa1b1d29125c107c63198474830f113c0c384611e3619a48848e52830f113c0c38f2108fe00c48058451099e07c479284df09b208a6a0f8bb483e308a42278e591e36061c790847f20161a549354187934e3a5c0c38df9089e07c42938031045233f478d8e5908c2380c8748f250da6141cb4b8593267a134c1b1886d0986130442a812b02fa53c267ec1872361269e0c38df90a16269c78d85a526c1269e22781f1045239647928cfd26764cf20c3c44f0452394c4d38f1b03563a5c8818f21090600c40518097034e01040c38ef2934f113c11481ab1d2e440c7908e591e4a3d7c729449195024cf2227d4cb1b2508a689b84911e4208a46fc844f1d9e269c6fe92231b25269e7928ecf045237e40a48e5301fa010491d4491899a3b3c1148df909223c6c80785ab1fdd12462938ecf045237e40a484911b2603ec7d448ad82fa5902248c477045237e4767803108c2380c67f8450845312442278fa515e600d476780fd134e364c0868d01115a3e0c74b8163056e02547908f270e8608a27c1cecf089e00d424889a71b2634044568fa515e6045c1598174915b4a249298e971e4a16744564d01934e364c76780fd089e1a3cb518d00934f12442278fa5090611849e189a7089e2bcc2488e030c761a3a4d3c4b9096a15247c14491889e3b3c78d86950cd2124479085ab0ba603f42668a1f177e2f9c086807315de112457e8c0b0c06269a935c6692a99124678d8ecf006a113c9448e97018e3e940b780950cd22bcc2488ef3855e3bca854d0a926c546c6a5d8df8889f113c89bcf1b1ca63b3c849c5b10cd2340e88992b30935113e767844f1a0649e46c94b95829a424c266932d1d2e03ec0119225172a1ef43f080e2a127008caec8870972b49ac792851f0b5214ec91287bb0f823d94828913721d605f41d78b950255106e1f7841a9a0711dc01884611c06029c2288df919ff1b4c790932f0f9a3e4482887cb0fc6009c265814d19fe340c84980fd0b52134c06180c701c614ec0dd81bd0d663a5c0be83af0a460e2404a444f88ee3b3c22793911bf2009c0a493971b2600c423091b122f6394c3f18f250ffa06148d25397a4f23b3a9c8cecf014e394c6c9803b21b61eec76895e91e4946c623b846108a2394c07e84cb01b6002491d8f2522f716dc7eec48b0961113e23b8ecf19fe340c32e84a7095a12bc8bd8af521b2380c2278df91de6364c26784d1029203ec08689c10a8a11d430792011fba3c9a8bdc4af095a129c32e847719fe340c8bd90e9278600c401b8df91b263bcc07d91b127a63c9a8d8c6111fb945ee67f8d03099e13449ad868e9fbb009c0a482a1272e522480a8095113e1f2c38985e10fc656bc2278e97099648ba7b7c0c7027e036a680caff1de533f606388411ca52e560b180948f5b031c7ee442181fa48ba1e0c6172a2d0efe00d813086c7149c099803121d2394c26588771d9e4cf44368f6123a63a5c0af809506c60a745248ef286c73c845ca809483e305040a681571d2e3b3c0d58df8830f3b3c7d28af3026605a41478095030e1c8415b8f26830f120c016850b1a0233f4857832b018e00ac042887510da21c440588351ec21eb43f183bf078245ec0f890ab07e60d8c21081871edd3ea696d8b578f961efc3f18f0a88474db4462441f881246c21a0c4230682107a1d3c3b7074e2d5a5aec39907660eac5ae4c298ec23ea46148ba69bc7378c06f538581be029c0598de39bc624f46f753758082)) (q (ReplayFast.packedGroup 6 0x1f260fb86b887fb0ff449442218266560419b907512321f24412809b044200721fec13315460ff45ca810b03b62394094812d0036416a472c1332b020cdc412803312bd0fd609983f511c930660aa8e5697671bac757499989e626d248cc46908d6162a2b8c571133224942b289189333159c2b4899895470dac5514b9586d60fec551caa32b311f261b587c896570dac5754a4d949a1dcc3af8a9e96070dac088836b06761b54a11833695d7077c0874ab583e608da551c69b067520964128aa302ae59ca551c825189d1e7e3cf8aec954311b4b194571934a264c2b8891a94ab0a948334a518dbe1b843d14a4d953a2a843b38aa294375b1c3cd49d38dc20ffcacc49cb979e17fc5e649c380de3d42494c36b021d20d60bd95a502e120960aa813f104920ce4c0860312511f2619d86a101a1042e08583368f372c0c7a78c1887eb14c42978986877b2f1c3008ae682170dac1fc83bd087a07d4152810a877b07440ed81df06fa528420683252b023f3c1fa879b051e0ac415287c908ee20d41de81ad01be01f433e9596877b05541de8833011920d64e588351c1e0564295c8e5121214ac4824835938638146f9867d092a218c40e883505de0ef40ac82d51b7d272e0d680df00fa19f424a8863103a310417749c38e42239648789910a5a268a3e4c36b06761a6c34e86a129420c741d8479b87f20dac19d869d0d364c6c36a81f5063a2d64088464394a229542958a4c82170dac19d810b0daa4caa122c2451e4d0dc601184cd2b2906b63218d89035a274a0f2c719156906b63218d890f923b140d680230f3601f4724803b01fe0e4488292d31e1a1ef40be85bb1a1643f46f79323227e3a340998cd503ca07a41b88fb68f37392424587c91d8a16fc3218d8901fe008c4728f0d099a1e6a472c6431b12144c898887da7c21eea3cdc6431b1203fc01187c91d8a06b48eb8def006a3e9478881331d1a031c06d924d0fbd190e43e87c91d8a190c72c807c8c87270c32e87c91d8a21f44728def035a125442e8d0b1396190c786802726460224746813308fe064c66a90751fe607a407783f90e121e6c3aa858c8c87239432149cb91ca37bc3e48ec5139621f24e1c7c91d8a21f40d689c32bca01f4334897e9387270c230807c939716ec93949c397ee392243ece4910fa11844e5487d835a270c50d87f9006201e402491a110fa01f250dc9cb0ff2270c4728def01021f2476281ad08c21724ae080110cba1a1407580df1a0a184426c884510962eccabc88952b41270e3fc87c91d8a06b46788cef138600bc13292d100fa118450d934b2aa239240c88e8d0a1a21f4ae08685296a037a50dd2d100fa11844e182651c92286c43e4ab58dd62f6a43ec09510fa037c33985fd0d1e2f3250dd2d100fa392423089c304ca1fe43e48ec5035a1724ae0868501be17f4502d4b5177a158c55a49fd89b217f40758bb4939701f4b4687f89387270c968807c9387118447289c304860904724887d059a11dc6938286938711844e187c91d8a06b41398109006201da4e1ce4900ca011c3fc88e509ca468426c807d10fa0b346f18b2a91cb39243e48ec522063c340d58e8d0a1606b47d281331ebe1fe472c807d215e21ee88d886c8f9321ec6f787c9038601f23e4c7c91f161fe23e4c7c91e1a06b46fe910890f71f2478681ad1f4a059474688e5226e1fe40c0850d1caa1fb443d94f291cb1f2478681ad1f4a0594746807d0b6239240bf93b513951f263e4807d13fa11844fe89c30f9201f40d381ad1b1216a4081810d099a23a447285bd29ba496404a49fd8f9201f44fe87f9091639240d68a0508f64f2c43e84b31a263622502c0df13fa1fe43e4807d091606b450284b30b7a025438c8527286128163e4847700f927f67248597830a165c2838a6c90fb06b443e49c38ff21f2403e923f08c2362243bc5bd0d1d1f26a718e488c8752ec6f741ad9c92529432187c91d8a02c403e81ad269e3c323e4c9fd1bde06b47868e490c8600c40d380bd08c243a426588770ff21f2452480df0916380c2f0847702a233c4677817b265e1f3c80381f524ee580c8938095098616a407e85bd003a016c4e149fd835a3c3432180a7258201f23e4cee9034e39243218031035a3c346788cef010e054401480bd25b2380c23084770f9e1f342f090e9200e3e4426588770ff2122c3e493cb252205ec04a94dd08ea1bac318866715351f262458643035a3c3406f9385250e02542de84b10c22459a321cd891c9200ec3218def035a1f2478646439c9227f403e86431b1127f672480ab1d8a286c9e184cb1b1206b478681030b524a2c57587f91d1a122c28f89fd1dd2009485887bb0f824f8443585bd0a06043408a8095232256c43b98a0493fb286c57a81ad1e1a02ac76285a91b12040c72493c30da647c406f810d09a627f4ad880cf0b7a19cc5ca4a1b9b1206b47868e490076286c03e80ab094212ac762923f02061fe45758e8d0a3e4f8484d4a1b9b123924321c1ad07223c320d6c1ad1b12190c4e9ced10ff106b632187f91a2201f40d68def01463b149ba8e488c87190c2dd8a1a8c8706b46f78d1100fa274c3218a1b9d8a344403e90931c91190e243910302d6362472e8ff3007a190c95b80de93a706b46f78d1100fa392402089d31d8a440c0b58d89256e09bc06f49d39c92) (q (ReplayFast.packedGroup 6 0x197436081291f760d441a782e1089e1ac4351834518b20b5434287550de2316c5a984a9095a25244a68769129d04a62b8865d02521af43608427185a18443148893113a3d9482a8f850002022a360c25f28ad1af661983d318be52a481d41298ae2113c4e6865d02521af436085e7271e14c2360c61d0d461ad42fb8129125a12b457a46bd98665a9464946438d6a1a8c312c5f71c0515c61a2835104e615c4311c22b12b915c6227834506a2380c13c453185aa487a297c6b70d46134a295c41105dd131e30892af2a91116e308804e889f29843484445a20608c219bc6a30d6e11849e1833709a510b62f08e02884f17842f3838318890f4e2f085e719260e0e01b910c866f4f1484a8461267d08c635186b709a64ee2112c1691f4904a612f82571889046601092a6821700ec3de884510ba44c44f5845a80d717bc2274063a7ee2cac035810b07a60f0c1ea836b1252076c0e38427086a3f0ca488231023208940318128844b15541189491089201e208cc06b06d624a47e182312922076c36a810b063a04641c18449043b012403c4119821601ac2228b2b1252076c21a836b1f8608941189491084e071c1e983c307aa08740948119085904a618e807913f60124421812913a60cda08cc0630a56245c4c7898712c2046400e84ed1766131c4c2452b8a56268400e8963123613a408c8993098e2eca295c4e709e6265c00e8a71098f131c83a8f4c887f29fc51e860514f90fce550948c812739ec0498dcf026a3762035d3f702160f440358a030dae0fcc1b5831d0442043c1c1c4271ec6099635484d2844300bc13241f39f0e3d943ef406b86d601ac0874093829a3f22035c43f02160f4c1ea81df043a042c218843f044201ac1f981f307a20f4c1e18383012637cc801852a8707042c21f806b07a224e2049c0930a5e0262110c36b04420e0a21fc1db12510906013824087072cac222810b07a210fc08583d307aa08741c1452f802a50e21c1c44500d60fcc0f9810b07a60f544bc890313060e0c0e3852f0c4a190c4d4452f87e607cc0a48ee487070f441e983c3072a0e0c312852f025a04a423993308a5f021c29643839352259448e87750d7a1bf41c1936d0e4914b68738eac888b1b2c085836b088901ae085836b00d61b2c222c52d0de101ae035810b07a20f4c1ea836b0a5e2bac222452f80d614bc2b889c307e607cc08583d107aa1b0478f843f03be174c254862280d74fdc2978b2b0a62270c1f981f302160f441e9807300d6024c3608f1f1be60a848128eec8d830dac0858431021d190e27989888a63270c08583d307aa0872126d20303f20934142452f86d61b0408844458c8614bc2228b408a5f14c42978b348d83042c4948427038e077c2b889c307a20f4c1e183d500e601ac36091eb156a04a44e983372b311b0608583d1125250140ef89c307e607cc1e983d5087e087429546bb8eea1d8c5a8452ba47214aa2b8c10b06d614b621a810e8a57383c14a8de6888b14b459c443f927e2514279893a87eb00b49b543f396560fca0fdc1fb00390fce08583d307aa155450183d307aa0f0c1f9855708da42e21f9c473217109961328ab4866f56341f941f3863a0dac08583d507860f4c1e881f313a60fd4087951303be076c0e384271ec610d4096833707e50fd60f989d302160f541e8951307a60f0c91381df03b6071c2138435025a0cdcacc83f38dbe1b942b88cc71a5a10fc1f941f382160f541e881f30c8e0f0c17d821283e70dac0f9822183b6043a10ec3f50a5507ce9fb822102160f4410e8a0303e600bc11b443f887e111408c89090eea243a222c96b0eea258a21fc91b0eea248a1f9c90d12d20464490421d82160f541e8864706d60d541e9821d0f3e043c9ee83552a1a191c0e3843527fa11ec32684730c2a1d542c583f301d6241c1fa8e6723c63c72211c5a70b2638521fec48108ad0cdea8689192a22162a120c157265e3cac071422182160f44121824107860a1210ec1df0f421112085c10b07fa0884121821d066d08867e7822087e71574075857084430dac683822107e60dac58183fd06aa10f40ed810b12d20dac58183fd06aa10f40ed81df021613cc4b143f384420dac58183fd06aa10f40ef8a41087e1d740e384230a621b041d486fd0e4a22ec416833b0daa0e0c1f984f3154e180c55d43f396060dac1fe8355087a071c0ed892087070fcc1c1442386d62c0c1fe8355087a076c0ef89a304422c0c1b583fd06aa10f40ed899884430dac58183fd06aa10f40ed94a113220dac58183fd06aa10f40e881df294215540ed898714820dac58183fd06aa10fc3ae843d038e042ca50852f04422adc5c483f302320ea437e88c51062230419d86bb0e490886520852f06d62c0c1fe8355087e1d7421e81c703be0d7408594a1063a1af421186030c0a2a4c1d481ad04ae097c77b8d97108600bc19d86a10daa28345f5879304412a4ea50836b2b062e1a392c3a90e49108e5528adf07e604641d486fd08461c92520d43316060ff41b58355087a076c0e881df294210b62168908920b2a645208603152510b6551890487fb0ff458194a1085a110c0ef81db03a2241457693a8954713cc486421d843a089c142442d863a2a8c1ac842d12512e5600d828c939714642a8495f93962f1a1fec36b15d60ff2472c4692d89) (ReplayFast.packedGroup 6 0xdc2094c35106a6012c0949016835f136460041298d6a0d442fd86a3068a1bd404b803704ee06c45904119823204a463c81af036e0d4c230835117d106de23081b186a20d1401b844d04ee0bea0d7c119025231e423b809706a20d3c1a2835318be06c48bd8c81035e02cc05a8c2d18d2068ca7089f707ce1f5463387ed0a1a44ea0d7c1190252025c63c8477036245ec64086b506a20d3c35b8353097213842fd85c518d2068c4fb81ae836304640948c7908ee025c18f8323036205f44fb8c69016a5104af98131271506c608c812918f211dc2978451006230b463f8097036212d425c848b0b225a6c64041b1823204a463c84770a5e11440188c7f016a31a44fb8c5f185a11dc94687d920a200ec04b814d01f63dac94185911fba32020d7c4d9157104a60d7848306a20d4c92f804a82330464018804f0cc6111208cc119009e187408f86b50d4604a488785f7046104a608c804f0c3a025c35a86a306a20d141a98c6b202e012c2fd85f70cea179c5e48065036d046680b835106a6266c025411381523b6202ec05d022633841a88345063a09e4825812919e6013c0898ce1068a0d4402e82790f3e0a3c33a8c49023231ba02ec12919e6013c0898ce1012e19d4b4a81b10bc201741c141b185fe044c670802f06420c740d8821b051e08ca17fc12908b633ca10dc12919e64ac402741b1822633840948cf3009e19d431181b080bb0174032897e836300bc04b8321063a0c8c11d8bc900ca086a094c11319c204a4355834506a209e43cf828f19f6109c62482af18de184432f92aa8253044c67080970d6a1a8c1a883451c0611844ae822b0631044e0898351069e0c8418f832302521f5442e81b1192a0b84020928d05fe05f4668828d08e604c465b818919f239649718cf28363298467d41299fd2342c089895d051e025c1a8834f06420c7c18e82e103620a3467d8471264e31bc1598cef02520cdc67986632b8e255c1d18966866f0cdc0894129814e028c09442ff863e0c8c916809d18aa32dc0be905919f109c63b08c2b1759046e23c917a82270d440ff834504e21ad435186b706a6046c17f85f70c3a013c67983ad1f42112437a84e31426044c2278186822731241a283530b9216f4668811319f2040c26c89d0875b0d441a28271012e0eb47dd8b20875b1a8c9b943198bf61bd459042ff86a207fc1a2827105f7025c35a86a306a20d1437a85fb0f3506de37a879a8253047c6794097825206dc04b4129812e0a3c35a86b10d460d3c1a2832106a60c7c18e83190d121a2c7dd87550de2189409481ff0bee0eb46428c870c860bfc142828b18d20bdc17d847108e64c4c1f084a90e7a29bc2b843ad812e0c64344812908961a8c35a81ff0bee0d1434586f1069e1ac43aa8fbb051e0c8418f82a11a5e0a1417b82fb262612a486489ac8253112c18c8689012e0a3c190831f075a04a467543ad86321a2c34486b10d461c941d6873c88970c641a286a30d161bc47dd8689012e0a3c35a8307095a1e7c2fb9312875b025c14783190d121a2c392844b05fe0d1435186f1069e1ac43aa832106a60c7c18e83ad050a0bdc17d879f07be324c0cd8ced199a32cc2a6817f21922492392c097051e0c8418f81290e491e7e190831d006e08ca392c625012e0a3c190831f063a190c1f082fb0509189618c8097051e3cba18cc9e5012e0a3c190831f0632189469080970e4a1e7c0d48c6a8f3f025c690831f051e0c841508285059e4bd462f472599ca0a8463c46438c860a841518ce28d7b02a4579464398d60a7c63a42ff88620bfa312c097051e0c8418f812888971ac435186890d161cfa17fc6b10d460c7c18e83e107be05b439e4129806e20b204bc1290d6a1a8c22580970d120bfc4aa862485ff04a404b879f08961a24321409785fe04a435e8c79055204a422582ff0d7a31e4052802d06420c7ca1c80968d7b0bfc22581290d7a266c67246bd8252279469086110cba4aa2225c2ff02521974392844b18f21af467289e51a4218449544831917240ea35ec2ff0e4a112c63c8c510252197418f831d054a298c4f291ef05ee348430786bd0469112e225803702520c8418f879f105b589417b82848f3f0a94094444b86a204a41a282770d121a8c35a85f70d161bc47dd879326260d1435b83530952112c271811106fd1e4e1a8835317d11c9609482a902520c8418f831995e60bf414242ff8632013c08f81290cba06a417f85e1255e571217fc72518d600dc1c182ff2a591c968878230863304a40d4811f0252457432e8319185a513c62f444586a20d4c02581af11fe30b218cc04f02520c6422281a918be179c8898fe32b8911160d4899b18d50c660948319009e187408f86b50d4617dc22246bd8bc24aaa2d1c021248515c61a8834f068a0d4c18f83230262162c6338c8103021d2c2d18abe889f1bac58444278bc20d441a285e719c2380c13c83828253113c32e8351069e0c8418f832305c204a464a8a6119f618442138c49007615c4637903b0f9e1f1c44a8f65013a05f4146847108e604c465b926f273a334467c85bf0b161d2432a457186a20d4c02581ae884f04a45308cfb0c223254227865d1c06178431483d3a236224a094d1e3025215c41a8834f05c206c465383d32d2a00e48838f7082530d441a782e10252109c0d88ca6884f)))) (q (q (ReplayFast.packedGroup 6 0x29e23ccc0b10b8a261439d872f0f32025437591e30cce06b434494fb1816166c3fc49858b8a11e4058960108de41aa322c149027a051c2e294cb026630ecb2d8c3f1ace1ceca8496012b3e359423784730a2e19143428d6929ba1d4c2cd94248c8b11e498591d90c89260e0aa813d0292051ca658e1f0266351471380b10e765804237906c92d759ac9ed49698c2e0ad4a464965a0e654ba4b1c2b10e4925866ce951292ab02d447189792b9651040758aef12ee13b44c045018dd6166c280494f8e7651824a6c4cb0a05251628a851724fe19124a0c7131e6d24fe84687ca92770a4c360493981ca0442496cc13182a1ddc5cf49298be23ab2320c34b068e068a31ac6350c8211d21f9c73b07e51fae15781f50fd6408a492d41f183d0dbe1b3836f0471248e23286269243141c38c9214923b058c15f8e5c92370d541a382789227143c8a6409b890e026a484c513293d213e827884f25d614da358c2c320210e469308d7d12263bdc358807d072238f2478c0fd0a051ac64898ef7099a242475c814d123635f447886b10ff123c6484891b021a46ec06f8913015a3ae407e8ef71a0202543a1871911e1246e8dd80df015a2bcc1478e031c7a178448bc04106a524264898ef71212133423e80ad122e35f488091691c7a04cc742850b018e14d44368f611cb221043fc4909815a164c484491792263bdc26680ad006a3e9478881331d0a142c0d887e310e214d499e89098b4e2422489c913221e3ae2489ce3d122602946be82a9122d244e71e910f1d72246c742940902ca4a246be8013003e03ec489491ba21e3ae4243891b24be35f248dd2751c79245e07d802324ea3a140b2946b0026244e3a3817d25a5243694d964f0021242604a8d010ff1241e26594cc8e830aac3a08f8c92070a540d648ff852a095431148c58c26458a460c88f0c9522ee94692c325c522e65418a6901ae2712328c2430ca209e219ac037224e0cd244ed39d031214348ab4205840a03821b8d08b21460dc242cc3c907962a82170c29b05c220b68f18e368e6b186c1c590b885c30b8414985f30e692086245851b08e91cd68f18e2a880f12a425689a085c30a3c14982970e6a185c4168ebd05c2193423d94bb1d750b861478293052e1cd44168ebd1042185c38987311d860b849f98859028d0b864168293051e0a5c39a88211d7a1cc476189f9199e1cdc389861705c621640a383890516006c0fe81f90a46101c170485982ae009c28585a7233920b61478293052e1cd441085f18be21c92410c6171da63ae4410864d08f652f2410c2e319ae185c0fa888f0c2e3ee49f7840103ea27e401b8b5b04760da41218b5904f11cd624286170c9a58c439a8eb9006e07d45ad87eba34e08ea3ecc4c123ed1e7e39886948e4b185c24093ef03ea17cc01b93168d8319ac36046cb899e4d6a0a3c1471cea478c70c46b1a98e2a048b546ab908a1172328c34705c1190e59790e115d1189616782b728a1188e332945682ef02942a54147828e39e497d81768ae35294971420181ca043a0bbd1131c31051e0a38e7f02ee39cc1008d0f1b8e0a842308d5900524744914454b95e626ec7d243538c22197cb504201828e39fc1008d590c22380c2f081771ce60d4c6e382a11c32010405996650cbe39ec3148cdb1126530473e435384023de46ac420182ee39cc0a396a51cfd05de70c8177054a051c73f865f27d2371c0408cb1195e010401b96c9040239dc0fa8d1525ea4af416785051de60d4c6ac802121e63df473d813304a6133cafc906286a711847b694751085080623b93e91b8e051c73f839505462d143458e810e362d243a1870721b505de152814727d2371c01b848b033a386473e84711cfe197cb648177093e128c50241779cfa18440408ac123de44a48d782cf1845051e1008d59028e29247394147840235646fd80b30a96122c34484611c0600c425c941f21d20aac6e38e7d2a0a0d4c2a38e810e6239dc0a38177053a294a2a5c54b1ab2080610086228a9715c423094ea840308045248d58840338649f48dc700420af434482010fae1efc8b982530a95188eb548e728ae302cc6ac80ad1b8e00843448f7d2d52094c73982bd0a97490401b85f306da286a065c0cb2cb10c5e18b83ef1042116a1e3c3f90f3a0f1c220453f8a9614fa297c3ff21a91386203917888b71b0c1d7832e889f1b24a73444d86b609e2225c6cb23cd03d607a937c80c703940314445879e4a52213c74121dd0f9e3858fd10c950eb690984870be646dc309854f29bd0e0e265916486a71d74333874b2d590cde26c84650b320cdc43f85730ca212649598458866f136442484588643166cb59431f8e26467218cc0c70fd50bfe30888588253017409481a985fe06a44f28d2083531a8c1a286f5012e1ad41a8861d035217ec18c8b190f3617dc15c895483530bfc0d4807d02320bfc0d480270546055404787c71ee6444c64e4319812e1ad43518b2112be09ac2fb42ff8062046404b84770166380c23084b521d211c4245901700721ac41a7875b012e02cc25c86b50d460d1435b83530dea134c2e285c30a92151c087801104d617dca90844105fe250465542ff9226025c4868a4d19be380469542fb8b7a12c213bc50b26c108c62df94b6835306a408c421b83aa2e920dbc021164e1f2c3f181b1818e) (q (ReplayFast.packedGroup 6 0x7ee23f8c3f1876145428b83b112da356a045c42d011604f40fd815500fa14b40a4814702660e1475484350e66171c24b83e30f4a0db415a83e887c7464c28b9509271a10d439985c725de46bc0f383e3164a0b1c501455b83ce3fd437a44979d1e3a9c33b84350e66171c34886110f560db41f492a9055a3a1a1c2c42d011604f40fd8e8f02aa01f42968149028e009c09983852a123a9c9eb87cf200e11fc4a08ff2870b022c09e842d1d4a125cadb41fb82aa10b4045807d0a5a052409e81471c4204cc0fd8ea5070a3aa424bc4d92056212443586eb1e4a0354280438588621ccc4c341fb806211fc21880af198232fc28985bb1fe6154c0f681e901ce133c084819728be034442181fb1ec5022e0aa813d0292051c296855b015e022c24b8cbd191a0e148184497829204f40a3855b015e022c0998155004e14b417181290d2e19fc4c4842d092e10c439c903103c6151c377817d0cf21bac75a88bb1c5119e64c780d511dd125e05780df012a125c33c90fb254e2a441508e84811704cc0aa813d004e05240a3852d0ab61a5c33f8989015e10b4379808b012a125c2d781df290d022e33f8155027a05240a3852d0ab604cc34b89890de602bc218808b0dc2332c64685af17ca0e162dd91a1198d022e2ad8149027a051c21882e30252022c33f81550a5a04cc34b89890de6041c0578f6311a20e142968149027a051c013804113223ad42d791a10dd6590c75849918cea4a9c987828f2bad0e16713896d25ae386a045c13302aa04f40138149028e14b42ad86970cfe26242168429092e052409e8147085a156c09981550a5a1a5c013867f13121ce408480af070a022c685885d13220cf415384291fa60f7c18884030cba522c0f44991815e26421c2c429015e0a3c1c2899184d61a34adc4385867a0e141ef449781be025433c85af092e2174685808b260e0a3c742868d2801262605785c70e6610ec0f480df02fa22ec70f467f8266055409e8149028e14b42ad89890cfe261e05785c703d21554b36847f09a23fcc074840b199119fe099813d0292051c296867f1c5211fc7f991a11d6519fe0998155027a05240a3852d0ab61a5c21689870cfd26262188e1f08fe3fcc935498792aa14b233fc0af0d1a19fc88a46978d2e1ceca848b1708620b041f48b250d0e46bc1b680af0e4a5a3475947258dd626e44da876512e11a5e5fb8e1e8ab719142ad852d085a052409e8147004e055434b847f0e4a261406f47258a5a052409e81470b8e009c09987331212155c39293ab01151c9628b84350e66171c14783e9164a0db41c2875b0f491a5e34b8725130a389a392c0310f321c944c28eb50d061bac2d78c0a930b19f448a47999f3e53749d347258b2216ec3cc872492ab53747cf93a08f334f5c7f6935c8e4b468475846458ab614b42168149027a051c01381551d2a06b470e8675254e25b41478e83224207d4a3a86f50c8a061c34b85af0dd6302c2dd91a11d25191689081f528ea1bd42e38733086a1a443d5455b827a009c0aa855b1d1a1a0c953828f05261c94742455b826604f40a48147085a14b40138645056a1cec2ad95130c8e464c34a455baa12187402789290116342c42e87990ab6331a3ccc73b0c3a013c3cc49298be61cec1498cb50f33258430b9193240919160a4813d028e14b4a84873b026610b430e804f090a009c65c8e930b323fc414789610ab2464c30992048a5b04cc09e81570292051c04388252996358c2168ea30c8a009c3cc852d1d2224a475691f109023a2480589e70526095c2f082cf1eb207bc15a945092533a4448ad0f927ad14b60ab94cb027a358c0998149028e021c412842d1d4600c43228cc5198614a448a852d12da3a240fa8d14922b330c66280310a5247c41608fd314ed1e6634186750cfe3a447568eaf015e10c492882c10e625a2cb1346458f323a4405786448f33009c34192a7051e0a4c14d89291d11191601384311c4619142c884931fe2216c1478f65251a3da40be82cf03c601cc18546459c4610c40f4817d251a3d9448a442da996052409e814702ae021c099842d104a358c05886451d2210c44aa81ed0212118405884b92b96269c5d98e590f3125560ab842d027a19147488149028e532c6b180b10b9216fc230947d17661e667558cc5198600c4294835709ca482a322c157085a04f40a481472996358c0588cc5198619142df8eab08c2380c01890e9022a343436986b9097e4722322c461016212e4322829b1d5a1a14a3e8bb313011916711920f115d10b63228149027a051ca658133085a596c23c802701021e647f996010a0a25546ae93d726be1f1a4aac5c5016a10c481881e901ce3fd4088479988f2171438987330e5635a430886612042357405a8431206207a40738111068e3fd43aa85130916435ca838584885b052409e8147016219142e281550f3225542168e1f1c4a40c426c8e0308c203ac114442d885a1e647128e1d1a0a0a6c93d884493074bc46824955826604f40a481470c8a02c42e281551c0611842f084b920f63cc4237960112aa253c0d64955827a05240a3879901621714230803121d2133c26f95cb28fa1edc07b8479029204f40a385c512a91e660588dfc8c8b052409e814702aa04cc4c186450f32037c05885c523c63a548188e031cb21184a0f8eb101d6) (ReplayFast.packedGroup 6 0x55f2263c4c7014a274697f8bf71a8d131e55d84c7091e02fc016946f13a12c26834860f0c5127465fb84c7091e02fc71789d11c6e0fac971885d1fd23dc42f085e7116638ac575c0712045274624780bf098e3244243802d036a0adc30b81272312507c58b44c79576131c24780bf16122bac5fb8e3713a25594a314b09805a2c8c0b1814716124d9442e904f1321131e2638abb97ee38b2263cabb131219c47198e2f098e38da581d25501c12aee4c48e2f25fa00048d48e2b16060cac55d4b179c562c0c12b8b2d00e22b32584d1e31c651c46388828a960738bc1488e2a95d726247194adf806a51ba529c5e704ae294a560c25722e92afe3f0880521552aee12b936525fa2174005963a957321c43f18002823b3ca408e4ab78c2e2302553c2a1053e3752552c96d1b692a8e15f936a9527203c71c4a8388c64f0a540c13f1139132628a84cf0991019e033931094ff10441784a71856e4ee426584891cba193409996bc94df056c8764a618fc20362529c62f000a0ebc178418b867e0a440c54a4d846e08d40fb86d70d710da636b836906790ce61ec8338848f091c7d049478fc6550a1dcd16f2015038e369903e81bb042c07f94f88007038c00180dc876b0ee41da89469217259c48583a112ad290683e90288497092c128801c940f009c50348a78a0e229a51ec2cf25e9286e70185e12cc5284ea56808e838b144c0e245999c06166411f4a0d88f2122c2db8475210e40d44cd4a078116023a502cfe9295527e61fb881093ef141c95e49eb88f226ec245899293cf12b43484455875e11524f2c4350f55240e14f890293a71c2485d49d1a0ba051a417d0231d7520b61a590a08e4716bc2d38efe88ab1b0c22a936f0e4510f60b18b2287d70a644164359869a0d6421e438187d620bc1c0444d869611324e6c1930b1526a620093ee8dfb090ca4e43818dfa0fac1ce8380934f00ac4d4498f88e64b924b2c2a3134d242630b898e876305b41d8480f8582203a1d6c5b9121106d60da83ac874f0ecc1d346e38ede25922f8c0270dc50b1e16385f09387121c67b49bb88f2435a11fc461047d0ffe1ff9588937300548e5431d863a2d624d6c027237126a614e8f5680bf017c84049a7804e57824d1c0272b51266e2368f329333121476a49658cba2ea248cc47f21ed23468ca8af28fdf19a4304478d854a448a371c2a32bcd04e601281388cff0a448c245d98312051a1e1c36707f20f0c220458785663d522bfc6d10e120f2c39f43d587aa3e522bec0ab207915ee1ec960888b7102c371445586c2116a204cfd9225d10160108ff687db00949694211801a0842191d1d30fde40aa035c48100d50a3602384e2838b00c4235851b20162d8422841a99b9a0504702419783522342083c1070b76074c0e483ed081211b42358469003651cc538828d0b1d041e08381090062065c234900b08a2102407784d1098603440b081932a663fcc2c68fbf0f1a10142eb867f2b1207a40368b20832f0c8c0838031032e402c228840909a2130c289932501a240d42ec816112c9065e00d846d038a065c48c828d880a0a320e2c46b08aa0714077858688ab120481b8323002e041c01880792aa203bc9a180d10d421acc26185f708a90fb62dd83ed081211a423580ef0b1d1026018900b08a21b4c89e43ed820e0c8c018801703ba01e42e086e10afe15f42bd955108121d5422a83ed1bf110262c3858f0b76170408a8754851b102414649979a1610b24c9c51309a2133c20c46af8d421aba4c8c50b028242ba1dfc61707120ad41df828a931f0e2415a9332931351947c34987930e26245a18767167d26263b6877f16a1261e5a58b4f0ed22cf24a0c6eb0b662f0231bc46d0c6e349a097cb95025d24a69e18af509961784ac88538922b199414d853105aa00047cd42c5858a3972477c1f5055a51d2379c7090e891a5e1a38349068a0d341a591c08cff1e3c371467984da00bc008929b06d608ca2cfc0472aa515de8fc85768b3334348b6454397ba2f142a184f31761150e5ee8bc509da2eec27c9507140d01a61ba80e500d20442091c12308061112113c227280d0f461b383d1087914b6289855689333cb43aa4497890217cc324442d80524e6a20cd27721050fb6240845087c7111c00e43858d0a1922183c40f029e520a11fc03121d107ee237846b0965079e1639698827b0a6c308901e8203302c60687771731022ea65813d085a022c6b08c3d1872596c2968149028e009c0aa813303ce121439d95091aca07ec171843105820fa45928ed515da58b44138d690b3e1d2ca81830705fa24b40ee86eb14622eac5888b55020203e41f6823f083107ee6b08d5d0d06009c0f3873b187e30ec953828f12522584a868f8c83cf35846b3867503ce24546ae41e79ac2359c33a843103f613441c285050a26145c2a1853d1aca166424c885b10be215443483e31ad2079cae685dd0f4a4bbc8d781e906022c920f3c1e702fa3fd42bb86f52b590f8e2cc84cb0eba1bacb2b94dd173603dc60887652ae2079a1c2cd671ac207ec23f8675076235a4a6e85af0dd60e146b285bb0d1a302a1d8c5c724890e166b08d670eba1baca6e94d91ab61d742ae8d611ace19d439a868d0ea644720fdcd6708fe19d49c68d690b5e1bac0fd85530ab216ec3898d650932218c440874b0f0d))) (q (ReplayFast.packedGroup 6 0x1e7c73491b723e217cc57f82c9099601c411a80fd209a0c9460a885c8f3f062c2638cdd162e05dc01a84830282123c7348e410c2e0adc093825702ea220c3d987ef0bc219243cf864c91071a0c4414b178316131c0a08b1725c619d442d885f1eca1efc5c48c552822358a58bc18b098e05045f28b170316131c01a84830282319c933817524f2131c6d48d510c2e203c62a8dab1eca216c3364c67a4f2363258bc18b098e00d42418141091e0b8c3418b170c3a4b8c431889518ce0abc82981752d921a4495d9677059e0b9c83383c51741319e341941122aa36025f2d2791ac52c5e0c584c702822c5c4b192791b512c5e0c582e3028200d42478b17137f0acc4df4b1785c63a5c34184c702ea049c06f8c931919062e0c580a315e60abc0a0818b162e2f940c580a315e60abc0a08625162e22c47204b178c4a062c0518a5f02d2050458b8e9b25c6179c42e88050cfe456c7484b178c4a062c0518a5f02d204cc24180c7162e497c0158af3051e06b419592e30bce217442d87e1100a3dcc07080d9042e13aca764b17818e18940c580a314be05a409981410cfa125442e885b0fc220147b98b171162395a58bc02b006a120c1958cc301c2036412980f709d65b0403a4a61a70e4fd2312c18b0906497c0c580a3006a0504659818b0282028c57982b723c639a20c5d15d0315081e88280ff040d062e0a0818b25fe1892033c03d00cd18966c6867d092a216c7b28f871aa1042e07f8a610215062e8ae8035028218947568b231d363a4401a89630c2e0adc744919f04ea3a5c0c54ac3867e2b0a312c1410c4a36a478f94671cd118960638035090605045918963024e04cc3128e4d1c8235445418e568c4b3a5c06380850c4a3bb46c08023248518960158b1722e645c431287ba962f478c6c64a8384aa3dfc1488cb88283050463384c702ee2a0c960885b1ee620e458b4a838282319c26392c110ba413c2d58177091e2a0a633d15d02812c5e8898d44828305046628cc9162e319ca724cc5828200cc247868326ca256443188950f66332466282af15e6332c6668b078d225b2495d9677179a0b940388b06999b478c7134ccb855e1a0c019848f1ace1a44b6492bb2cee0b9498092989993258c0a04cc582824d9442e8c678fda319a162c16905892c5e74a92e310b63dcc8898e1c932306b44818b16828305044c88bf71c3905060a08991198a478c8aa8e26998f1334a6d4141828226445388cc5a3c6386a538d36510c61ecc42e904f04ae47345384141891225649b288630f66217440287e1209e00d40a08d5b04ae0a246af8b2314e3131c2d587b1998e29c2144c02b02b20a441958211198505064ac936510b63d9442e87ed16a2453c307837d02820adc14482cf1ed235220a0d36510ba050406380350912256443187b3100a1f84827802b04ae1ec46618cc5098e16aca9f84cb2772331e2f087ee998b2c8c6a64cc385220cac85547b180821ec265fc1ad197b05a490b4b2382d22c8a3d8c617056e1ec236ac6d5277126462d294bf132132e61958abf0f7932de05190bc962f1c8458b4cb583ea2ada505c041141532ce8e58f1e9963028c8e54c6b84ae51bc63580de995f414c72248c1856e185c4dc88c0994f057482046259eca07bc3128f68990f329c6438390994f35549148e4487230e449148d4c992b20749f54c93903620743df886325c63c1c9148da8991b5164ab48f0698d731aca2c4c878b5619d41c14c859c76352c95c8e50950754fc2658a829903497c6d44c7f8cea1a0c78f4c758a3a11d2637d56d20a531ae81c904c98d350446a64b09a1860a641678b0898cf50dc5a849238b622d621c1c9230706577262dd0252942422222ac50908a92ec628f96b492471c844918bb0985b30b406f4c59a51637a2624c5191891313e30b82b52c6131260b38908988b02948804c41851e4dac4814c3998724e9261ec48f26b130ee23188e298734b0c62a4c2d8b6236443388c2b881e126c83f953698471f8409c4c1f81fa277a5a9cb53030e104c0d64c158fc2000a098c0ef02612fae82e8e3c97d3417406f4be5a4c23bb25eec00d042d2f2648e816324e12f1e0a98bbb865616ac26680fd20261fa40014bb39a8a41746a64bb18e42410a4e2c10d01fa27125d6c66328212ea62079566973f004c94e4b958c2e203a5c4d0dd1aa12d8619584cd16c12e1e195800296c303f40014b59881e54da538c61714e12d56015842096a7103c8304b51810a4a925a7c6711b192d06b05814693a300c41358b2a918b1a1c63289d10892231255dc6eb1527082c5a349d189021a1caa6900a898f2aec26389d100622a4c1358b4f17ee047c648930525fa19a442e88630002342c44a92a701120a3c5a08b2b1c6e4aec15182cf1c5e5064b0d4b2b88fe0af48db85f3099e184c326872914992a9615c961c95272aec2638b2b15262fdc5528e3695272d3c595848117ee00a49828669254e218c14e87b31c5e082c30b86eb15252d3e5fb8db4968352ec7194b39870e04c21c5c38b05112aee5a08abb0d062ce25a4c6eb12492d062638dd323c636d259cc2e12b2d2cd63c6830a96572fdc71549c98bce0d4a263c4c722b6131c5798b2b055e2bcc1478bf71c5a27247154b2b898e2bcc15b8e3723c63b32505ca0b239d2c6615f816f1cb92c5e33a92e30bce) (q (ReplayFast.packedGroup 6 0x444c6aa410b826a120c00681410216322c2638839098e46a46164217814a22aa09ad2e310b63dcc4318895001a05042418033055e07d4829845d257600e4167801d024a0a12085c15d24d100360069261026a042c5fb96a91aa100360338bf7021604d4726802b0d06095c2418035001a35440d584c7042e39a421e8e5705220caca2c814b042320644028211157d085e97185e710ba201482e867f1cad003601a8483257239a421e8e5705223c84006413582162fdc720410b97ee019c241813506b2042c48e818b098e085c6fd8c4501be04cc5dd421780ce062c26392c110be1efc914885d0fc2247401a8d550d623654099839100560cac33492fd0012038426593b90bde507c19f8b770d0e0c246ab841316c5062e0ae818a82170d6409a848317ee019c10b9169098e4b0442e87e1100a042c0338035087a120c8b484c714e22f1c0d6410b806a120c72882570215085e1ac8135006a019c2478511098e16ac960885d10c6217c82787e1100a1ecc3df92290b6a10f432381ad02a60cac01592fd0cd2002c00480e109964ee42f0941f0bde085c19f8b7716e61a5431c87a116f60ecc5b146478b56095c3d845b5806a120c6c893710215144609a8bf700ce057472e82b71ca225646aa435997ee04d40338359098e0e0e960885d0fc20d9686592fc86b306ac7228d49237a256471d413589062fdc033861d25c6217442f904f1fd21efc10384c706b20d9409a891d24be321a1b2c5e70b564b8c42e8675052a05346634359a5c621747f4806717ee081c26385ab0cea413c1c18bea840f4b8c431881d10ba20147f486750c3a045c0ae81ab1f4a3974054828f190a25646a48a53176507ce8f1927919023c7a0c5c0a91f4904d682e89908217417414480de81bb095c144400d80463dfc12a832b15061ef4006963a80cf2fdc08580dd00ce05dc2438e1d026a3e9c5d684c6826b05dc03380dd17ee3874243925f1a89042e0858135221e05da085c4c724f2042a09ac06701ba3a54085804d187a05da085c0dd026a042c6a28dfb1c4d042e09a810b10c205da085c17700ce03740858041026a131c027848f1ace30fc22e8847253217bc2f4885f20e619b43a08d68826b05dc03380dd0216019c06e84c721263872085d10302d635749088d6681bb042c06e8bad0269042e0bb818b1632062c085813500ce05dc243848f03e622ac0528c3518621844971866310c622543d992fd25760114021865525320fdc2f088110c0e0d943f741f3890e497c971885f0f7e21747f483911a920a7c79a418b82ee2b7c03381ad01ba04d479d810b010a4b8c33a885d10c6219444a88010c224bf4abc92bb008a144432a83f705b6205446685b50e99042e61c80dd82ee121c263816b12a605dc263910300ce04d406e96b91a9503760bb84c700ce062c0f98cbf0046031c09f810b250a132c06e410b827e008c0b580c7090e042c829832b1ddd07ce0638a0b027e32fa0c5c177098e05ac72e828f0082440c0338135090e1844971916110ba363c7f48fdf1fe504d60bb8487040e497c0c5813524c649e46aa418b840e04d40bb848f1bf600d40c59299154617bc19f8c3924f2507c2478d4903e63532103c13500ce081c61c8e50840f00d409a81a700ce05dc1ac82cb035a30e40638e3b01fa16c4b4187e5276507ce195846316d1062e76c80a50b1104d60bb84c702d6121c82984c702ee443c0338cbf02ee131c887910300ce123c09a93591ca104d62638177221e440c0338041018e04fc09a8d911de2008c1958206826b443c8818c3c80cf05dc033818b0cfa131c09a81f328da191c458818a83e705dc033818b0cfa12544328801098e04d401a892328de45547424135831619f403384c7092a2194400885b1eca218c40e885d0fda3fa430e82e302ee395462a81f328da26243cf87f9026a123c07e85b1037a2d4c2dc8691143e2efc037899e931351b433e848f253217845848c6883e719f424a84c710b63d9462a81f3110700d4a3791551c791e7e26381f38cfa07ca0c5c067098e0b8c0bb818b28da0d6406f85a18d0616820c5c0350316019c26381770d061e7c6358e8a8f3f019c3418035098e05dc16591e30c8f387c2d0c5b11855062e03384c705c605dc0c5835928da168406f4359a8da123c90991b70be60b240da85490a9e1b7c37083590c8e1e9434a418b80ce131c0bb868319ba1e7c0c58135018e121c7228e6d0056144c07e85b1209a217443287e110025a0c91781bd01be132c20b816f2ade39c23cfc067098e05dc01a82cb0d06121c30b82b7024e46242f085a11c7a095cb3f904c8b431a0c0f9c0fd0b62413483f8ba8831716845308e5480cf07cc033818a83e705dc0c5816b090e414c881816b197a3974147867d092a218c40e885d100a3fa44c48d4914a635320c5c17703e6062c713910328ce359a0c5c18b02ed07ce0bb816b090e414c0b58035090e062c0638cbd01be04fc0f98a8328ce32ba0f9c13f018e440c6c28d5500560cac5058dad250a132c0f980e08317440c1718c3c82ef05040c58b170f3e05dc74884c724c639323cfc1411106062c3cf92e310c6225430e8683162e05dc01a848f17ca0abc5838af297cb062c263879f25c6216c7b28c5502824554720479f82821e7c441d1e31c451e7e0c58683162e131c0a0813519ba) (ReplayFast.packedGroup 6 0x64c0ca85bb25da133c06845118a2237da24dc669001a123c05d846312fd0d9624d83648d2f0a9459a449b801a049c33492fd260a4bfc01c804110c6216c42f849b1b8636fc44a8f732aca21a405786110ad6195422c8db3152213346e0874909aa064c07b858d2cae17046e2436597ee00340938dc306ca36fc33a92e30c2215ac42e8b511b823fa46d995c32ac636ea30ac4cf236d140e4e88588898b049c24796bb0443049c11085f32845088609385f305621b749f782212435126e0068bf71a610d960068bf71b710c2630a8c7485b7131426f414193aa01c45004127801a049c0a092fd008236da0a0d6a906121694249885b1ee6444c0a04259899a23c2082c88d09961ebc0828502847b1bb4374823c82831af41b283090b4a124c42e87e10a4e0964093800d0cd2050497e8dc10072000400482db0062120405786970936371437b86eb1356507c2fc8d0d273d126e34385c1133d0d9618485a50926216c7b9911306121694249885d0fc2126c1b284c68d07185c341449b8f3e1af418485a50926218c3d9852704b2049c00684811b72370433482570fde182c2f086eb273e37142e0849b1a1a17e23cfc14106111af618485a50926216c7b98127001a444c69846b18556213a341c2b527e5126e5de899d00e22bea184c259024e00341848d3d0d06049c00686692226478cac388471a6e34fc42f851309361d042d78d428d070c24093800d1a610c265fb83088cfb00442dac4490aa10c2612c8127001a0c246df866904b200c4006812718c6187402795871b8223146e285af0dd6126c431885b10be1ecc7b988690c0e182c22e85e104a600e49d084cb2cae03dc07e8075015e131a184c6690b6a131c2d8849b10c62074093800d1b7236fc12b945904ae218c3d987ef0bc20c222dac5b5024e00346dc45b584ae125443187b310ba20143f08127001a36fc242958725fa1fbc018860b1b8200242f086eb0a260c246e291930266330a12cc127001a096432342db9e1e131a12cc5b50bce096417192e310b63dcc431889510ba3fa433a91130c224bf42b595ff2c064aec32a80450e2a0fdc3a6881305b50966093800d22aa09622dac5b5001a049c323cbf71b8516d697188630f66225442e8fe910b6179c33a95870c224bf4a5595ff2576181c32a8007053e1bac37486ff07ee221c3a6456ba5c6216c7b98863112a19d430892fd08b219542b5800684b331b463886750bce4b8c42d8f7310c61ecc44a91130c224bf43f792bb0caa0114021825913f114468f18dc2824f52ec5fb85b51c8216d4b468e430a2216d498292fd10ba00046858089024e54240aa8e3c8a235a342da8669260a4bf442e80011a16022495381271c8a0a8c28846259a1644ca2dad4bb0c4a16d4323848117ee00a43349305254e218c14e87b304161bac7358b951cad191e2da959d17ee39322dac6250b6a049c33486468cdb120439785c72a4e2944964864a8c8f00a424a92a710ba0a74685808902662fdc1478999092a218c3d9863f012a5424b468e6e8b6b1894334959d0052123c24a92a710ba0a3c14e8d0b035a022432386950b6a0d62323cc4f0bde34a4a4645b58b6a022a312c96d0c4a2fdc73446258cd200a424a885d1a160224099896d254e0a7406f88630f660a3c3129303059e1916a0b808a8c4b0a7406f847f024e189431fc6eb04151896738968d075a39b2310cbf71ca116d62e396668b5725842ac4571818e04fc07045119c86067c71e442b885642fa009c0132651104e07b8380872314641d843818656055400143598292131a19bc0c714150c266278dba850b4d540be858c840f19140aa95d3035907ce1ce8380833f574c045417789b226520a0c3370b4a124c42d956b201104d67f4904f0e4255240ac819e824f070c263410b82c2574c85a409b82b6417a033c02713090036006809b006a121c9368066813700340338165024e00b404d828f17ee042c64b9103098e50244888519090e123c2d880fd026a484c48c82cb1c76134430981ad0cd20cfc23a832b029612340a08a68826b00b472892e30cc642a442f85e110d2115c57a84cb00e201bc4f385030c062752093c00d00ce042c5fb8d4b026a00f495b8e50821700340338165006a049c006806702ca2fdc243817720a6003488184c700ce059472e828f0d0607cc0858e4483e7003488184c725c621944008923110505de006806702ca121c829800d00ce05947d2848f017e2fdc341869104ea118c574820726e1050634a863f253d04d60b2826e8217095c8268863192a2fa2006c13502ee042c0068483191605048d48e68828305dc0068483191646a40bb81410356131c24181f2828300340bb82850282131c085830924f23542184c00d050a05dc48e8483235200340bb82850282131c0f9c135021607ca142c177001a123c934815d0c4104d6006813505763a842b8800d02ee04d40a092e310be1efc263810b17110506054815d230d04d62b8810b1c9a05dc0068483191615c409a92e310c6207442e8fe90216187463f84c71cae0a64aaf9568826b05dc0ae92690019042e00684830216085c09a810b050a131c2d5849310ca2004241800d0282322ca7191a90b56120c64580df16b23942142c1ab0c49042e09a800d0216050424182bb0d7a322c26385ab0926216c7b988392352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e145d387691745218e045805490bf057cb23412d82be04b23b5cb9117aa1dac5ec4669953619a4539485d92ce26c41d1895690b71b74427c9a91e351d9e234893287771d9c1dd89af0ed226ca3b3c9a513421d9c4cf42598b52096241cc2b119691dde4f989d08e23144c50646e59f3e1dda04cc07f0131038e37280e28dfb11cc388438588f60e12179c2f30df920ce16391a889bb146c26e482d806e3b3a3f5c24f28411f4e23f8992860f0a5c183431786c20c5a3c0c0330fd50bfe04182fe8eff298c779445f83ae074c00841a588be069226ec0cd09b90d761a6835d04f11dee01780790cf2210a2a1c5430ef64884a13477b978a2f0c3af8bc08ee707540f085568b5f166c2d78f1686f71764b1b8e3084db09b4198842f02120dea3b7cc0b0ede30323b2c7650ee61dec3c089b48ee725c43b989728eef2bb450c82348edb26bc4d9875f13610eee3bf876d136d0ede4b78967073a26c21dac3b7076a256c1dd8934876f23f447c83b7121d1dbe3af8c0e872f0e5c3bb87810ede26da3bcd0b700f91dde4d7876b13651d964d889af0eee25ba3b0c82d290909261248b8316ca0e8c5d2410182021d84608878117391d863bd87790ee62e6a371c83312f51806496922118221d945cd439792de25c43b38974849309245bf839717190e9e3c28fad18161dac5cc404f809e0e9c3028a94874f2a6c3008a96873f1f4c58f83a716ce0e7c5c242718ec209c461486e30ee62eaa3e9c40d16ba2c7a1d4c13f1d1d0e6e8cf8ac286cf00ec8b987d31ef50ce64988acf15c2024452183a107360ea456e8ae3161a0d9c19c481595e639740ae80be8eaf102c3ab4813856a2582408c28f146a2582404d0e3011d131638e84c490030a4c12b82b5124d1ffe14996968fdf1bac70547d9805213343cf44fd81fa13f23d8c8050cfd1ebe14e829303591e86240833f0dae17bc9cf479f865610b44d389470f951bfe015832b0cfe202407046e9a966137c28a85588ceb13345814671a59e14d2122c24504e519a63b58a9e8133122415b866902ba0262334c4891181198e6cf8507115117660c285d88c43009ca2d44d78082135a2ffc6eb1cc9175618e8eea8b6329d48718b148b4b05a403e45a182be24221b8c0c706e114ae851805889af56f48e744c7a5163b1a248c491205513162d3952a892b0a1c32481ef24b9124e0a88d9a891f1f6426943bd8fc22014144431d806217cc4b182b103ea4fbc1c7831c870725349dc43658ffe43aa082c5a901fa05343758aab020a09621accc0b09562f52103c3bd1799049e3408a7e820b21a43fe404f948628fc2ff8a448037006c6c582571afd00360068d488037097c12d8eea801b0a446a64007a5fe2fdc09380370036001c00682e30252013c61b92e310c622540fa92bb020a4bf416780391de60074067808a823f0a8c457404f8036123c093804f0b123552027c01b009e217424984c50b4a36a2027c01b000e342c262932f1b5100360068d0b10ba4b8c0068d0b10ba006c1038359024e006c027800d1a16217424a865d0be646dc9d58c4d0c264f8c08f435980360034685885d092a2d3c74f800c840f4d946c8406785460a6c0d6400d801a001c457801b000e0a6c6a5400d8036001c006924b2c7a049c003800d235622ba006c01b001a3552021c2970a55006e021820706b2019c093826b0036001c33a9303059e052426380af0d2d010e003806706b2081c0a484c7024e006c971885d1a1622bc057813304d61874017848f051e508c831878d0086583cb389400847b09ac11e4207824e019c1ac801b000e4b8c431889504d6052426380af203a0b3c95d41c383ea345447793690b3e44e2033c06706b2006c003808b02aa05240d684c7040e070c0934207800e0d640a484c700ce081cb468e4e86b3006c9c1924b000d092eb0581ac8443092c2fd41c3abee22ea033c01b00ce001a00dc359024e09ac1108007020a0d940278007024e19a45fb81c31952131c04581552b0e037c00d8e6c86b304141c182210c420884003867126ca216c7b28f8706b2001c04580452b0e592a1c1c221000e04141b2cbf702ae39a211ec0af2039047e8b18186820b4f04003401b8326006a022c155011640b406f4043a9763062006c2c7024d001e5fb800d023e4b8c42f886910b63dcc43187b3112a21741b285b10c22198c62e8c61024e00dc1c192bb25fa116432a83f700160114021800709ae1bfc2d085e10bc617949d3823d0209168630385d50479047e1c1812722420d940d3811f001a123c6318dc30be618540f38dbb0b42140c6dc46bd890a4ef2323c0ef06fd006e28c847f006e0ae40b396210e8e04b42f6801b019e0e34767438397ee0d9400683831b7d105623180c112fd097612e841505e10c7618e823a8ad713940fa80f48937057c1c6812c86cb1314263849b05c604a41b24511a85a0c3a1b2c3650936049c00686690a2202bc135864725c618442b592fd10ba218c42d8039000200240208fe90fc222547b98a9118c6370495d865508b203dc2dd82cf0e921354976901d0b1a132c6dd819301b604fc6d94647801a191a288c00d25fa4bfc0208d308937123c3488365024e0034334849b005e144497186110ad64bf442e886310b600e40208fe9112a3dcc6318c5f1b82195422c85bb0e9213540fa858d003a) (ReplayFast.packedGroup 6 0x3ef4350834b06b6011c1f186f504e61e6a115c06f02ed088e26c8b3a840f03043d885e111e1035e50b8be301ae2dc20c8c4d9142e300427b8be2825b1a846cc401980620304096822300324fec62d8b5f06da2b9200cc0c1025a088c00c85f50bba064203dc8c509b22f8a00cc03100f60064103422380624c84111821f040f2abc932412d806204b49fd88b30456081ca408ae4840f01ec02482071a1a17ea115c031264204b4111d3fb1166257c6868be0825b04b435984df24ca03020d9c027111904b601883b922da17dc23f86c7025a0646a0f8b20825b030412987b1175e234c462406d83220e1c096404f8cca0304111804f00da35c412f81b30456134408680ff13aa280413a84490f0108ae6b8825f090608ac5798625021a03fc4ea422b9ae2097c241822b28da01f4086829901fe24443128882845735c412f82751d760a540868910836735c412f85cd1db6164c57e844d200203fc50f406d8446013c036810d01fa06cca36807d05320abc4ef41b384ea006c08680fd13a901b6060804f00d903ae13a801b15f901b605f8414809f19941118035018203aca59804f1f4a2bcc20a89950a9e15240b79289133e01f42b38565123e26cc2c3840b10ba0f441db404f81d652cc02784d9176e11240388141105d013e07594b3006a20dc1fa84d112460244036844900e2050448a946d00fa103c0a58a731b26013a0a0c5e7271101b601a80eb296620dc1fa89230122134457a806d28da08ac03e840f029610fc6c98a7280db2bd401a83f51246024426885f70bae01b459094810dea2e7c32083730e8e0dec51b89cf03662ac2036caf504a601b4a488a7d26ee050241bc5cd106d03ae01a93b9116a2bcc4c6828f09b203ac4ca44158b9a10544cf48b5a772178401a8483116a0fd44918091117238c426b902b028e211428c8fe9200922e601a8923278601bc03893b9123251b403e814b1171248ea35837b033a2ab245cc091045e22e248cc91504ae244248ad28b1c7d244657889d5159e03540488a42916b17344888593116910562ce85931db5088e33b82230829189613a90e1212d088e06082232966091c6eb867709b203f45db8a17089252040398bfb1802180c57b424789b21164312884481d7137c35086b301d617da111c2470182088c6eb847f006211449d384d90cee03f4aa584df09ca1a8435980f503ea17da489d2f91a0923c67b88fe31a09088e123829b00624e9c2f094ad115d03ae07584e5069603d437a8223169613dc4ef4247818223c412349119db64a2c72f48f1a96623c42c985cd261123c633b88f0848f03042e682470b2619dc45ac4cd17cd091e2e68edb0cee22d42ce80fd01d6287a10ecfa1048e087247fceff11fe397a3c0d46d0f0114ce28385930e4214ca487c14b1379169614782990b4a397247ec29b11f9242633288ec91fb5a5c6cf437985365a5a0f6c5c702da10d439980e703da1eac1bc811091f3167407e88e887eb0a3c14c83f500f923c62e688b48f3f05543cf48d3922a5a5c72f48cd89b200c45db94b308a22ebc23f88c5899a3812460c5c717e922ee9af87c722a522d676d88378b3a5a02403ca0306d201ea3d8c29505363792321c64315e9195e8ed91348a2b1f3c44a83648183001c0604005ab164afc00243a3821a287a1b2c6650c220b5432b42d399d2225c3f18807051108e60708121a4aa14e206ec03d02a6103c1b2915e8183037478b8f431e8a030456f87f9053208e409087b08473440c73086c11b41048678b87f9053200d433b8edd081e398416a947b02fe0abca358ea48183184423f8f170cee346468e8e07053652bc780803701821fe411c8edd0b8e0554013889f202a023c2f085e50bc61c4c38b87cf0f8e1f2c9d394f5103a3d843f184cb1d4a031c07080db064a0ebc1d180f92112244c129883705d61fd448a82d3024108e63fc94af1e02448401b829b0cee103c183814f04a602343e781f5200e52ac2f093a70472316c7e580fd13e9030670394af1e02347c68d80c103ef1ccc890803708fe10d41d8938d0b8e145c28a90730f56449c0fb88b186da0ddc11c40c19e2e381ca578f01006e0a6c33b8edd055a07d44a180c111de080460f47b19e863c042f382570ff20a6433b8edd081e0bc43d88818915302ec4434421804e108206ecf171e8619dc06e88a920de22c47808fb304ae179c5828be1182d22c67a18f171e7a1fe44588e07006a120c3a2870513a522c63088677203522a67a188b51c0e22a4a578f0081bb3cf478b8f430cee22c42418035116a1fe4390829919d22d3444b87e3100e0abc06e8f00916b3d0c3088f3d1e2e19dc45a8f01052a179ca55900705664174469951b105522d62418f3d1e2e0b146458edd1d4a546c730817f116a1f7417f48b19e86184479e8f170cee381ca578f011152406c3fc48a99c0e3c5c01b8e61122a3cc412995de911b55549eb47458e8a3ebc88f4887855a250a441cacf277e277a432c2e302520af489088648f0b1d2c3c2486984ea006c5874865890217cc30a91fe8f0b166c386478389024f44a8f476d84e207843b6470d8eba303caba8fd10c9e0402385c70b0ea61c3423a464b851e192a3b8d51b0a1a3a8a109d1af1f82084a3b4c0bb04ea006c49843a1951e2e2c1d08b74874f1e141d387690f061dc46134769874e)) (q (ReplayFast.packedGroup 6 0x9ce8038ce881f309cc07c807d2ba60c9c72f843f88fe0eb2193c08b082903e621f8e5f02aa170407c42d18b82064c66a8161089a03bc0f487910b1903e664d8c9f0536020404687cf0f8e1f2c803889526be1f8c79b8f710e261c5c38f85e1089a388428793a10996009c06380e101b64aec2f1832701f20b44aad444d8a26064c66a94f501de56fa21fc155082b0a6c28a808c84e710542e095d3086a09ca20ac29b00fa10548a94273a65e1f1c7b282730f9e225480387c701023cdc38987a70e922824aab8e20882b1f1c7b287cf200e33a4139cf871cc505de060817704cb028c04c4177800e05dc0608e071be219ac63e84d9063a379412b89130bc209cc5fe827b15ed05de00380c10902099420a818700ba33d401385c70e5e05dc336878329ea01f414784cb0c263a3c0459163018e17cc775832b291d10560608265090210547a28d1b1a3e171c39781770f0653d403e84cb0c26022c7529163018e17842f986ff1e0110e690f82ed001645f440c441584ca0304246866b090213648f18e65193a32842e3872f0f0653d404594b3151a15147c64265882a099478b4415882a107e8f18e60882b48241c343f5a83e17e4686845687a313645fe43b78052529a1c3d1e31cbd0dee8f18e2086e7458c77585e10f3d0d9e42d91e086cb183c32542b3909a1f7405040c181820064075c0071e31030607580190182001c2638e4a81d703ac00c81870182001c1b2837305660d941b382af06e7392c6c58e5d102a04cc44e8e8e86cf0d946c58e4b007606b4775829f06ce3c542e3816b1dd6362c13a801b0bce3e3c32f87bd0c862c14111cfe90892088a1b3c5071b163bac01d8f8f0f8a0bfa1b2c0a322063c541128a5f03562bcc0d681331d1e031c1578eeb00560cac33a933c81d7001c0754177a71a0e1c36484350e6605b42e3847f29ea52042ad40eb82ee030400c818701d63b1c6f883650e6611fc2ce84d90292403c07e80270aea1f2c3e68e8f0fc641440b38d17234a132c0be92dd01b50d961328df082ef00640758187018210d40bb8f150e66171c0b6938d070e11fc26894f50bba156a0bbc50702ee37c2132d2091e2905de2c9936081d700640c380c1000e0d940bb8ec7035a37c40a7806701d602320bbce4b09b2171c6f88067010211fc67a81ad025209940208e8f02c24b7ca7a84cf29661c9c0138155115e2a1c5468a4f1ece1f1c0bb82cc86cb001c6f88067035a3c54283859301ad0ce632f938085cf103c0a7906484cb3f9c3e392ac848f351c0c08d44845719dc14c8a52844f1a6c1324223a772445c2aa41f78bce35220c8c2570bce24ba00cc007003104d63d5841f0f5103aeb4387c680330064028d1e31cc5013e12f91db191d006633280eb009e014474e80eb009e0144162807d0032030409a8d9f032222647c881592679064603e8ce91b3d04d6075804f00a20b1403e85a5003204d47a087430e420abc5a64135826a120c157905303ae2bca09ac5a50906097c157905315e62b3c0ea819080a301440758019009e04d403e829903ee34ec3608dbc83ef013c00c80eb00a204d403e829929aa009c0aa808f0f9e22541b28d4e8323246cb0b4135826a53546d28c5318a207da09acc791c1631f40fb405181d6006402780c1032201f414c80511a76367c390815b011a1f347c8866280a30304027801901d60644111807d1c0a141c12f85931c0a1c8485b88c50a6e03fc011813510e21ef402842238182013c00c80eb04be064403e8021226a1f2c3df822322e6397a111d1350f9a3e44283859314dd06460c8825f11520a6c7058435017636f44b782e700460d9a0c8c8fd1a7503ae3328019003609d402782270b4a2b3c65e807d067209f456b8223032203ac0a086c11c7d06463608e6481d737e40278019003609d41138483032216940608cbd00fa0ce42e380eb15d211248d792df10d20e4c2b48aa884470b546a74191803209d400d804f044e169465e807d0446064447f422380fa35fc6cf8223028106463908b0d1f664ee43678190844f00643b442239f661c8458641918de60ce200cc665003105de2b18829224e187c54440d782b60642032d4b309be04b49d04019809e030400c8a5f0146440c0b48af3055e01940bb93b9022a3ebc06b41779f66035e26c807d18061c8477f825706562bdc1138b7080f7120c01893c31a1a0ee2032d4b309be04b49dc40198182013c00c8177040e088c03293a109b22fec1238e0b0b8e2fd403d8c010c0613e457b8073142d01ee1b6837726f10196060804f003205dc10382230062035c03d81f5046e08ec03286d7241901ee26c807b1675035e060801902ee081c06b84cb055a01f41238e050a6636f4ae4886c81af08ac06b4191a80629ba06bc4d903220db406b4223889217d4111844909b20d2407b954a869313640c88a1717c63e7c27a88c08447088c1a4807b853601ea1a4cb3b166e13ac4ef806f1285088e115822f03223e7c37a8439055a01f426c8a1717c62dc45cb84f5075e2fd43cb8c02840f00c42b541778032013c06087b1040e09cc0bb8223059a0dcc21a837b08fe4e842e38b29070e0ec426895d50dea11cc839937b069217f42ef437b8f620dec0a096971dfd0dce1b98f04870f171c39989e482ef01c40bb437b9bca0dce2f384d917f509ce01884df09ca) (q (ReplayFast.packedGroup 6 0x151c9d385e10366381c103834883670a6c0d941ab8cf61d740d5419f8cf600c43ae87991816067c3f741a98cf644843ae807d082206a4357873f0e12071c2dd81dd0a8e11320e3cb991f9e3f941d041a985d630320a0c099020e00c43ae80650f3205040cf91e31b79067e375829b0cf600c43ae8799055a2d2a0a0c67b00fa10442c8912108fe1d740a0873f0a2e1c143848703074e076c7f28a4103ea154c1a5836f1fb611243db4141984a2e9427c81db145d041e00380990eba019408380311be23c5438c85a70ce61bac0ab819f039230940a08742833f067ca4d8c0b03ae2a6a083c007013219ec03280310eba041c0d4821b0e32381414d81c904da0ab40e3421b8352041c04c80650eba05040e6c67b136107265778aed14323e7c9d141ab91de0ab437b8b4d184a0a6c3f741a98356041e04c80650eba041c0a08099020e019433d88ef055a06a438c8e050536071e3ae86f71ff906a6156867b0eba2d3414d8e050b4e30340cf81a90b95041e33d875d0e8601f438d84110ef2041a0d5c0990cf6086a0a0c73502821a6c39e414183ea0ab44ae87350e7a1a8434f833480cb026403280a322061d741128743000e028c112809900fa1c6c0a08eeb065619843ae8b7f15da0dca0a0c0990146089403e871b14be1d7433d8411174a07440ec8a2f181a2be427c8c2480cb001c04c8661028206ac23f8df11dd60a8401880990eba071c3cc86eb070e2d2c22482cd02da44ac78b8065035d071e0a08df11dd64c1c0d581411dd637c401488b30bc211fc018845109961e7c03e816d054202643ae87cf0f8e401c42a862f0c521c4c2328ff312aa1ba478b85af09b215cc3af8c00835705046f88eeb1e2a02642d38719260e1f347c8815722a1050600380990cf600c43ae87b10356071c0e48799039a37943f7838702822d2c2248073059a05b422b41cd838e00c404c875d035607243cc867b039a01bc88a41cd838e00c404c875d035607243cc847f0cf61ec41b2816d08ae1bac5168b4b1536034c0458b7d26521464816836907b2005c2ab81cd00e9115e3ae879908fe4e9c096912b089b137c3758a2d17e213ac60043878dd6179c60d43658f6219ec03e82cd0e36277c5a58b4d09f213dc59e8547166d072633d875d1dfe1bac0a08a1906c9071e0d587b1013219ec018875d165e0b340e38e0508fe11440e4844f0fde2f520e4cb2f059a05b423f83870e263fcc4668e06838f19ec018875d089a11fc0b6845114fa022c99485192ba640b400b880716d6034c500844f0392071c3b587570aad11360138e5f082b14549eb41ab8f62026433d81ab08290e1e5008b2f070e2f5a20ac7b10cf61d746f287ef04ae179c30688cb22ed050612b81411f3e2c2a1c3c3dd07b24ddc53e43738dd630921b2c071135d0bae0f08ba484e7055c38c915313461f34232960c84371d7403e87432bdd073e156816d0a32564c1c4885f27be017c30c81cf133506ae2d389a308ca4d820cfca9d03ae3032083c21b153903e6aa688b28133001c07c80a3020e0264051822522063c5478c80a300fa1c840ac81ab15e63a3c28580c7055e3bac015832b099a08e2083c0f90146026407c91030146297c0d5822515e604cc03e81071e7e397c75180c7033e0abc77f419f8cee179c33f82570dfe200c4028f73111622fc274860c820f028c5798a5f026606ac01681071cc63a9c06382af00822bcc147822500fa120c781832b04ae2afc355410781462bcc15780a3044a01f4881810727723ecc26689e8820f440c0d580a3044a297c099807b00fa1c84265811508923ebc083850b0a7205de1398874820f3a1c33b85e7183903e60bb80f9033e061c2e081072a121214632872f099653d46f8802700fa121430b883906e5041e7258df11e2a1204124807d0e62041c7479113108a342c5a8836522a5092678a81571c9633d488988451a164e642ea419f82ee067c70585c101f236f416a82490e6210d43d387490cd6444c8a2865a849317046de807d0cd60b5463e804108ba212c40e88950f660c7432d8de50e920a4412b860b05d61b9c7ba41f38f4e1eac7aa836d0491067e07c817703e6067ca8495fc833f07cc0bb819f0ef107ce07c817703e60e1c8f18e64870f542403e85bb090a319439794f506f6009c58a80c7004e132c3e387cb1eca1f8c070832b1f0e327471f82b10cd907ce07c841503e6399416391111e0907ce20a80f902ee069c2e08731086a1eac083836d06f6120401883f5070e4cbc33587c717422ddc6108f6106c207cc8a7441580fa0a5c20a8e65241e023220ac07d01f205dc2e0848100620fd414b80270c421f1c3e58f651ee61f8c7c38e5f099a19ac602845908ba13bc92740f982ee03e40c38df1082a055c78a8155087e01f220ac17701f2061c6f88f19082a10fc033807d1c9601043e88620882b3c6478a8e4b0c2202040208415004e13340838e8f0a162d440638829108a1f7c4368670820f10d42e08ab303260c9cad5806f020d105678a807d004e0ce207cc17701f2105470541a9aba606a220ace091b7a01042e086650c220b547c386590faa1f6c3a48fe9103a105403e84350f4e1ccc7028b512ba6373220ac66505320bbc20687a70e26558207cc17701f205540cf807c81f303e473284151e8d03e602880f902ed0c9e0c9815f03d1) (ReplayFast.packedGroup 6 0xcac01495a301c1155639785c70aa10b463439162850b0b4466a8193050a1c3c077858c89ef11fc9d086130c990d36a0f8fc306d628aa19ec2c10e7610c40b683e909ee0d3434d833c89ef0b0439d8431164a05b41f4826508fe0cd426884f68a8b53d40f9453384d6448423f8031284607d4152852f0a660b7c307877b111e16d2299c26b03ea0a942978233059e0cec8a4803923a914be13586968a2b031c09f89f08a1f479419f84d1274113de218816d2a523fcc501965d067913d605296c289e33d8c2c1883a802b0b042d083892502148400a44e99192525a26bc2af15e62bac57a44d5a6d223bc89c44c7888e29ac7d0449b997a26fa22bc69108ad125601190a500b1123612a853088cf147c23a40158c2e1204145864d002a4f241fe445785c6097c13a8930889b185c77c443582da10c4ae8441f82da0b0439d95292062280c45b43df8fba48c21ecc36f1a850f36242836e877b098c55a43838bc2180c1c143a988fe204481785588743120c82982af26a10bae0b6912a83cf00dc89082bd0be61854175920103ce0cec326823b0e521f221b1c08b02aa0d8a1c8c2a31af90e360aa8d7c86f70cfc26886d486e70cac4eb436f8e5e1a1c10a4369887633f21b2c25b053a477a1b1c0df00bf10c402f434bad5237a21a4d1af07c10cd623f82c10e7605b42d542eb806e09a459542ada06a1f4a00bc01726510a160c9953281db40b499482df01d9017e153805e84db009491a42658d7a0e3426884cf067a0d3493f9698849346bc41f873107c903b607681a2848f1a1c3364237806e1b742f982b103ea194411b41db8a16020430884670fe255e44508845257a116432a800909aa1d24142415f8bb2091a083c15f08620a9c1c481db07be1b4439e861b020d08be1b196b484371c4c10ac6172c71081e25f898e83fb07f414342058556185c01b85f30dba125c17b912483c310cc18541db82be54c20ebc0a9044907363758dde8197126c06791270572147c03680cb156506aea9f9255245d04060a68ab92bb9028e12b85e72a89019621a87330762171c3d286e120e5014600381ab0146019402886950d2237c432e8dbd058e3794398848104ae185c15a864d0bc24be488940658356014434a8101039a019478b8e8f087e3c540a280c70d22075c1638eea83af06ac21f8f15004e392c0208081099a444c4228d0b0fc2003c102915280cb04040d580510d220194a84841e80cb014434a81ab0d221cc424081cd23c6397c7108145058e38fc12b802905260edc30b82b50f9e193440585e1283e085456681ef00c904060e681011d1e135c7254101839a014434a81ab012e1a44240873102020ec41bd808b018e282c65088128203014434a81ab0d221cc40e68435058e15743b884810c2e0ad4326941f0202388471f825705262c4c566837d2ce907360d580510d2a057c21a86910e620ad4a9841c788fe0e42051c0a3044906cea0f85fd07c60ff41ad9182835706ac0d681b3000e014434a85c708fe1a4439794f5220633d47258df11d1e0ea40208027018e0c8c22e8f17108a31943f0831d09964dfc07041b3835606b400380510d2200c41248cb11be106be579828f1251035e80d846501ad06ae00380510d22120434a80310cba01f40d591030e5e171ca7a81af194236f471082970116031c18e8e3f0f42095c1958abf108a222c22c860b09da2dcc13d8ad8835f120401881af18fa373409f80c7222621143f08805063a379412b8cc2835f0a5c013808b238d06ae03e80510d221204018865d23c6397c650831d1c7e095c1fa87a106560ef456d8b69108a222c5dc84590c1613c44f6419f852e0a6c06f4141897e1542085c32b02aa0362083d33123e9026628a9132800b0a6419582570bce0012038c667267101460038051020e33d418e81071dd6392c03881071be200a402880990eba199c018810b0f321bac8898925108a313c68581ad0f5e516a085c1071be200a478a8157232d041e00391e300a202643338ca1063a041c1328dbc820f1204083807d1c7e095c1498f9d0c2e0ad41678494820f0a5c71f8257024e3e6477a41019f0e1f5468580271dea02240ab8efe81ab0a5c81940d38b76064ca99838f021501c6132805080cb185c15a921c80a30194075800700a201960328cb7000e041c01880990eba1e6433986eb135e041c01880990eba01943cc81010ce61bac5ea912108fe01bc0388e4b145a05040b68a9b01a63fcc78b86e9035d034e67a805d0e56034c06a8b7d17e20f6426784491499050633986eb19ea37c402e875d00fa019c38d8b4b184a0f3435781f5147a3f12080c0070132041c0328101028211fc389871b00fa05b47f9867b00621d743cc86e9033e1fbc0d78e06833f1c6c0cf807c828305046de81a985aa4bd20a0c09900ca04040a0819f853619ec443414180ca041c01880990eba19ec08089b122421cfc384870500fa050433d899f0a9a151c9d381f5051608bc48541418202041c01880990eba01943cc91210b22050439f87030775050604c81cd0203026433d810700621d74032879908fe0504389871b00fa05b47f9819f020207843b68827055a2c92080c75d0aae0404297876e833f1c4c3ae85910eea1df43b18557174614bc61341418132019408380310eba1e640a081a90cf6067c2dd81dd0356)))) (q (q (ReplayFast.packedGroup 6 0x1bb401f826083c3190c0f087b1a3c619fa0f0c69b0c861ec40f08811108225a462482fd0f7e4774063802b03de45fa420c643222601042d7884d059e5b343ee92310f7d204603e884108fe0dbc01887ef0f322042427c60725ee444a408c07d0d36143c07e832b16da01bc4f747b1ad521f220f0c69b1022190c33a80310f6201f40f0873b058213dca0f911310961ecc160847f06de25a43f787990cba2a4a0f0c69b0c861fc432f85e7222616bc42582cf054e1ecc304860704a607843f747b1806211fc34d88412226212c3d982ab06de1ec43f787990cce082c19b8b4690831a6c3f885e7053e245a41dcfdb01e651723bcc48b0fa5116e2e2960108b60ffc0f4413f818e04fc7b78f291081001e00387788037001c00d45ff800e17fa3f7c0070fdd20e600395b6906f001cafe482f800e314a413c0071981204e0038d2280fb001c03e4811800e31e2403c00718ed200e0038c7a8fe3001c70447d1800e327a3e4c0071a751f0e0038dd68f7f001c6e647b1800e382a3cfc0071a491e5e0038cd88f23001c650478b800e368a3c1c0071e051e060038f428ef7001c7a34771800e3b7a3b7c0071e291db60038e048ed3001c79f4763800e3d023afc0071e791d5e0038e068e8f001c6d0472b800e3c5a394c0071d8d1c9e0038ee08e3f001c76d4717800e3882384c0071d4d1c160038e868e07001c75446ff800e358237bc0071d1d1bce0038d9e8dd3001c6d246e3800e35c2370c0071b151b560038f008da3001c77546c9800e3c12360c0071afd1aae0038eba8d3f001c77f469b800e379234bc00719cd19fe0038df08ceb001c63e4671800e38c2336c0071cc1198e0038e3e8cb7001c72f4659800e3272325c007193519260038d4e8c87001c6de4641800e398a30ac0071cc907760038e4a815302a40ee86151bb238cc3208d7323c65aa476493e91d7919068f18f791d9118560ee80a90c2a187c31086258c4a478ca658d508c4b532c6c646218156456a30fd4cb1a79185605480b103ba02a423b803108c20fd44be41dd8152077430f86150c4a343c3104625a996351a310d1e3299635b230fc615048f029c9e2823f0a92091a30ac615299634ca30acdb50bbe478c6e945df81663bea0eec0a920f207742ef8387870e18368f194cb1a6d177e05485b581621714123c23f1bfa1184a59897912ee13bc27688e3290226020eec0a903ba091a1c3d4cb1a610c2ea0f827b14ba1b8a123c2e3025202d42e2830b1f121a24a7d824727990c2e05a830b091643bc24c41dd815202d477d40a9800e07741c38d9f1cbe00ec76d8e05220a1eec7b28f851e2a02a42ef4387800e077476d8051015e0b8c2ef41dd800e07746eb80071c620e1c0038e3123c63b1a1c3c00724c235c401d94d083bb0e1c0b5848720a6001c8879103003607746a78e3f21161ef43e18fe9100a20749ac80071c96398c115849b00f9088e0038d8b1afe368c14a860c83bb443c0ee910326b107760039103003609d40b586910b6a3e9472e828f0c1a00ec3608eeb1e3203fc882865f0bce27543de8b0503ba088a306c0071b1635fc6d182d50cd600ac2c3c53105da002c2c388188b6b001c3488ae90cbe19ac78c4501800e37c402894551a750e1e0038dbd23c601046f8845d109a1f143ee91051ed234ec16780af0a020e1c2738de48a03001c0578dbd0082117442587b318f214021c3c0071be202bc6de804108ba212c3d98895108a3fa470483870c22197c2f385b50caa181c304843b0b8e1d2437382530f4a14443898fb08c071c2c60945fb8d1652622efc0071e2a456c70245d9a78a08fc230854911a1175e6fe85cd845213646e0452f89b208a2281cdbf0352383a24bc0071ae25aa475d4337888e093c8ee4229847e118470194b30451091e2388689048e0af424b424788c21a242e282471a625aa46db42478556444c42587b308e2121412386490bc21124a0f92df114604cc19b84f30cce5aa46a144f38c0e2fb42798c04866f372419b8de88a03001c63e85031bca375c2428031067a143c03e832b06de0aac2da87ef0f32199c1058b1c89cf08f4297407b88c201ea1b4cfab2c2d0c2e1858dc31c26350488980ff09b2212442696a310d61f146f5850121160a9470b82532ca90c2e2e286110cbe0c2c6988dc112d6451c3a58749059e0da46e2430b8cbe18442e292f522260b3c425884d112a1ecc3e286550e920da42e6803703ea0a949ff8aaf2d920c2c3a586eb1906301c5ff877f09ce133c5f7430b854a07d46a18e15211603fc26c8253142a0c2c03190628b9b17343a585d5869634fa2e6cd432d4a37b21b4c68b06d106562db84790916144ca2e8585032a3f6c27182eb0d5e491a24cc5130b6e122c81a847924ee27ac3e98475131e05b492386af09c60d5c0ca849928b916be0038e0925ea36f21c3c5af000e1d7434680310f32218470487ef0cbe2494a1183871bc916d60038ee121fa382a2d7c00700a23b1a2d5c2ab23ba0bdc55b42338792213c11945a58d0e4b122c6c15316c106e60dc8f3901b1161e40281908b071334b4f42398656142c06382388aeb00bc1359423054a2432052c0a5090e22aa2b5c26b005e508c152960f20c515a62dd92ca8acf13342ad44fd899a13f22b2c8810f15158e266832b01fa04022adc42d0f961f8c3e38f7302aa) (ReplayFast.packedGroup 6 0x444c6ae83df109905fe8f194cb1af5047613a8035034e006c34880bf12624a2432f819a80c7018c08e8063006a4b848f18139a4c61bda031c03500c6091c34891e3222603ac422884b0c22197c2f38c411fd22254427862f0caa1b9c37587130e92061c06085b90f45047605385d880c7091c8f186d080b301640318dfb006a46ec8d18aa30c92198c38b807d04b6040c295813880c737ec0d382c3021a00d48dd91a31546018c1bd807d1cba04ccb5786ff02fe03f4015832b018e09b40dc96830732047202cc2a9006a3e0415988610c92040c3208035154601f414f825b0bce016450287bc8567343c33142a990c2343c01a8aa300fa069c154946b021a0dec031819b053e09b607e837283371e2c93a870880c71c1493a86c080a70acc889401f803e36fc0318053040a066a029c01f00a6140c6f94053803e383c6df80a900a64a2c7064053803e36fc32f861f0eda11dc24580b308c2380c25985e10b7a014a031c01f00c636fc0cdd1e31be5018e00f8de700c6007c6df80a903363834180826d1a790c06706876d01660bf62308031047e380c10e82f9a96629e20cdc76d0916066c0c2c46129d1018e00f8dbf0152379c0318e0d030a0be469e810307d90be6706852f0ed9018e6f3806303375abc69e40639bce383c031876d0916179c32f884f0dd6384423b846105f5018e6f38e0f0bce197c3b6868b00a7384401fc6eb109d007e054803f003e0f6402982f900a6318c031868910c9014e1ec838700c60f6402980230af1018e1ec806303360be66988db905eb040c02bc25f00ad066e031819b1b82370c1ec865f1a6216743088103034e25ac3a58dc50d16170c1d1419b80c60f640d3819a85e716cca87419b98be048a031c3d900c60b8c1c3406387b2069c031819b016e336c3a7419b87b2018c0cd82a503ea11e40d3912121b200dc2288129283e2abc08684cf05061edc29e82f3264a4214a658c2e85e712944be428386da3ed4831419b834e336c08d83010d160bf42db848b08f249dc8338fb90e1e263ca2e80f30806066c2718fdb2d9a1abc4e5406387b204a430683d9034e0ffc01b912108f20a940fa96c9155e018c17a85c3095212ac3cc870b05f209a418182f3061a08b4187861b05060cec7eb83e0867743c4138839f01290c3e15293250a7e4bcc2a083e8861b07d401b9121212e3a6411d833b099e151c39a86b904e23222181c2f904d207d4152803714aa44a418883f9078611041e3823b078a112455042f9854a00dc8929063061e0c5422482df07aa0f0c98c8aa123dd0bd601b847906060be43cc830d05ea0bdc25b430d83ea0a9401b912520c611241bf80e5244d0be616f82a50d1643bc17a82f920c60db48d9430383ea0a94890847914aa44a4acd91af08e60c0c186849d089215442a983cf0e7d127601b9097047646fc2bf9558861b0a9401b912520c611242bf855086071a2c877830d06064c7a186c2a5006e4484831830d154a3f2a031c03703ea2abc238849f093a12848f79129235e0b3c0318a1105e64c7c1d392f51c2d018e0fa82a5006e4494831831508920db4031837e87ff0f640d381238b6e122c2899035006e448423c82a503ea10643e989eb09ba425c923812305be0b74a91804b20c600741b692270c8d048e245847924ee16dc289903514aa048c1e7904921e21d441ff868b2a4656d21eec5c32cbd0f6e2db848b0a2611e40fa927708ea263c07a84e31fb61a8492389bb0e7e0f6c1ee906287b30f6425385cc87b3175c1ec88028baf175c1ec846102361d3a2ebc3d90bae1d3e8f1928b1be9175e34780970b86122c289903508c2436411f84cf224e1d3c41d85848a63199c5a443d984d602cc01781a701f31184008929b040223bc2b5401f807e02a407c85d7003e14c41ec86cda3c634da298c1a7003e14c469881031b7236dc6988255016e09d4a6445318a621ad47f596a51bed1ad68f18de08a63350469b85311a69007e00f85d79b6e5abc698401f803e0f640294579a31a48921ecc103298a5a8c62c4053808211e422e884910fe531469f81850af20f6200fc01f1b6e370cb528d30803f007c0208c590bae040c012918d00a5175e02085df1a7e13642f481850b3a1a2c2e18abd24b62fd200fc5b70916144c00f85d70d6a177c012887d244904c638781308d6b01042f480252bd21eec91245e99a82350c22e85e70dd61ec200fc0410b6e122c28985d7003e177c012887d2181177e32f8d40803f04643458479091616dc2eb95e90f7622242899035210e1f4c2fc85510d9a4e9c00f92251a82179c27945d7a4f234d207cc03f0152177c07c44a798c6317c2c340f98d6a36e46db87791b8619ac6318c5f08c208fc70185d70bde17a407c84cf094e47ea3bcc5e704ae19ac6318c5f122637042c3c779047d14c612b866b052a161c00085308b0f095c16a866b052a161a401d28b23c653146fa46b5847e380c26784d10d6a17a48f1928b00ba31cc6fa848b23f51ad611f803108c211e41dc86b50d4e478c94587791be91ec642587b30c0d19d6059868908f2098613082148bbf177c01f45af8d1225a2130c461047e151c25c41e194f237a201fc0a90c861ec401f92790f9100fe17181e103fe190c33a8807100601343bb87f10cbe444c2d7884b109a0b6416b94230f661f742f086090c0e)) (q (ReplayFast.packedGroup 6 0x3c00b80a10a4e02a409f96a904c235da09fc0b50b8a04fc0b68431206207a45c0934502fa57c4029413f84c2037c8898111932e2112050c52701520284a578770821700a408540a1814201f4b54878b105e599402f808a814300a414e81552cca1e2c01d88091f1d005e29380a9002e532c6b54017802e444c422884d1a161f740508111004e532c1c6808e822302d42e2816d0862588c0f440a1a22621343ee87c510961ecc0208017016a171414780a1027e1a242138f89097246b42f0941f089213cc33391051b0d028605a85c502da10c481881e901ce04440be83752bae028209fd4cb0722361200bd4cb0d81003e29380a9001e005c09f8527015200a40bf8e030bc2507c0f782d50cd6095c170843883df08fc230805d19a6161ca59819b94f23b2a0bfd1e30e5104fe02885c5016211840fd84b902fe05b409f417f8f5e014411f80b11bfa52cc70184610b8a12e4018817f0c761a143cc88c682ff01442e2846108fe02c425c80971c0612ec0fd8031059a0ee46fc86a70bb6462c1458287243a05840c7838f002227ec0849644802f005c036805102da1714058846103f612e409fc94f2c01005e23f801700da014409f85c50162118470194f50c7212e209fc051016237f48f18e8306463bba00bc47f059a24f40368051002e171405884611c0608fc6fe94f5097237e4a5990f10f2a231a036d1e31d6d005e23f803100a2171405884611c0612ec1dc8df92139003e007813f02fe312429380a905c604a4036847f0062066c05984611c060ee42ed859f002e40320cdc2610ee101b623f80310a3202bc03683b103de1e6434684310ad21464036875904c2066a101c5e7122d066e1cb877a82ff04fc00785270152080c29380a90336143c33a803100fa0a74195847f06de0aac0bf87268337143c0b0819b00fa0a741154247853a0584115c155148d080e101847f006208ac05984611c0608fc6fe83b90bc2507ca5985db0b3e403401c8247154e0d4a123ca791dcd08ae41b96650ee1080e287803102c2066c03e802901060554195804122262114533941f04f617f412883e314ca28ec0618202827f003c29380a9027e0b8c094822b0e760b0412382a9030a1a24a8242a985821cec23f82e302521e5c27b85e106de25a4393865d007d091e057833c845708ac123426180820a844e44247828e022cb328771016637f41918ee6845705b4057847f0052022cb3281a1042f11847018211a83e29ea0d0c709018e444c50588450f021f8417585bb099642cc818413f801e149c054813f02e20684059847908c2143c108868904c108460a3808b2cca037c0a19648827f04fc0d041b58ff21b1404a86670dd6166c605413f8b8a02bc2308e03047e37f40cd95cb28fa12e426594b30a9e04cc3db868903a237e43a98543012a03dc01496651d6a04fc7a541a180fa022c14e8029238a444a0bfc7990dd62c72007c2e30252149c05481a1015e003c28c817f00da06d42e28479083e07be018846107721a9c29441b582fe1a5c02f400f801e05b40da80af00621184701821d0373022c53d41b58e0a10c4057847f067a444c1918783108a1b5497a8d0b075a281c167868d051e0c420d0c6ab01661aac01884611c0608fc6fe821d05f23afa0bfc1610336058428c807d004e05540189113108a342c0b7878323261b243cc86eb066e2a62007c17f001e066e2e280af08c2380c0fd84b92b9658040d086ad2691003e04580270e0a031c03e808308fe01048898323108a1b54685800f0b7614b40b781ef0f06185c155888e82ff05fc23c85c5015e00c42308e03047e37f425c95cb28fa133c2a784df0d121edc1dc8df903a21a9c3a985290a860d544fe8f0882ff009c38280c700fa1a5c09980af0106010488988450646342c00786d503de144c2dd816f0f06185c8ee82ab02fe29aca80417f88fe00c430b82ab0b56223c33e918882df0a8c04741658152003400f411d93c2276c1ce89d88123024413640a581fa243a006c0570019016612f849480af05940528059023a00cc02b8aff059206d48f885f32d921b7c1ae84ad0f35015e0b2816f034e0164a368033055e5b2408680fd00ae35346aa829913b905be052805924f2352a0b2c0a500b242b408ec1dd0f2206d434883a128da01f43c881b50c820a6433584d7055e507c5a240a5a7d2016405292790c9101668f18059023a4fa4243954124f2052e9318d5c823b01641d08059034e121c519810d02ca0aec019858908c64a64b64819b2786178432f854900c7213c5de84f913fd01668f18487042e42b4243905302ca04e2006c05900c6069c08e816f029605fc12b96a90cd600d4a378d4d001a103c178881710363dcc43c8d050c12354c0fb851309165ad46aa417fad5e352a0b7c1dd0c9202fc9ac866b08ad052e08e8d4905ea38ea08ec11d006a05fc33582570296029c9e28dfd08c2380c0b7837b0bc208744898b6906561fe20a5c2570cd600d424381b9059601f4207829102960cac015821105e106e612b866b006a19042f3860911162244a378fe9100a207c115807c82ff077405393c5269a37f40998e1d1ca6393a08ec663014e4f149a68dfd0266386c7298e4280c7016401a8063023a05fc9ac411d80c600d408e817f8f26478c0bf81b902ca5aa49458c4d13d6363a0dcc0412d52) (q (ReplayFast.packedGroup 6 0x2b543428fc11a861d2c58042cb81060a542f38dfe80e3007c2308e03047e00c4369941f29660acc16a859905961724a6e82bb0c2e01c4251848e85971b4c05884b90976025c3428f9f0c761edc084822709a6130c122929b00f2210c211923712910ace9b38bb484a337846f482511a6a22f43eb8847298d0786a0f81e08223028472c803f05660b2c18081112d524444014848b1cb25ad428f8d5d22162c9a180c11123ae444472c94af1b21044672c91d702210b2e35a96a91cb21b32159c00f003e0accb5491111b190ace77693411b0104fe0ab933c807f00fc050800f027d098634482ab04c103866d7850701c1099e28394b484cb369c9fc8daa84c302d42e4843b06d24b12111d0870bf104fe1718129027e0acc13291d7016a1a24a4a82610446055c0149113092221144258daf1a161ecc1334261a22621144268d0b0fba454c147826100424a4c7be426184c2360a132c477016a0c04118830b04ca0b2c18186610dd61c644d7949b13610c2e05a85c908760da41898315059e0a3c18580292226014c422817d1a1656ca185d2f50607475c6c24301816a1a2c1328301061625f2180c4a90601099688988451096213468587b30f8a237413295cf1b610c0616586eb0b4e0be452e899c85f3301c2fc85fd0d6634341ad8b8109c60dfa165d1d71b0d0ace1718129027e02d42cc8e5908c2380c11f80310d12572ca3e93cd043a132c11381150b2214a421483471f861d4c15987530c3a444c4228bd316d22e3c0ab8567209e0cb419486f90a750ace1598f0904c3055c248413f85960be4b5482cb04c20be4a4a8c571b4e0c8c6b19635250216846cb829d065604fa17fcda7283a36aa130c2f92d5209846d442f9a996360217ad2f51b510bb607f8404859711dc05a85991cb2118411f80310d12572ca3e83f5044e0454a5985290ea610a453c82b31e910aa688984d92d61088e34480b5292a172421d83690556169201fc0a1003e0aa401f8223292a17542c982cb099a444c26c8849109a21ac3e284fb0dd648a46a142cb816a172421d84cd0b26141c88984d914da21240be886b2cde07aa01fc0a10552003c23d949508c2380c11f80312b960fd42f094b30576199c01f42bb94f23852159c6670ed50aa600782a9014104c69a181310b150aa600f82230b3211dc02080b50106444c42687c5245235042ef85e90c221a2c45382311a7d088e11194951bd2094469a828b81fe0a1e8d8911284a314bc6f44223844634d46f5865f0c22020ca5a896b2d4e14142858749069637242df848b1399088e6f58611010601044538e591bd108363b784150ed1082e37084150f1506d604188512225028605087c3001e1c7c885932e81b306c428587e905fd028600781b500a202ec280802704ea006c050820b041a475c06c420d8ede24ec379420b8d3e475c36041b5801e0b8c09481b50416083401382510445099e115808e84cb08ac8a94251899a055c04180412226156c422884b109a01f468587e10f66454c89680c70456120430b880f0f3e0054381422b8cce18fa111c2230de600ec07f825b080a0d94167807d0d06218a111c48100620fd4889884b0f66185c155919f0446203c3b186ef0cce2aea111c07d0f42506a106c20b041a009c02080832226055c266855b108a2134248966500fa342c3f6878122a60a3cae98709229e2d44063837d0c1e466c3da420da95e1da2105c69f04161a7c8eb86c102ae13342409113108a212c685904f0f66454c147869f240e1b5434b8617041a1b2439186670dd614ec94b8606841b185c057868708765a442d285c123fa099c7da842b09e21ea2105c157099a009c3c1833900fa52d4903850b0daa574c38241b5801e007c34d96a90369001e0038b8700f906d63e480af099a1a6c01881b509020fd4889884b0f6607bc4c5897d089247ca0f7c65d0d0e1fbc303820b0c160aac1068b4715da2c6a0dac0af0d361fc432f85e70c22020c020884f296a0d4c45387ef0a160a7c3ab843b0f7e01f42e083268223478c6bd40e1a96a36c2022c29d085a1f3c3e5880b0fc60e04483804481ab17149e6404597ba042a00bc32b021613ac070400fa996149c054800f002e06d402280d5022206268f18d6c822309d42e2811102da1ceca8496672c02022c23785050312095c14982b51471062602e8c4d1b1e35740c483a910a504468f19113022206b206acd7b1ad60b5433585c501aa5424b338d8301162f7c6ad40d58b8a11e46be80d5081a10446c3872f0d0a1512022c045007603fc88284050f7a0b3c685802720760224147893d02661912022c02703de52bc6c882d50cd6095c14992a305da05f440c8045238507be6bd84151b0906d601382750176006c05094cb01b31b0437082d50cd60a4c176892710320ad4685842d00f9028600d82750d22088c4988e5b0cbe03aa00bc0a1001e005c06c96a9002e149c05481b50b5e35bc1958d6f053a04fa0dac689090a171405a9495263a107c23784710e82444c4228d0b085a06d209fc2ab2c6a507c8f28b1a81b30284007801705c604a429380a9092e00a409f803b1f1e03fc3de8d0b0fc210b403e816d058210c439d83e9064a0f94132808b0006036426580c7104e0cd209fc48508c6444c42587b306de0aac37486670dd6182c427820b1662094c5768ac48143) (ReplayFast.packedGroup 6 0x81405a8449033610c40d0826912720dfc2e284a92c9a03d20d0c1f5054a02d483195b9066212a449c837e83370a94141813503ea2abc05a817904d2098c116893906fe1714254874301ea0b3c8948a552b360c44239842903b24c6c1da818f1a1104d62e4843b0d1604d49474179854a418cb078fcb2ca20dfa09fc1f5054a081403280b508ee00dc2df848b046249dc34582a9093203a42188d1525ae1d5407a82cf22524074239898f04d2542c2c540f585da0bd2074d18b02f2263c07780f5003a326402583930499032e0fa82a5016a11dc01b90d9224a425c11d827b06ee46fc21887351a2a02743ad80cb01b20b3c17b82ed04ca171421a40d983ea345421882a5016a29549b483110792069425481e88197172434591b2813b46fc39a86d7016a16fc11884350d160bdc26982072251019601b8e5900c71184701823f0bea09ac05a801113f615ac21884250a521aa41138ff90b8a4ca407481e880a700fc007805300a202ec028806523ae018a032c051006e019411b8021041a1a44028809d03da1e64a2a80eb030e197c88a409d80fa027416a819f1061027607580ff05464342032c05100c708dc013820a80a7003c10282e3025200fc007805308c60b8c09480370106444c424884d10fe1f740318065013a1e2c3c0912f09b25a9c28385930ca615ca04ec0410106184445380ca80cb0194a65878a80cb444c42687dd1096225402086110cbe52d432a80650ebe15bc04e40658cbe118c020912108fe5afc2f085ed283e0d4c4278bcd05461b9c346806500f9018e23180370aba018c06591d70f15032e889884b112a21147f482e30c224bd432f94b501b20b6432a850900fa0ae421896c9171e2f34346875d0e9a230c1a04063a22621343e280410196018c32f91050f15032e88286f280c7118c01b847f2d7e16ec22885e1283e213c5de806309da541c5da405380a6444c422904f01961e040cd813f0ed1066e88988450fda1e048e9870909b2204c01b851902c2063c27282a506c65b2454540d98c22197c15190d280a7444c4228d0b04d602bc01b80cb102603643b49153051e1444167805302fa09ac05782dd05be3e5c7b18529086e07aca0085c12bf503660658027102602bc23f85130b760a1404581a1015e0a943c696070a65032e05792f5059e139a01fc00f007e032c06c8131949208da06cc0cb003e04c406c8041010606a44fb8df4826339641c340d9a3c637da065c205003e066c065822f026202d406c422f81960ae40cd804d016a11dc29385bf04621a2c37280d9045e385a06cd11325ea213416787c5203a094c84540cb8336032c06c81318516384a06cc61101065a9c88992f50ff22114167904f054a160c94784228197066c05a84770a4e00dc2df848b04621a2c3a183f501b2037c70b871d019504660c9851f0261036608c8527054a07d493b82a9104a05e437e918b210e40d44c7882d01b212fc39084cd1509036606c8dca8553064c28f943d1255066e293819b05720be4154803708ee0fd421882b902321184701823f04d63db4477823d2b9617d47cf8227022a52cc42192a108020aec39e83e508be150a17cc0b508ee149c2df8e5904621a2c6a186e5045f169c37582f8833700dc0cd822f055334fc1338d40845f02d42308574833702d423b85270b7e39641188d411a721a2c3908d430e860fd4065c5a7181100fe007803f00a219fc05d87c905aa19ac12f82370d22252c3288930807f007c01f82050eae141ca5a87f0807f081401f406d8a3e032c559403f8fe2197c308801f222652d497a88451096141428582cf209e225415287bf1f724da432a819308e201f43a4858b0b22160a007c06d007e0284007822f06160bf40cd830d065a11ec154430f8c2e58d415584c685530c4c2c9850722260c3c0da82a9108a183c3a58d0b1af24cdc4078d6e86275aa46ba430d86160bf4189819b88c2380c11f941f2966066c186432988c211ec34480b3030a12e4238880f0b9d066e11f94b308c211ec0cd86890166061425c84710b9e203c8898bb5108a136468593370ff10c3653c8ee285fb3af417e852f1d7d0c2e18583290619066e888819a86531664194430da95e3b92185cebd1d82099c75f422f80da00fc0508dd1061614bc6ed41cd9dca3cc4764406d839a028401f800f00da0c34189822f065b5aa40c4422f86521a2424582e30252444c422884d1a161f1499b88dd1ade310c160822e865352bc8eb8d7686275aa46b9430d80da3af417ed1d71ad501b603682fd222208fc70186d319a604a423b848b1a52208423a806b0a0a52d476642fd891606142cc406d85fa02cc03642fd9c0617842308477091612cc25a85bd0cba213c3758ec2839b028401f8dd105fa374c16a866b039a3fac69941cd88c2380c2f0830d27960732186d2f51bb90bf617e830bad5234ca17ec477091602cc2308e03096612d42f085bd0cba07360e6884e82231a141184071aba6357201fd1e3001e028401f811100e20bf4185920906190c3e0da82a92226194c204430da3ae363a185c0b108c2380c11f80310b32087436983010dde1fcc0c3430394f23bba180c6852b810bf677682512d523632128cf1d01620bf2038c251003e01c413a96a91a7e34dc283859305aa095c33582cb1a820c042e48d430e960aa2180cd3f15fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4fe00c8d3301fa133469a810d0a4e35040608d430d16350469a85df141e179c686916d144d04ae05982e30252149c00c84771c0608fc230803f0da6132c1138d0d022a134c00785f701c6130c26081850d12122c25c832903c2173c0bd91e5029a16a401882ab042a1c4c3ce853b06220c5443882df032e1f8c023934b003a04ac14083a516aa372a050c01b0032028408686c10f921b8c07e80350b5213340a680cf00fa16342b187e30f161ff44388617056e14ec8cf833f2a6e0ecc13640cf8dc62f2418c86fe8143149c01880a11bf61204007869b07ea16a4266814d22262114425904f0f6614ec0f7821a814349843f89261001e1a6c26680fd029a0282060c14d0c22198438c928710ea21c480387e32c22189c1078002814301044e4865f2226179c422884b0fc21ecc00182090c11006e00f81651a1e006a01fcdfb00f5006e00f92610de500660d380c1034e006400d80a11f5200fa050c01b0032069c007807f8156429a00dc19b0032006c09f803312a203ac00c401b8036066c0d380a100320adc028807f0936205403e94550e562a0437b401b83360144067801900fe1f243a386e105aa006c909815d09fe1bfa00dc01900a21b843608035164601f4148832b006a185c15b801b04ea0e6a098c02f01d7185c15891b4819f069c05480c1810e00fa00cc131034e04fc04380a90032030403f80351e2203ac0ca81a128aa033a0d0d4551e4506566b38f5f1b59063e0b482bf261904d63f180f08263006409f80ab15e60a3c01a8f11044a069c04380a9018201fc0758131026a097c3114135835a197c0d04131aa4a52d2075c0190c4204fa067cf5f1d29030609f8019220602c404fcf530b3100ee14d89a28033066c09881a7027e021c054807f018200ec162807d28aa03ac16a87470f16184467488930d22215c04f8018807701fc07581a7027e021c05480cf039e22f43ea8fe9007633a43c18291091903ae32e866f0031033e0d3813f010e02a403f87470f161b0428382ca818304fc0cd81a7010e02a4293807f0e5603ac2c986910182197c3ae874b0b961c3203fc135027e065424480cf091602ac0c7830900fe185c15b89b92315078e26681b124aa14ea067c195027e033c0b4908e819f078ca2a81e305aa04fc0ca813500fa0b8c0d380870152149c266815903da1bfc0c9851f02ba41d440a812b242609f406786c114b60cac26986d714b107b601a82e30912149c08b896307ea09d4231801b15cd078e09a813f032a078c01d81a7010e02a40f69047237a1bda0f6c1e303621f943e0910503c746f437041a58186329a0cac1a7027e021c0548135032a0694055847d0352089457980df28aa00d488988450fc220141578d8526e20a220edcce90e4233fa0d2c195027e06940e7ccbd00f9072616a86110cca2824315947105de107446183f0834b51540d3813f010e02a409a878b179633a20d0c6110e420f4c315418f8b7e02ac0c9851f02ba063c64c4195a99606520cdd15d027d065609f8135032a02ac7a98225027e04d40ca80ab0336456c6c8419b827e04d40ca86211af6240c1014195a2ba1b820bcc5eb046a15eca8940d98c2e49dc23380d8827f069c01f41359cb204c60d3803f20ee0142051c2950145044601b874481e3008c96340ef8b5213f2074c02f0391001633b800481cb055c3ec40e1890a155206cc2b1078100661718018819707e453540718912113202ac5e10f35014e31e81f0809711ec088403f801e00fc0298055009501a632f81da8097012c098803700d21e4c8f180710196475c31240cb9b22363c1338d8c80e3532c6c88c4d1b1e444c19188451aba342c0e7811f035901a601b81f5155e11dc05884611c0608fc83885e10bea507c37a85b5044e045426986b70986007403880391086450403485c9272a1a3c0c38753096a09c423883fb07f240a2034c4b90cba01a2038d1e304a101a65da92b5109d012e2df8e59009608dc8eb91e31b22197c6c881db004e01c419c81ac80973964025823708ee122c72c803724ee18940ca83db12361d52025ce59046e396401b879300d207d472c848b0b7e11dc01b86252242144c04e90350aa61544992841928fe4b7c099844509ba008401d918102fa3ffc077801d0096093414794c3011d027628982ac80d33964245847700d2425c2f091e3008236446c6843f00ce0d4a034d1e3189a1f4c6c6405580a600fc00782e302520152032c7070e79018ea6e8f9f212d01560fa82a5040a019423b8037013a2abc0318055212e11442fa8283026a032c072837f0952475c29880e080ab018c01b81f5054a5b2429380b508ee04541138d0d105a1a842618055089225f202ac03703ea00742938115054a081405a90d9224a3b5c1de823b1162094c03484311a2a012c06c81350eb203c417b873d03c609c4099805501c1018e01b8062813b07d4152820500ca149c05a8477006e16fc2458e59046249dc32e868b055203a437284311a2a1d5404e90971faa05e48eb813e82f3169c300413f9b62076c6b4409d816a51040fa82a50892449404e823a81eb1abc2a840e584d2087c49c40cb816a06840bc406583ea0a9403280b5006e032c141813f155e04d407a90e90336039449c93f704d2418a0cdc7b70b8a04543a982ff01fe238a07ac1f5006e2abc15282830bea) (ReplayFast.packedGroup 6 0x3be2d480ee82ef05dcaee40c38cb6190c0ee84cd02ae009c10586710b5203f4997936103561f2c3e685050e2e1f8c8288f0f03762d64061420b8cb6190c0ab84cd00a2192407f820a8437141418f9526842f16a40d5420f8cbe18aa106c13f21c9082e5ab932e841309541694207807a0d92101c66519d2103c99a41f9aa8e4a1a0f6d0cd0129028e20787210145079e3a1844316a6025438c867b219e2e720f0cb53110904be0b38389025d073624081e68393097c1b84121899a04840d841a9899a08e20cac0b5046106260ab84cd1f26454a036c19305c604a40364183a03e1c6c03e417f816241b20adc4df180105362cd90fe80bb11f47a982af00ba2ccc2568b4c8297101c5ed413f8b5213340a687bd0f82413c3f090510a76000c1d790ea822311e41ee40f985c61a4448440a38cee028a04fc49b00f902662db851321225172049c6eb1441020e80c928680bb1c1c0884045899a053407e8044807f4fa401f405b80ca3092022d6530e024a1a020c7210e3204fa00dc0b31bf900667e3808c801f478c020804500b602a4043800f2996006c00c8729149235b2020d1e30032006ca65804500b602a40438093010608fc70185e1039a133c00785ed0bea01746698ecd0d7201040f6835280b7011400d8019013e016c04c82b7281605fa071c03324260b249f786dd03ea08cc075409f80320114a65801b0311026602d80450036006404c809f05aa03e4157940b01c504e625d81ee81f3016c04c80f90a4e01ea07cc0190036011402d8099013e0b54071d2f50ee1027e293809f0e51026600c8045299635dc00d81a91ad9024e04c8d6c80b7006c022800f03c20064293805b012605cc02294cb01c6026400d82170105016e022800f0032532c0718099005e006c04181f50a4e380c11f85e10bea17b411384d30d6e130c00e8039009203e402d838911de4da4270852280b7016c6ea40f9808a00641ca83eb00b60d4c6ee40999a6602646bb40e38032006c02280830a4e532c6b68dd302ae038c0b9821681c7006400d80451d9a374c00780270672092c97a40838f861ca404c877080b7149c04182e11f0a1f543ed8d0b1fd2207444a808d02b653fc0e4861122850116022805b01c6292c02294cb003604e48f180f88273478c2d48527003204340228483006a532c00d80fd099a0fd48898287109227fc50e8d8f10d612ac254863305e6061a077cb591e721632071c05b23c60114071800d013f029c04f40e380360114a658d91188e312c308865f22264bd4422884b10920b5c16c904f112a21ac07c85970caa03bc12c85a9029a133407140f9801a363202dd1e3008a006c07e805b0b5205342669113108a413c3f0853b0006006c889884920a204e40de905d075e01f2071c4db0dd61bb429d834309d1016e006876e808b478c02d81f9008a122c23b80e308c20714b5a40e3a996006c00c80b7021a03f40a588eb0a3e088a022c04523c6007c00d85971be901168f181f901c608fca5984cb0036016c701941f1492118423b82030606009c07e8149008a06b407c8f1d24c6060a07cc0fd0ff5038e8f180e280b7478c02d80f9003d060e749816714f5038e00d94cb2516363a02dc01b00ba07e423b85270b52080c24581951c0608fc01884610b3217d42f68115038a134c2fc80e308ea130c0fa860f003a00e40c18df701fa197c77d805b2b61060e0ff84cb091616a40a8802701fa4cbc1208f670f8e1f340c18f6524a641447c88f7b0b7a53740de853b05ae1b6418b41958b5207e4a65801b0032364408680fd0329080e0fc94cb0036080c701823f08c2507ca5980f90565080e69b92091b1d07e68f1801b01f219fa0f8c48b08f60c2430b87eb104201acab941ef8916119a0f6c73500cd078601b85f306cd05962d4810d01fa05920e7c1030b523e0a076c0ed2d9906d6153838a83431a2c17d419b854e5ada095c47b2c6a18d410a40c380fa030c456412381fa47a491740f9a4ae444a00dc0f90036052487a801a81f3532c00d8087001e081400d8087001e066c091801901f235dc308865f004e4bd40da9381059e142c0e78d6e8247066c00d8087001e00640918a490d12310c4328d728247066c00c812b1ae6006c043800f03ea00640cd8d77188600dc171812902464bd46ba8aaf059e0c8c3bf84c9028d04ae00d80870256003a0cdc0190dc6068400d80870335068600c877103421c7c00d80270c22021c007801906724bd40da807d059e142c0e7d369028d068600d8087001e09ac00c8797006e1ddc3b892f522260b3c4228d0b054a1dfc52a90632252047c267885900f9066e102800e8037532c00d4197a24e43620cac65f02cb05945008a1f095623b20b2c65d2b6212a425688e8827f3bf404a40cfa0ba01f2050c48b24ed01ae23b848b104201aa00dc0190036028429380cf27d204ac0868d330b5200dc07e813f040a177a09fc47707ea28a44ff84a9143904ae00c80f9816609ac01780f8819f006c050801902561f2437180fd0b52033c03e80190dc603f408082050f1504060a684cd0b52184439085830202197c43788750756226a095c0191e261f0c0a680fd099a09ac01782a520c60c94001911b0fbd0286054801f27d23c4c00686f28037006c050812b1a1e04fc34480191a66053426685a908ee0854389887b0a75)) (q (ReplayFast.packedGroup 6 0x2b6c5bc860516ed00ae007802b0cc60334b1580c0819b003c93086430056198c017826b0f22196414782a300fa07d483188ef01d63454421801d019a02bc1af80d108da11cc16e84c320ce0f2c1e48559000d033600792610c8600ac33181f5005e1964151807d11de1e4468a8843003a1cd4a1180cd224d0306007861124c2190cb30800f24c2190c0a48022815f0a9c06580c106bd00ae007802324c25a143214023801e19c4057802b0cc6008c76c86428047003c011807d0ce200ac3318fcd0c821f443258075823e1f1c7b987cf112a401c01381550546020430892bb107a197c9af94ab1a0a116480a86550df612f42f185e507ee4562011c00f000e003c33880750046185203ac00f0ce200ac331826b015e56e43ae80e90d1a003c338816d0056198c15c8431015e1ceca8482490e4900ae0078671015e00ac30a80750c8203bc096843105821cec0b69509107e54a41b68724825b003c03a864101de37ec32181ff00fa00c428785ff0f32091c1958b790bfa01240d9407581de003c30a91030c8601d4085c5f100f901d600791030c8600c430a80af086205b403a87990bfe042c3398a9b0ad220e2085c00f0cda00c430e861503fe1e642ff85e70ce6306c26c812d02b501d630e868c8057003c33880ef030e190401180ef03fe01f4287800f01de11fc88186430b8e02bc08f87cb0fc600ac38b816125be59b426584128057047c3e587e30f9e202c30e803108fe0a741958155005607fc06385150ae2005c08590ab16de132c07b8253274201d4096828c830f0f3407741238a4e03be007800681630a6c0774053829a06a4091800f030e144c2458cdb016238b408d85b70d1e014c92394dd1281048e0078cdb016238b40538db9279639440e181110e66387492384cb004e048a0e1c00f295e38ec0d68067029e598c2f084528353003c2978e4e829b003c0d48e4d0312070c0a641d788f602cc135802f057a0c548318fcf0429070e007865b1c06118411f941f038616f42978e668387003c73581b7a9ba1fca0a6c00f0312196c059823f08c211dc25c84b30d16122c73594dd029a399a0d4c189036e06a4007865b038642b46df81d7016238cc0a4800f1436196a0ebc00f1df6196a0e1c00f0cca18440e1865b039f029c77d41c3801e39049548dbe836f06dc0c441bf806211847bb41b7801e19ac32d8ca3194a39a47018a490bc2390412b861700d6244c73341ab801e104409382ef04ae0b3c36e8e408353003c14781890cb6502c6df829705360a4c72b8e69058e39020c4c00f1aa104960c4847480c301847bb824524320494a7b41a5a72654ca0cdc00d015102560d38527012a16b40f341978c22197c4b54189931e06242c2418b8c3a0b8c0d385270e86110c5a990df03d9062628e8f2c82ef21b44499603120e24820bac06b1c0504fe23d86850227185c15a87b8820b42140fe86b8820305749a38ca681df02347ae8f3681d707d4152943d005e167c171812909a9030e23c855081830b7c0df4071aaee26cc2068fd10c9e1d92036c6132a41008e21d80af08fe05b42e3966d271a10fc1d8873303d2520428b92ef0f49005639a8196800f196c0388007002a13d448e81d70c921c5c33884cd01fe008c10b4015800e01c432d801524c201f432087210c9203fc011806d020219c2036c1590316044c38b81a90cc5005632d807d02b213340388007058646f46fd86710c9204342d480fd027e422c785825304b61f8433188670be62d6c1c184471449001e03886590f22196c32184cd004e001c0618031002a19c42d480fd03561c5c03686410182070c33140c1804e13342d480fd03561c5c0ab80c1054218548a9818908661f2c38987e300060c940cd406d8cb6190c01384cd002a19c42d480fd03561c5c0618031000e055c038848107ea481c336851f0582120430b96b5077e467c40785810dde03aa00ac0c3000e190c03887910cb6005432080ef0a0e142c336871700da041433140ef810248f4331823d059e4aecabc88a0802b01c4003865b0c8619643c880ef04ee005438b40ef8902169c5ca86148187001c1ca8643004e196c266807105c6192407f80c30ce202e408685a925b6073c0d59209048223a43e587cd06c2174c3f190510eba3c3c7b580c50835030e003865b0c86055c266808100e21e4406186410c2203bc38b81050cc601b493e866c820b0a84b4b95d30cd903be0db8648818701c406196a90c91001e32180710cb601f407786710b52001c320872105460622003c0710cb6190c26680ef0ce203f4003866302ae05ec919826b006e0af42f992412d92112c48240ef80fa190c013865b01de0ce432040ef80fa196c266864301de03fc3248fcd0ab6198a077c65b0c861334061800780fa4cdc795800681d717fc60340cf8542179c50940c3840a198a038c65b03ba030c26681770ce216a403880cf02ee19c401a81dd087a03aa038c0c30cb605dc33885a9099a1c5c042850b00e21904a9f935f10d901c6061865b02ee19c426681dd01de19ac08286150e621c5c4b180710cc617845aa82570c121ecc3f340ef8ce2196c03e817501de484c331417783ba014432481770e2e05741378641013e13340ac8ce903b6225c28387e30cda0694078417780a219240e481dc819f19040bb80ce81d701f407780eb0cc5) (q (ReplayFast.packedGroup 6 0x18742be807a801700340a640018cca18440009149059e002c00f85e100664ee415781f518de408c833823b079246fa00fc6110cca00048a4845d10961ecc4228fe90c120b947b8400b8cca000422e884b0f662b040f3884d0f8a002c30485e11c06422c007400b83ce097c0e782628003199430e82e3007200f400f800103ce098c01a940b278a4f9c0538e0308c201e403b821d037e18dc6fc8bcd06ea0d5412194f700c24312000c0010016095c2f3880d0321007e01990170cca0abc0fa96c9003a007c02b805ba816001a02bc033019a3d6c05584ad0956096460280570b52053200fc2af006618741718b2d179a0a643488f5b014e09a413293c30986005200dc0c10036029401b81f5003e00e401e801d0496380c11f85f52279007e02d82470036012c11a86650c22007c22e9149108a0b3c7f48b5119d20a1c9b4826e80b7030402d868b00ca16f4245804b046a007c23b81a1096e118405a865f04960b1c2d481030745019600f804b046a006c119850709b200dc32f8d05108a55e446b88d5088e2aba02dc04b046a007c06082490b4e016c119850709b21d2c190857308ee092c42a846102ed016e060848b0492012c11a866104921bac052801f0b4e012c11a87190036030423b8063010617d402d80650295020e23b909721b2028c25480831821028e6058c250e0e4e52041c6cf00c9012e00d8083006e17cc02540838182006c34481d72996092a025c3670035009625684af1781006e00d823309b20774060801f0452164c283824b2d4a096cb518321046a040c1248685058e1724130824704ea19ac57e401b8036091c01281dd0182095c00f866b0096092cb5293db046a212c09f87b3281a0922025c2470cd6030423b80bd048a396411f846120160b1c369941f1a5216a45de8bcd00d621da00dc04b0036092a025c04b058e5abc0ee401b8182122c23b8185003608fc230900b046a507c00f86d3034237e4124873d17a1009600f84cd0049012e0609495053e08d2012c26f0182122c23b81dd0106091c148802500960b1c0a980dd0496118480584b30bc2028c2de823503f20922051c0c108ee118425a8031201618ec10e8b2c809707741378083048e0a4406084771cb25104118824b0cba09d412a80a3046a012c12493db0b4e104438e86eb0aca212a051c61d0bce0b345658449158d009613780c10146396412581dd0106091c0129242814709bc0418247018211dc16380b7081e118480580a3046a4f2c7cf824908861bac5c940a381460772041c1dd01820b7411a8083016602d412582c7004a42c42d488732bb9020e16e82350182122c23b829f058e020c124868b20ad0a7e06081dd1cb25a94125408383ba0a7c0a9808285bb0304245818504965aa40ee40a58a4e007a048c007045a079c039810d014a0a7c04840838106584216cc6d30d950b5e00380cc85ab103c12a82f118462062169c713016107de35e807c801f003c0fb42d1801e17fa165c00f195d0b260078838858f003c6da42c5801e38a2161c00f1aa90afe0078e68857b003c71142bb801e1e420c6c00f03190ace0078e50855b003c71b42a9801e3932146c00f1a950a2e0078c968513003c70f4287801e36ca142c00f1c390a060078d4484fb003c38b427b801e386a138c00f1c4909be0078dba84db003c72b426b801e38ea134c00f1a99099e0078c3484cb003c61b4263801e352212cc00f1a8d09460078e38849b003c716424b801e34c2124c00f1b89091e0078db8848b003c6314239801e389a11bc00f1cd508d60078dc28467003c6e0422f801e38ba116c00f0ce1088e0078e4e842f003c71a4215801e19b2105c00f1aa507f60078e6683db003c73641e9801e39ba0f3c00f0cc507760078db683b7003c72241c3801e38aa0d9c00f1c8d06a60078e40830f003c738415b801e355a09bc00f1c8504c6007865a825b003c619410f801e329207cc00f192103ae0078cac81d3003c65140d1801e1962066c00f0c9103060078642817b003c62f4073801e1902037c00f195501460078614805f003c6184023801e0772003c0ef001e00bc00380510ce2008c321806f00fa053c0ee8297081e009c07e808f0f961f343f190512a6e4edc2ce86150cda319426583810262198a017c00f000e014433880230c8601bc03e814f03ba0a5c20780bd0c8202343e7900701fa19947b883070bc2094c017876101f100be49b88e1059a00bc0fa908904020ccc7fd406f801e001c02880230c8619c40ee806f0e2e04dc013847f00e6003c07e87c70f961f347b087e320a2395491793b70cda132c30a85132ab901ce00780070046190c0ee879127ae0edc320831d0cc501be007800700a2008c05e86430057003c0b3867103ba03f40a488d92a7a043ca42836b06ea240447b841705d2185447d87332b09008e007800700a219c4091800d0cb5001e007802b0c82008c3c88659000e1ddc33180fd018201f4160873b09ee507c03783cd1f3e17fc515834d179e2de4039968e80df003c0158641000e1964060807d05821e4439d84f7283e17bc01180fd13ba2cb4039806f0bba589c2ff8b468183003c01180fd0056190400387910eee198c01892610c8619641ca829d06561e8406083fd0996184c1c082d10fc2185443382f2818317bca0f8b6913da2c6c03985dd0c76) (ReplayFast.packedGroup 6 0x5aa406640858036034415d86610c2202142f8807d05d60a9c26784d10209021600d8007019a0084011829b026a060a037c5bf010a11e40508099068a0d3c351809700de1bc43aa8231074e072ca2e40998b7e11e42458513024a028481a94c513d605b407a84e301320d5c3aa408588ee08dc2df848b0086034c15f80e9010a0534078800100365aac0cb93db2d4a14143a488450352162c3f68a5502fa0df4a5140f1829a034c15f82a90002535400d40e9857a574c13680010be2006a06cc0c701e1034e05085bf0916010ca7e8617104207bc15e814d05521b740d48257046e002c00d82930052185c08780e9009a09d4069826d056a29dc0828ac90e6e193456887550d8e1aea069c6810016006c58a8f990355010e16781270086122c2df80a101a603a40878237027211cc28d813b057e53f4154814d0cde0134328813d0352036415881f502f104f60059027003504ee093804301a604e428f82bd010a1414b55814c8273049c02180d3046e122c16784750c1e185c15f8661228e0532069c0a10b7e122c28994c508ea049413f80d312ba4a8409c84bf05d603d209cd4c50e22122ca2e81c10d1e4c7207ac6af0281034e05082e305be04a43aa848b0b7e144c81a94c513d6027404c816d01e9010e09382cf000e04c402880cd001a006c021866701a601f4a8480730c22451a069c66701a617c403940d3800e03341558205049e079c12d829d168a0bdc5664043800e033400d802100a2008c05d813501a601f413e8b150f9e20743378042826b001c06680210b76144c0b695090aae01cc389867b0279049e234846b08da11dc992813081c704d43e540e18b4e078a06ec15b0e96082a05fc00b01be056415f40b9800e02e205ec48b0a5e07a2035c00100d501b6146865d05ae11dc036820b0916336c25981890b7a142c09d815b19761c640d7824a80db0b5c4528001049501ae00582c28097012c105848b176201b40c4804b041652542df80bd027e02f4146815b0b4e056c37580a304ca04b424089630c2e0ad403582630c9a0a4ca4d8b3e817b0a04051828d04ca04b4134829712c6098cb4982570f9e207405e812702b502f630b806b09021a14a8c872d03e101b602594c50415012e240855d009601b423780bd031217140b094f525be464c7e894b309b22fe40ad40bda412028a036c04b2d6a1464132812d2502148423984810312028c2ae9697099a0a3c1c2864d02b61c2ca4d93c90e961bac5f9404b817a06242e28281009609a4051815500da0a34132812d017e1a14060866b0e5e12040f981d50ee60864966846f05b1030639786850b8a120418084b708de1d9c22480e0817f056c208859b0dd61a043a587892d0e233a05ec0a3009609a4140815500da0a3414b9697014501b6240868900da06242c980a30a1a020468286b1108901b634480b5014609942ae84810b8a4c74432847104c60a741e682ab02b60f9c36289868097012c09480bd051a09940c4868900da0cd205ec0a30502164c13b404b890202f405f804b029902fe2e28fe08097002c025808b017e098c8db84cb240d02fe00587ff009502f605e868502b61d2c237855d0902002c02586eb0b3648240a685c5116e537430140bd84ca11cc2ae80bd0a4e14942ae866b05b617e41e840bd890204b40c4873b128902b60d381491389029692384cb0841028e005824a813f04cc1694091a3f215ca041c0812d5501feb5481c280f7197c80a40618016007c0f6400f8bc2380c007400b806646ec03082b700b600cc03d8af3015619ac12c800b02ca096203dc0e3006601fcb5492790385018603080e304d5018615b805b2d520a3202bc527010e066a019c123001b007c039813100664b5400640338262007c039800726b100b628596aa803f0004019802d03ce007c02b83a1026100ce00080ef000200b40f3803322320036006822c805b00040168023003e015c09880cd221e08b407d8035154601f419581ff06f61874086809111bd015e0008122805b0004091802d010e02a2016c2950cca0b8c00f8001019a069c05f802d0262270c03e803505aa4a2413e402d8002007c06682e304aa0a54101809e80030004016801f1a1e5a94146402d80ae007c030866500ae069c016801f02c9018693c806080f302b448e854a80ef49344364061851a4fa41314057805a11f400f8057006a3c4412c807703864fa4645824d00c208ba03bc05720ba015c01a8f1100ee343c126407780ae00d4788822f003e0964016847d0411015e016805700ca149c03c80ab00ee0894055915b035901e612680ad0a9501de01687210c2202ac579828f041e00b4285808526be224a032cd0f0509015e016801f00ae0a040a380ab044a0a24030cce9249a224a02bc057005a142c042801f2d56096202bc02d003e02ac02b822504d200147a9826280af00b428580852d5500b668780870152003400082a8803f498402b800708c22bd42f093c309964f14099805b051e11f4053804d0c22007c02981ad0e4218b444c8f910a7214ec28585070b220a1409c8222803f001c856806100ae001c2308af50bc24f0c26593c50266016c147847d014e021c7b888991f22007c016822e80c3013400580070a4e187403d4057a7ce001a01cc2230d1607a2016c0a90e4214ec8b58591275a085a00fc007005a)))) (q (q (ReplayFast.packedGroup 6 0x82c00785930312001400d86110cbe01149548262808b003c16b80450d160094105859d1306096416780b52cfa4c72007c04b001e06243908269054e0114219871305ae1a2c002801b004a082c32f805d0b9209640a8966504c600dc0fa96c9155e0f4202ec7a700d21eaa007c05d00961c4c16b80450d16001400d80810b86184432f882b200e01ac13482a329562cf4152800e80d7009416b80450d16170c21982a72afe1e9c034c36d06910176025871305ae011434580250416141c2868189050211e42e194f504b2043432f909880970114012820b000a006c16b804b08ca141c28681890502044432f82690546009caf1404b800a006c025805d02ae062202ec2d7008a1a2c002801b0102170c308865f181a1ccc4158269200e0a8c315404b85ae01143458005003602040968265009606242e186110cbe59946068a8f04c6153c3fb882a8097001400d8081004a082c29b914b10d901160ad8025041601140c485950e32141c002801b00121bac0258875013614dc86382690116041c12c404b82b6009410580450312165438c8673110203743c3404582b6001400d8081004a082c02282810a1a166c06e861109b20242022c02505ae056c02280dd08f2082c002801b0b361bac025825900ba128c38580fd021a05242f889c702ce09a202ec0fd021a28843278a228097056c105859b01ba146416b8479016a17140b092df2966116cb0940458ce6009410582d7008a09642e28784808b19cc002801b008a059c2f88268808b0014056801a8053001400d80810502057c2868576804b00a40c4800104b20b5c01285bd0d16001400d84770cbe52bc2d48263006e0fd4602402985ae00942de868b000a006c096848b08f2144c843809d248e17e4399865f295e09a413182a3054a2d12012c005003604b4000825905ae122c0ad8025031216dc04e9247021a17c42d980fd04d21ce43778092804b056c000804504b10026419800904c5005e012835880130b5c00b868508f600240898268802f001400d800903fe09a400b80dd00520a3413a829304ae0ad41098ad28053056c00b820b001209a416b847b0d120b041f3830f27f1005e0ad800904d2005c0c4802905ae00042458259009605442d686890582086c0954017801209a400b82d70b5e012e0048269014607fc002828d04ea02dc400401780960b5a004c2d700860a74014805d000209640a7808f0f8e1f2c7b987e308b21174004801680bb010c14e8029009609640a796890415010e002801a805b1d2c2cd8b42800b01ac16b4001800201d424580430a4e3964016801b00164664055822515e619741478069051a0b0c13480050e420174131406980ea00b400d80ab1f4a04cc11284770202002c000804300d20acc14281ad0e4201ba034c075005a006c055822508ee0404005804304be01947a981c904f60014144406586e208e2016c075005a3964025918f008500b60168157008500b6016806500020acc010893f011100b6032802d00ea16fc28f848b0326162c3a48196805b168c0218081000200b4142406580ea3964161861100ea3964000828d0cca0a6c02185bf00ca064c0ab84cd004e09cc8a9889f2702056c3e585e104d256ac3f18ab3001e03dc5c08fa323d9019603a8e5900020a3402182810a160a6c04088ba800301d42df848b00865254000806501323964161806b0232006c034828080cb11dc03a4001810a01d405a949505c6122c0218077003611f42fd810100ca149c00080bf030e037c38e80e080ef021403a94950b7e122c021802108ee026408c80a10a16020c0c380df00ee1312050c23906720a22042c075031e006c01080430b7e02d42188327292a11dc04c82310cba02140c382390dd64f6c28581450b4e21144258d0b209e1ecc04785350c0e08ac26585e1212e076a042c0750b7e02d423b8099031e006c021808108620c9c04282b9006e018cb64802d058a169c3758c06810b0214b52827a810b0204016407b8c2201ea03ac123008501be2858120808701d400d800d0086170404280750036121c289816b0aae122ca4c8475012e1e3c30c806f0b0901d602180cd010a11e404c8075075a06b40508e59051a047c92687c6819b034c03980850086001c0668075087e01f408f87cb0fc61f3c80382a302aa11fc01082bb02521704308865f2cca40540f3871325da53d426580d904f9034e03a8023010a0f3402140a180ea0214021847901320284159407581d2034c042804301c611e41d68e59058609a4017c267005e01d2074c0d3010a010c0718479075a097c32b819f01be055402740e3810a010c21f807d01a601cc0aa829b000e013c06640d3810a144c0218c6523265424265813302c2028400380cd04fa01f40108b15018e038a050c08500861cbc2428c6527961a142249518810b028400d8085008604c423b8098810b021415440a18262002c00082be81331a2c0ca4085826239640c48021008611dca6a82bf027e185c13681ef0b620af2037c513091640d44dd84bf1335010e021806f0262003400d8007019a021403995090dba01f410381e6810b021430d869d003616ec02886610c2202640da810a8133187400d8007019a008402880230d2602ec14d899f203e1df43ba871b12de26bc03e842f0de10216028847f010a01cc36e81e7000e) (q (ReplayFast.packedGroup 6 0x48c0988021003200cc00d8215006a079c01788b700fa0a7415583cd042600b4028402f805600841558215024604c400c85c700a21d2c02182d701fe0084242803b007a00ba021c0210066006c0918131059205540fb403d8b8e05b40e981d90a9a01f44f1870f023900be0178a56807700d40f3802b00420064019801b024604c406882bb053a0cd403e4035a36e0082015c02b0046008400c80330036048c098828f052e01f40b6938d0d2a0fca015c02300420064019801b024604c416b802b043204cc027402b842a008c003803301760144337874b0d2a01c2010c033003601cc16b80210056534c011402b80e600cc00d802b00fa00d401d85f100a100ee091813108fe00642e392df04fa0b5c019801b0042050c0b787c7042a1844a8e40358066006c03e82a3024604c423f801905ae008426585f102aa047c07f80510f96171c3f18f6f04fa53d4389807a8057048c098847f0066006c039801905ae0084218802b038e0ec4399938d04fa141426582c9018e03fc06d87df2cca3d840f3914d057257b2015c1230262006415d805f005500be3858fd111c900ae019801b00e601443308123026200640b6843108fe0b2401581e70572018c346883f0cd100ae01996650035006609181310056008c00c807d005e03b413e402f822e00ba00cc033017208b400d8215072a053c00c827d033a06040b888f4803308b4019801b029e001c05c82d70042085409181310a3200d403986110546023c3e380fb007604340408829003254e446d91af0ade23ca00cc17d01e600642af88e6807708b416b82150066006c01080b9029e00d4039861101f60a8c04787c7010200f4414803b02fa068c00c840b0ac223ca01ec007021900ee11680330036053c01a807305460b5c010808f0076085405c800701f61f348288395021a46942b6856f11ce23cc7de91af106900ee11682d7006602e4003922a806b048c098822d006600ac01180070172085416b80fb021a167447483cd0ba100ae019822d0036085416b802b00fa0a5c84f93e4805700ac039812302623124017c033045a0b5c00d8021042a1eb413e402b845a184410a803300360b5c01093d70f8e547413e87cd20a20b8c01582e700f900ae01980b90036048c0158130804b1bac3408016803f11bc06184490ecd004eb5481b2801f532c002400d8012003400080b900020434000822d000a040c61d40098026003c0028009003600bc00f813700420ce43fc865f0c22020401e92bd0a164524b058270803f00bc0098001006a009400280090036003c00980210672007c32f8611010200f495e850b1682452201ac52701de0004007865f02c900be004801b295e003a014c4770961009609b80010385007e3fc8001045d003e00780138012004a007c00f0012006c002801f0b46088c10280050012006c00f96a9026d007e00085a327b621144268d0b0fc21f1496d824d00fe00840ab80ff2116094ca9d400f8012003c0f68013a412006a007c0050012006c010800124920ab2004c00b003e00cc23e800905965aa400240098016007c004815d006602ac0028035001e0acc7a981db04aa002c032400f9f0200ca004c0050012007c00582ad01be00cc002800f1a1e0aca007c0fb0419002600f800b02d2058c11c801f00160ab407d80330a4e06c43f280790f824394159400585ae004c01485c3001e009410580050012096405b810d11f1002616b80130052170c23c802f25be001400d80090586003c146829b140e1f1c012820b05021434040935e8053010c0c44013808a09a400482c3001e0a340ad867b000a0b5c017802508ee0374014803b0312171412c80b700e212a4036845100260a0201dc00905861844007828d0cf6001401d801a80530094105815b000a006c00482c3001e0a3414d808100520624283871925cd00a6025802504160024161861101ba0b5c23b804504d2003c146815b0cf6001400d829b010200bc974816702da00a2025c0250416166c0ad404580120b0c0ad8611000a006c00482c3001e0a3433d89648087001400d800905860094105800f06f20a3201bc29b1ee100be00482c30c220024161804b008a133c2688043006e0a6c132812d135a260c0178281059e09a428c9085025d0116002801b00aa01140a64055829a132c012800900aa481c6d64055806e0a6c0a684cb004e023c3e68f9122d6012e012820a808b00140ab801a806f003c1464025800a006c01280450536003c000825901fa04341508d7b051e0b5c01b96c90cbe28a44ff84ad11d50116007828d0002096401286650096022c04687cf103a09743e587e3112a598c2f180b10d7e1c4c1408045072a0b5c02a80a5029901560008259004a52bc308805c809700940008259295e19943088045072a0b5c02587cf0f96401c40e88950fc618ac314825d0e261afc2f1847700aa053402ec715004e3c3c26680fd06360324120832f0db61a6202ac5b72b5d012e8998024808b01140008259004a0b5c00780090b2216dc2de814d031619ac06b8094808b000412c8025008a0534a3b87cf200e33a41344045804a0b5c0229247013e26ea022c2d70916144c81a80450002096416b848b08f205242688025001e02743f5834506a21bd413c80552cc5011616b848b012e1f4a012c0090585003e00482c3004a) (ReplayFast.packedGroup 5 0x132c01880130d16025c32e8001003a0a2cb3180cf00ce09ac00a81f511de12fc37a82010f6d007614d889f08ca124a00cc2ad006e0932008c007026605440084017800e005c059868e802f0024000800708c2005c11f94dd001a04547018fd5003e166400e8018803f0794128401d843e4a6a00cc0fd000e118400481c508ee122c000823f0062004c0068e03022a12cc23a860f0da6134c2618fd50b32089c00b85e10cba157400e80470092006400f801b00b600fca22828f07ae01040f0401f812e19740008087113e05ec0b9828f28ea0d7c0cc8b38803300240008007278a006c44f828f0cf208044e04017800e08fc701803108c219740048001055a061c2d694dd0dd6005c10e8bce8013003400481fd1da20532004c00708ee0034004803107ea00640048013003e07b430880610036001c70185e100621184006865f0b32227c5e6828f053600e414187f2803f018400d80071c061784230823f23e204dc07287f9027e06dc0f44019800e002411f800d1c061b4c26984c31a1a00c411084d9000e002411f94b308c22ed2009c0070266055c008d3c500350036008800d0026006401082168033004c00280572446006a009c00d000e08fca5984611c060044a0f801314f2085a009c0570036001c11f84d108c205245da80fd14f627fc2a485dd177a13b45e74011802600440068527034e02a400385c50032168c002823f1c0652cca0f8bb5177a13bc27689ff29022f3a00cc019001d004e0038461001d0046003800f1c06507c006823f29661184009801114f207b2008c00d0026003c00f8031000e1184ae5879901aa380ca0f817f047e02d42e280230a9e00ac0e88305002100ae00395cb016a00ac9c9875303d615ac6fc402b800e572c2a180bc804700c400384612b9605fc887801b05c604a405a85c5208a1a9429493150371007e308800708c2035432e80b50b8a07ec25d8e030bc200c4171812908f205b4218903101ce580408487130c4e224c42b92bb059e08f41dc86a7015d004e00380b50b8a003423c868929fa030406a847108c2007c36280051fa20eec0758865002500867688004803301340298006801b001c24585b70a2640d400784610236025c2c34007800e0034091813105ae001c10a8033003200ac01680510e96008405d80ff0046166c017870f034900be4d288f30a8e113c0ef872480430b5c07f8215005a01443a5802b0042048c09880d10576001c0e6861303ce0aac065821329ba0b4412d8a31268a2c42016c123026200841e681230262008439784850032171ca7a80238066008c13e80c70036022c01584cb05ae03fc02c402b8056))) (q (ReplayFast.packedGroup 3 0x12fc230848b005216f40e28477014e006c05980110b22132c99787cd1f2214ec38990510f961f8c9a9850b004e157407e8f0f08ea09040de81bb018a0c94361840d06c20ebc5a9817d07de163c0c687f510460cbc0ff86370e1e0f82005c4772961000e0078097001200040038003001603e430b81748017000c003801108f6002c0048001001a1184701863103de05cc1084003800e005c00485bd0d161d742458001001a004c70190950bc2006c99787cf200e006400a932f0f9a3e4482887cb0fc608fc26585a901fa16649a9853b000606f40ff8454802b001c00485bd0916425400d802708c208fc70186d30bc2) (q (ReplayFast.packedGroup 1 0x8fc701800b09621b4c05985910b7a1bbc126802504a10016a658005000e0044004848b0006002a008c0072996001411f800d0012000c70186d309a6) (ReplayFast.packedGroup 0 0x78001001a01340a64001800e002424580010006001423b800f08c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36160 : (runProg 6 (evenMask 217) (s36160,get4 s36160 0) p36160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h36 h38 h44 h52 h55 h71 h74 h85 h98 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u55 (R u37 (R u35 Z1970 35) 37) 55)
  have u51 := (R u55 (R u52 (R u35 Z2600 35) 52) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s36160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z884,(R Z5017 u36 36),Z884,Z884⟩,⟨(R u91 Z1590 91),Z5832,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2660 52),Z6989,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3756,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1079 85),(R Z5160 u51 51),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6082,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R u52 Z2877 52),Z7306,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R Z4757 u8 8),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1243,Z5402,Z1243,Z1243⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6491,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z3118 57),Z7541,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z728,(R (R Z4865 u8 8) u36 36),Z728,Z728⟩,⟨(R Z1469 u21 21),Z5656,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2417,Z6800,Z2417,Z2417⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z914,Z5039,Z914,Z914⟩,⟨Z1631,(R Z5864 u51 51),Z1631,Z1631⟩,⟨Z2755,(R Z7060 u71 71),Z2755,Z2755⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3820,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1114,Z5190,Z1114,Z1114⟩,⟨Z2044,(R Z6140 u71 71),Z2044,Z2044⟩,⟨(R u121 Z2933 121),Z7352,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z643,(R Z4781 u8 8),Z643,Z643⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5443,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z6618,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,Z7677,Z3178,Z3178⟩⟩,⟨⟨(R Z774 u71 71),(R Z4886 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1506,(R Z5743 u51 51),Z1506,Z1506⟩,⟨Z2444,Z6858,Z2444,Z2444⟩,Z3310⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3620,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u91 Z964 91),(R Z5083 u51 51),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1655,Z5970,Z1655,Z1655⟩,⟨Z2796,(R Z7089 u71 71),Z2796,Z2796⟩⟩,⟨⟨Z405,Z3879,Z405,Z405⟩,⟨Z1136,(R Z5303 u51 51),Z1136,Z1136⟩,⟨(R u121 Z2096 121),Z6264,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),Z7408,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4807 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1363 27),Z5492,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2359,Z6728,Z2359,Z2359⟩,⟨Z3207,Z7807,Z3207,Z3207⟩⟩,⟨⟨Z805,(R Z4911 u36 36),Z805,Z805⟩,⟨Z1526,(R Z5771 u36 36),Z1526,Z1526⟩,⟨Z2471,(R Z6896 u71 71),Z2471,Z2471⟩,Z3355⟩⟩,⟨⟨⟨Z175,Z3692,Z175,Z175⟩,⟨Z1010,(R Z5117 u36 36),Z1010,Z1010⟩,⟨(R u98 Z1857 98),(R Z6031 u71 71),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u55 Z2861 55),(R Z7147 u71 71),(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4740 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R (R Z1199 u71 71) u119 119),Z5359,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R Z2219 u108 108),Z6354,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7467,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z701,(R Z4840 u8 8),Z701,Z701⟩,⟨(R u27 Z1395 27),Z5601,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2385,Z6771,Z2385,Z2385⟩,Z3266⟩,⟨⟨Z823,Z4964,Z823,Z823⟩,⟨Z1548,Z5790,Z1548,Z1548⟩,⟨Z2541,Z6947,Z2541,Z2541⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z5021,Z894,Z894⟩,⟨(R u91 Z1597 91),(R Z5845 u51 51),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 (R (R Z2670 u36 36) u51 51) 52),Z7013,(R u52 (R (R Z2670 u36 36) u51 51) 52),(R u52 (R (R Z2670 u36 36) u51 51) 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3793,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5166,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1941 101),Z6100,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2901,Z7314,Z2901,Z2901⟩⟩,⟨⟨Z608,(R Z4761 u8 8),Z608,Z608⟩,⟨Z1247,(R Z5409 u51 51),Z1247,Z1247⟩,⟨(R u37 Z2284 37),Z6510,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3138 121),Z7560,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z739,(R Z4870 u8 8),Z739,Z739⟩,⟨(R u85 Z1481 85),Z5677,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2431,Z6818,Z2431,Z2431⟩,Z3289⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R Z5047 u51 51),Z921,Z921⟩,⟨Z1640,Z5871,Z1640,Z1640⟩,⟨(R Z2776 u38 38),(R Z7067 u71 71),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z393,Z3825,Z393,Z393⟩,⟨(R u85 Z1124 85),Z5204,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2054,(R Z6160 u71 71),Z2054,Z2054⟩,⟨(R u121 Z2937 121),Z7376,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4789 u8 8) u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u10 Z1321 10),Z5462,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2339,Z6662,Z2339,Z2339⟩,⟨Z3192,Z7706,Z3192,Z3192⟩⟩,⟨⟨Z778,(R Z4891 u8 8),Z778,Z778⟩,⟨Z1510,Z5750,Z1510,Z1510⟩,⟨(R u44 Z2448 44),Z6871,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z973 91),Z5090,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1752 98),Z5982,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2802,(R Z7107 u71 71),Z2802,Z2802⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3883,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1140,Z5320,Z1140,Z1140⟩,⟨(R Z2112 u97 97),Z6282,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2975 121),Z7428,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4819 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1380 91),(R Z5501 u51 51),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,(R Z6734 u71 71),Z2368,Z2368⟩,⟨Z3211,Z7836,Z3211,Z3211⟩⟩,⟨⟨Z810,Z4922,Z810,Z810⟩,⟨Z1532,(R Z5775 u36 36),Z1532,Z1532⟩,⟨Z2481,Z6918,Z2481,Z2481⟩,Z3373⟩⟩,⟨⟨⟨Z181,Z3727,Z181,Z181⟩,⟨Z1026,Z5123,Z1026,Z1026⟩,⟨(R u101 Z1889 101),Z6042,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u55 (R u52 Z2865 52) 55),(R Z7160 u71 71),(R u55 (R u52 Z2865 52) 55),(R u55 (R u52 Z2865 52) 55)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4744 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,(R Z5378 u36 36),Z1206,Z1206⟩,⟨(R u44 Z2226 44),Z6378,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7501,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z711,(R Z4846 u8 8),Z711,Z711⟩,⟨(R u91 Z1422 91),(R (R Z5612 u36 36) u51 51),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,Z6778,Z2392,Z2392⟩,Z3270⟩,⟨⟨Z827,Z4982,Z827,Z827⟩,⟨Z1552,Z5799,Z1552,Z1552⟩,⟨(R u98 Z2573 98),Z6954,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,Z5026,Z904,Z904⟩,⟨Z1621,Z5850,Z1621,Z1621⟩,⟨(R u55 (R u37 Z2703 37) 55),Z7026,(R u55 (R u37 Z2703 37) 55),(R u55 (R u37 Z2703 37) 55)⟩⟩,⟨⟨Z287,Z3800,Z287,Z287⟩,⟨Z1106,Z5176,Z1106,Z1106⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),(R Z6112 u71 71),(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨(R (R Z2908 u116 116) u119 119),Z7337,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4771 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1251,Z5416,Z1251,Z1251⟩,⟨(R u37 Z2296 37),Z6522,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3150 121),Z7640,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z753,(R Z4874 u8 8),Z753,Z753⟩,⟨(R u85 Z1493 85),(R Z5713 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2435,Z6826,Z2435,Z2435⟩,Z3294⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3596,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z929,Z5055,Z929,Z929⟩,⟨Z1646,(R Z5957 u71 71),Z1646,Z1646⟩,⟨Z2780,(R Z7074 u71 71),Z2780,Z2780⟩⟩,⟨⟨Z397,Z3841,Z397,Z397⟩,⟨(R u85 Z1128 85),Z5264,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2058,Z6236,Z2058,Z2058⟩,⟨(R u121 Z2941 121),Z7389,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4795 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1344,(R Z5470 u36 36),Z1344,Z1344⟩,⟨Z2348,(R Z6713 u71 71),Z2348,Z2348⟩,⟨Z3199,Z7718,Z3199,Z3199⟩⟩,⟨⟨Z787,(R Z4899 u8 8),Z787,Z787⟩,⟨Z1514,(R Z5760 u36 36),Z1514,Z1514⟩,⟨(R u44 Z2453 44),Z6882,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3321⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3663,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z982 91),Z5095,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5998,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u55 Z2808 55),(R Z7115 u71 71),(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨(R Z455 u74 74),Z3891,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u55 Z1155 55),Z5325,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u98 Z2160 98),Z6302,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2979 121),Z7436,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z686,(R Z4826 u8 8),Z686,Z686⟩,⟨(R u91 Z1384 91),Z5507,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2376,(R Z6742 u71 71),Z2376,Z2376⟩,Z3247⟩,⟨⟨Z815,Z4944,Z815,Z815⟩,⟨Z1537,(R (R Z5781 u36 36) u51 51),Z1537,Z1537⟩,⟨(R Z2486 u108 108),Z6932,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3380⟩⟩,⟨⟨⟨Z186,Z3745,Z186,Z186⟩,⟨Z1036,Z5141,Z1036,Z1036⟩,⟨(R u101 Z1896 101),Z6055,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u55 Z2869 55),(R Z7171 u71 71),(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4749 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1227 u8 8),Z5386,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2233 44),Z6452,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3100 u116 116),Z7509,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4856 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1426 91),Z5628,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z6785,Z2401,Z2401⟩,Z3274⟩,⟨⟨(R u1 Z833 1),Z4990,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1560 27),Z5811,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,Z6974,Z2585,Z2585⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5033,Z909,Z909⟩,⟨Z1627,(R Z5854 u51 51),Z1627,Z1627⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7053 u71 71),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z297 u69 69),Z3814,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1110,(R Z5184 u51 51),Z1110,Z1110⟩,⟨(R (R (R Z2036 u8 8) u36 36) u39 39),(R Z6126 u71 71),(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R (R Z2036 u8 8) u36 36) u39 39)⟩,⟨(R u57 Z2929 57),Z7345,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z621,(R Z4776 u8 8),Z621,Z621⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5436,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),Z6609,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3172,Z7664,Z3172,Z3172⟩⟩,⟨⟨Z766,(R Z4882 u8 8),Z766,Z766⟩,⟨Z1502,Z5734,Z1502,Z1502⟩,⟨(R u44 Z2440 44),Z6834,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3303⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z933,Z5073,Z933,Z933⟩,⟨Z1651,Z5965,Z1651,Z1651⟩,⟨Z2790,(R Z7081 u71 71),Z2790,Z2790⟩⟩,⟨⟨(R Z401 u71 71),Z3868,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1132,(R Z5287 u51 51),Z1132,Z1132⟩,⟨Z2062,Z6248,Z2062,Z2062⟩,⟨(R u121 Z2945 121),Z7400,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z674,(R (R Z4803 u8 8) u36 36),Z674,Z674⟩,⟨Z1355,Z5479,Z1355,Z1355⟩,⟨(R Z2354 u38 38),Z6720,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3203,Z7726,Z3203,Z3203⟩⟩,⟨⟨(R Z798 u8 8),(R Z4903 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1519,(R Z5765 u36 36),Z1519,Z1519⟩,⟨Z2464,(R Z6889 u71 71),Z2464,Z2464⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3670,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u52 Z1004 52),Z5102,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u51 51),Z6018,(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u51 51),(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u51 51)⟩,⟨(R u55 (R Z2830 u39 39) 55),(R Z7123 u71 71),(R u55 (R Z2830 u39 39) 55),(R u55 (R Z2830 u39 39) 55)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4733 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u55 Z1168 55),Z5345,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6320,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7443,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4835 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1389 91),Z5591,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2380,Z6764,Z2380,Z2380⟩,(R Z3262 u119 119)⟩,⟨⟨Z819,Z4954,Z819,Z819⟩,⟨Z1544,(R Z5785 u36 36),Z1544,Z1544⟩,⟨(R u121 Z2519 121),Z6940,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3386⟩⟩,⟨⟨⟨Z190,Z3750,Z190,Z190⟩,⟨(R Z1040 u116 116),(R Z5150 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1933 101),Z6070,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2873,Z7299,Z2873,Z2873⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R Z4753 u8 8),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1235,Z5394,Z1235,Z1235⟩,⟨(R u44 Z2242 44),Z6474,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3106 57),Z7517,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4861 u8 8) u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1430 91),(R Z5644 u51 51),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2407 u39 39),Z6792,(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3278⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5012 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1580 91),Z5822,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2641 u99 99) u116 116) u119 119),Z6981,(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R (R Z2641 u99 99) u116 116) u119 119)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R Z5018 u36 36),Z887,Z887⟩,⟨(R u91 Z1591 91),Z5833,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2662 52),Z6991,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3757,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1083 85),Z5161,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6084,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R u52 Z2878 52),Z7308,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4758 u8 8) u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1244,(R Z5403 u51 51),Z1244,Z1244⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6492,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3132 121),Z7543,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z729,(R (R Z4866 u8 8) u36 36),Z729,Z729⟩,⟨Z1470,Z5659,Z1470,Z1470⟩,⟨Z2428,Z6801,Z2428,Z2428⟩,Z3283⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3566,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z916,Z5041,Z916,Z916⟩,⟨Z1632,(R Z5865 u51 51),Z1632,Z1632⟩,⟨Z2764,(R Z7062 u71 71),Z2764,Z2764⟩⟩,⟨⟨Z390,Z3821,Z390,Z390⟩,⟨Z1115,Z5192,Z1115,Z1115⟩,⟨Z2045,(R Z6146 u71 71),Z2045,Z2045⟩,⟨(R u121 Z2934 121),Z7371,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z647,(R Z4782 u8 8),Z647,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5447,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z6620,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,Z7679,Z3180,Z3180⟩⟩,⟨⟨(R Z775 u71 71),(R Z4887 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1507,Z5747,Z1507,Z1507⟩,⟨Z2445,Z6860,Z2445,Z2445⟩,Z3311⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3642,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u91 Z967 91),Z5084,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1656,Z5972,Z1656,Z1656⟩,⟨Z2797,(R Z7090 u71 71),Z2797,Z2797⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨Z1137,Z5314,Z1137,Z1137⟩,⟨(R u121 Z2100 121),Z6270,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),Z7410,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z679,(R Z4809 u8 8),Z679,Z679⟩,⟨(R u27 Z1377 27),Z5493,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2361,Z6730,Z2361,Z2361⟩,⟨Z3208,Z7809,Z3208,Z3208⟩⟩,⟨⟨Z807,Z4914,Z807,Z807⟩,⟨Z1527,(R Z5772 u36 36),Z1527,Z1527⟩,⟨Z2475,(R Z6898 u71 71),Z2475,Z2475⟩,Z3357⟩⟩,⟨⟨⟨Z176,Z3694,Z176,Z176⟩,⟨Z1016,Z5120,Z1016,Z1016⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R Z6032 u71 71),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨(R u55 Z2862 55),(R Z7149 u71 71),(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4741 u8 8) u36 36),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1201,Z5369,Z1201,Z1201⟩,⟨(R (R Z2220 u99 99) u108 108),Z6358,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7474,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z705,(R Z4842 u8 8),Z705,Z705⟩,⟨(R u27 Z1399 27),(R Z5603 u51 51),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2386,Z6773,Z2386,Z2386⟩,Z3267⟩,⟨⟨Z824,Z4965,Z824,Z824⟩,⟨Z1549,Z5792,Z1549,Z1549⟩,⟨(R u52 Z2542 52),Z6948,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,Z5022,Z896,Z896⟩,⟨(R u91 Z1598 91),Z5847,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 (R (R Z2672 u36 36) u51 51) 52),Z7015,(R u52 (R (R Z2672 u36 36) u51 51) 52),(R u52 (R (R Z2672 u36 36) u51 51) 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3794,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5167 u51 51),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1986 101),(R Z6106 u71 71),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2905,Z7317,Z2905,Z2905⟩⟩,⟨⟨(R Z612 u74 74),(R Z4764 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1248,Z5412,Z1248,Z1248⟩,⟨(R u37 Z2285 37),Z6512,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),Z7635,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z749,(R (R Z4871 u8 8) u51 51),Z749,Z749⟩,⟨(R u85 Z1482 85),Z5689,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2432,Z6821,Z2432,Z2432⟩,Z3290⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3575,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z922,(R Z5048 u51 51),Z922,Z922⟩,⟨Z1641,Z5872,Z1641,Z1641⟩,⟨(R Z2777 u38 38),(R Z7068 u71 71),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z394,Z3830,Z394,Z394⟩,⟨(R u85 Z1125 85),Z5209,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2055,(R Z6166 u71 71),Z2055,Z2055⟩,⟨(R u121 Z2938 121),Z7383,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4791 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u10 Z1324 10),(R Z5465 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2341,Z6686,Z2341,Z2341⟩,⟨Z3194,Z7707,Z3194,Z3194⟩⟩,⟨⟨Z781,(R (R Z4895 u8 8) u51 51),Z781,Z781⟩,⟨Z1511,Z5751,Z1511,Z1511⟩,⟨Z2450,Z6873,Z2450,Z2450⟩,Z3316⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3649,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u91 Z977 91),Z5091,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1753 98),Z5983,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2803,(R Z7110 u71 71),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z443 65),Z3884,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1141,Z5321,Z1141,Z1141⟩,⟨Z2117,Z6292,Z2117,Z2117⟩,⟨(R u121 Z2976 121),Z7429,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4822 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1381 91),Z5503,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2369,(R Z6736 u71 71),Z2369,Z2369⟩,⟨(R u55 Z3219 55),Z7847,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨Z811,Z4924,Z811,Z811⟩,⟨Z1533,(R Z5776 u36 36),Z1533,Z1533⟩,⟨(R Z2482 u108 108),Z6921,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3375⟩⟩,⟨⟨⟨Z182,Z3729,Z182,Z182⟩,⟨Z1027,Z5124,Z1027,Z1027⟩,⟨(R u101 Z1891 101),Z6046,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u55 (R u52 Z2866 52) 55),(R Z7162 u71 71),(R u55 (R u52 Z2866 52) 55),(R u55 (R u52 Z2866 52) 55)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4746 u8 8) u51 51),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1223,(R Z5379 u36 36),Z1223,Z1223⟩,⟨(R u44 Z2227 44),Z6390,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7504,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z712,(R Z4847 u8 8),Z712,Z712⟩,⟨(R u91 Z1423 91),(R Z5613 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2394,Z6779,Z2394,Z2394⟩,Z3271⟩,⟨⟨Z828,Z4983,Z828,Z828⟩,⟨(R u27 Z1554 27),Z5803,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,Z6956,Z2574,Z2574⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z5029,Z905,Z905⟩,⟨Z1622,Z5851,Z1622,Z1622⟩,⟨(R u101 Z2732 101),Z7028,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3810,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1107,(R Z5178 u51 51),Z1107,Z1107⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R Z6114 u71 71),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R Z2909 u119 119),Z7338,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4772 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1252,Z5431,Z1252,Z1252⟩,⟨(R u101 Z2304 101),Z6524,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3158,Z7642,Z3158,Z3158⟩⟩,⟨⟨Z754,(R Z4876 u8 8),Z754,Z754⟩,⟨Z1496,(R Z5714 u36 36),Z1496,Z1496⟩,⟨(R u44 Z2436 44),Z6828,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,Z5060,Z930,Z930⟩,⟨Z1647,(R Z5958 u71 71),Z1647,Z1647⟩,⟨Z2781,(R Z7076 u71 71),Z2781,Z2781⟩⟩,⟨⟨Z398,Z3854,Z398,Z398⟩,⟨(R u85 Z1129 85),(R Z5269 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2059,Z6238,Z2059,Z2059⟩,⟨(R u121 Z2942 121),Z7391,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,(R Z4796 u8 8),Z671,Z671⟩,⟨Z1348,(R Z5471 u36 36),Z1348,Z1348⟩,⟨(R Z2350 u38 38),Z6716,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3200,Z7720,Z3200,Z3200⟩⟩,⟨⟨Z789,(R Z4900 u8 8),Z789,Z789⟩,⟨Z1515,(R Z5761 u36 36),Z1515,Z1515⟩,⟨(R u44 Z2454 44),(R Z6885 u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3665,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z989,(R Z5097 u51 51),Z989,Z989⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6000,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u55 Z2821 55),(R Z7117 u71 71),(R u55 Z2821 55),(R u55 Z2821 55)⟩⟩,⟨⟨(R u10 Z471 10),Z4353,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u55 Z1157 55),Z5326,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6304,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2980 121),Z7438,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z687,(R Z4827 u8 8),Z687,Z687⟩,⟨(R u91 Z1385 91),(R (R Z5546 u36 36) u51 51),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2377,(R Z6743 u71 71),Z2377,Z2377⟩,(R Z3258 u119 119)⟩,⟨⟨Z816,Z4945,Z816,Z816⟩,⟨Z1538,(R (R Z5782 u36 36) u51 51),Z1538,Z1538⟩,⟨(R Z2487 u108 108),Z6934,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3382⟩⟩,⟨⟨⟨Z187,Z3746,Z187,Z187⟩,⟨(R Z1037 u116 116),Z5144,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1901 101),Z6056,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2870 52),Z7293,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4750 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1232,Z5387,Z1232,Z1232⟩,⟨(R u44 Z2235 44),Z6462,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3101 u108 108),Z7511,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4857 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1427 91),(R Z5633 u51 51),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2403 u39 39),Z6787,(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3275⟩,⟨⟨(R u65 Z859 65),Z4991,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z5815,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2586 98),Z6976,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,Z5036,Z910,Z910⟩,⟨Z1628,Z5857,Z1628,Z1628⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7054 u71 71),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3816,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1111,Z5187,Z1111,Z1111⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6137 u71 71),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2930 121),Z7347,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z634,(R Z4777 u8 8),Z634,Z634⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5438 u51 51),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),Z6610,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3173,Z7666,Z3173,Z3173⟩⟩,⟨⟨(R Z771 u71 71),(R Z4883 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1503,Z5735,Z1503,Z1503⟩,⟨(R u44 Z2441 44),Z6836,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z5075,Z934,Z934⟩,⟨Z1652,Z5966,Z1652,Z1652⟩,⟨Z2792,(R Z7083 u71 71),Z2792,Z2792⟩⟩,⟨⟨(R Z402 u71 71),Z3873,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1133,Z5292,Z1133,Z1133⟩,⟨Z2063,Z6250,Z2063,Z2063⟩,⟨Z2946,Z7403,Z2946,Z2946⟩⟩,⟨⟨Z675,(R Z4804 u8 8),Z675,Z675⟩,⟨(R Z1356 u74 74),Z5484,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2355 u38 38),Z6723,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3204,Z7731,Z3204,Z3204⟩⟩,⟨⟨(R Z799 u8 8),Z4904,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1520,(R Z5767 u36 36),Z1520,Z1520⟩,⟨Z2465,(R Z6890 u71 71),Z2465,Z2465⟩,Z3351⟩⟩,⟨⟨⟨Z172,Z3689,Z172,Z172⟩,⟨(R u52 Z1005 52),Z5106,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39),Z6026,(R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39),(R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39)⟩,⟨(R u55 (R (R Z2831 u39 39) u51 51) 55),(R Z7125 u71 71),(R u55 (R (R Z2831 u39 39) u51 51) 55),(R u55 (R (R Z2831 u39 39) u51 51) 55)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4734 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1169 u21 21),(R Z5347 u51 51),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 (R u35 Z2179 35) 44),Z6326,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7462,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z691,(R Z4836 u8 8),Z691,Z691⟩,⟨(R u91 Z1390 91),Z5594,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2381,Z6765,Z2381,Z2381⟩,(R Z3263 u119 119)⟩,⟨⟨Z820,Z4955,Z820,Z820⟩,⟨Z1545,(R Z5786 u36 36),Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z6941,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3388⟩⟩,⟨⟨⟨Z191,Z3752,Z191,Z191⟩,⟨(R Z1041 u116 116),(R (R Z5152 u36 36) u51 51),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1934 101),Z6071,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2874,Z7301,Z2874,Z2874⟩⟩,⟨⟨(R u10 Z576 10),(R Z4754 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1236,(R Z5398 u51 51),Z1236,Z1236⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6482,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z3111 57),Z7519,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4862 u8 8) u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1446,(R Z5645 u51 51),Z1446,Z1446⟩,⟨Z2411,Z6794,Z2411,Z2411⟩,Z3279⟩,⟨⟨(R u65 Z872 65),(R Z5013 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1584 91),Z5824,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2642 u116 116) u119 119),Z6984,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z888,(R Z5019 u36 36),Z888,Z888⟩,⟨(R u91 Z1592 91),(R Z5843 u51 51),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2665 52),Z7010,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3763,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5163,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1939 101),Z6090,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2899,Z7309,Z2899,Z2899⟩⟩,⟨⟨(R u44 Z584 44),(R Z4759 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1245,Z5404,Z1245,Z1245⟩,⟨Z2276,Z6502,Z2276,Z2276⟩,⟨(R u121 Z3136 121),Z7545,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z733,(R Z4868 u8 8),Z733,Z733⟩,⟨(R u85 Z1475 85),Z5661,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2429,Z6803,Z2429,Z2429⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z918,(R Z5042 u51 51),Z918,Z918⟩,⟨Z1634,Z5869,Z1634,Z1634⟩,⟨Z2771,(R Z7063 u71 71),Z2771,Z2771⟩⟩,⟨⟨Z391,Z3823,Z391,Z391⟩,⟨(R u85 Z1122 85),Z5199,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2046,(R Z6148 u71 71),Z2046,Z2046⟩,⟨(R u121 Z2935 121),Z7372,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z650,(R Z4783 u8 8),Z650,Z650⟩,⟨Z1307,Z5452,Z1307,Z1307⟩,⟨Z2325,Z6628,Z2325,Z2325⟩,⟨Z3181,Z7681,Z3181,Z3181⟩⟩,⟨⟨(R Z776 u71 71),(R Z4888 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1508,Z5748,Z1508,Z1508⟩,⟨(R u44 Z2446 44),Z6862,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3313⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3644,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u91 Z970 91),Z5085,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,Z5974,Z1657,Z1657⟩,⟨Z2800,(R Z7092 u71 71),Z2800,Z2800⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3881,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1138,(R Z5317 u36 36),Z1138,Z1138⟩,⟨(R u121 Z2102 121),Z6272,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),Z7423,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z680,(R Z4810 u8 8),Z680,Z680⟩,⟨(R u91 Z1378 91),(R Z5499 u51 51),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2362,(R Z6732 u71 71),Z2362,Z2362⟩,⟨Z3209,Z7811,Z3209,Z3209⟩⟩,⟨⟨Z808,Z4917,Z808,Z808⟩,⟨Z1529,(R Z5773 u36 36),Z1529,Z1529⟩,⟨Z2476,(R Z6900 u71 71),Z2476,Z2476⟩,Z3359⟩⟩,⟨⟨⟨Z177,Z3696,Z177,Z177⟩,⟨Z1018,Z5121,Z1018,Z1018⟩,⟨(R u37 Z1885 37),Z6038,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u55 Z2863 55),(R Z7151 u71 71),(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4742 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1202,(R Z5376 u36 36),Z1202,Z1202⟩,⟨(R (R Z2221 u99 99) u108 108),Z6370,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7476,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z706,(R Z4843 u8 8),Z706,Z706⟩,⟨(R u27 Z1403 27),Z5604,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z6774,Z2388,Z2388⟩,Z3268⟩,⟨⟨Z825,Z4980,Z825,Z825⟩,⟨Z1550,Z5793,Z1550,Z1550⟩,⟨(R u52 Z2552 52),Z6951,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3496,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z5023,Z898,Z898⟩,⟨Z1606,Z5848,Z1606,Z1606⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7022,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3795,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5168,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z2009 u71 71) u99 99) u119 119),(R Z6108 u71 71),(R (R (R Z2009 u71 71) u99 99) u119 119),(R (R (R Z2009 u71 71) u99 99) u119 119)⟩,⟨(R (R Z2906 u116 116) u119 119),Z7332,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4765 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1249,Z5413,Z1249,Z1249⟩,⟨(R u37 Z2291 37),Z6514,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),Z7637,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z750,(R Z4872 u8 8),Z750,Z750⟩,⟨Z1483,Z5703,Z1483,Z1483⟩,⟨Z2433,Z6823,Z2433,Z2433⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,Z5051,Z924,Z924⟩,⟨Z1642,Z5954,Z1642,Z1642⟩,⟨(R Z2778 u38 38),(R Z7070 u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z395,Z3835,Z395,Z395⟩,⟨(R u85 Z1126 85),Z5218,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2056,(R Z6168 u71 71),Z2056,Z2056⟩,⟨(R u121 Z2939 121),Z7385,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4793 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u10 Z1327 10),(R (R Z5468 u36 36) u51 51),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2342,Z6688,Z2342,Z2342⟩,⟨Z3195,Z7709,Z3195,Z3195⟩⟩,⟨⟨Z783,(R (R Z4897 u8 8) u51 51),Z783,Z783⟩,⟨Z1512,Z5752,Z1512,Z1512⟩,⟨Z2451,Z6875,Z2451,Z2451⟩,Z3317⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R u91 Z979 91),Z5093,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1754 98),Z5984,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2804,(R Z7112 u71 71),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1147,(R Z5322 u51 51),Z1147,Z1147⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6294,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2977 121),Z7431,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4823 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1382 91),Z5504,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2371,(R Z6737 u71 71),Z2371,Z2371⟩,Z3234⟩,⟨⟨Z812,Z4925,Z812,Z812⟩,⟨Z1535,(R (R Z5779 u36 36) u51 51),Z1535,Z1535⟩,⟨(R Z2483 u108 108),Z6924,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3376⟩⟩,⟨⟨⟨Z184,Z3742,Z184,Z184⟩,⟨Z1029,Z5127,Z1029,Z1029⟩,⟨(R u101 Z1892 101),Z6053,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u55 Z2867 55),(R Z7164 u71 71),(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4747 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1224 u8 8),Z5382,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2229 44),Z6398,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7506,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z713,(R Z4852 u8 8),Z713,Z713⟩,⟨(R u91 Z1424 91),(R Z5614 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2395,Z6781,Z2395,Z2395⟩,Z3272⟩,⟨⟨Z829,(R Z4986 u51 51),Z829,Z829⟩,⟨(R u27 Z1558 27),(R Z5807 u51 51),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2577 98),Z6958,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,(R Z5031 u51 51),Z906,Z906⟩,⟨Z1623,Z5852,Z1623,Z1623⟩,⟨(R u101 Z2734 101),Z7030,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3811,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1108,Z5179,Z1108,Z1108⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R Z6122 u71 71),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R (R Z2910 u116 116) u119 119),Z7340,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4774 u8 8) u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1253,Z5432,Z1253,Z1253⟩,⟨(R u101 Z2307 101),Z6530,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3166,Z7661,Z3166,Z3166⟩⟩,⟨⟨Z757,(R Z4879 u8 8),Z757,Z757⟩,⟨Z1500,(R Z5716 u36 36),Z1500,Z1500⟩,⟨Z2438,Z6831,Z2438,Z2438⟩,Z3301⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3603,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z931,Z5066,Z931,Z931⟩,⟨Z1648,(R Z5959 u71 71),Z1648,Z1648⟩,⟨Z2784,(R Z7077 u71 71),Z2784,Z2784⟩⟩,⟨⟨Z399,Z3861,Z399,Z399⟩,⟨(R u85 Z1130 85),(R (R Z5272 u36 36) u51 51),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2060,Z6240,Z2060,Z2060⟩,⟨(R u121 Z2943 121),Z7396,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4800 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1351,Z5474,Z1351,Z1351⟩,⟨(R Z2351 u38 38),Z6717,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3201,Z7722,Z3201,Z3201⟩⟩,⟨⟨Z790,(R Z4901 u8 8),Z790,Z790⟩,⟨Z1517,(R (R Z5763 u36 36) u51 51),Z1517,Z1517⟩,⟨Z2455,(R Z6886 u71 71),Z2455,Z2455⟩,Z3327⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3666,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1001,Z5100,Z1001,Z1001⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6006,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u55 (R (R Z2827 u39 39) u51 51) 55),(R Z7120 u71 71),(R u55 (R (R Z2827 u39 39) u51 51) 55),(R u55 (R (R Z2827 u39 39) u51 51) 55)⟩⟩,⟨⟨(R u10 Z472 10),Z4633,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u55 Z1158 55),Z5333,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨Z2170,Z6306,Z2170,Z2170⟩,⟨(R u121 Z2981 121),Z7439,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4831 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1387 91),Z5585,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2378,(R Z6745 u71 71),Z2378,Z2378⟩,(R Z3259 u119 119)⟩,⟨⟨Z817,Z4948,Z817,Z817⟩,⟨Z1539,(R Z5783 u36 36),Z1539,Z1539⟩,⟨(R (R Z2511 u33 33) u51 51),Z6935,(R (R Z2511 u33 33) u51 51),(R (R Z2511 u33 33) u51 51)⟩,Z3384⟩⟩,⟨⟨⟨Z188,Z3747,Z188,Z188⟩,⟨(R Z1038 u116 116),Z5146,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6058,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R u52 Z2871 52),Z7295,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4751 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1233,Z5390,Z1233,Z1233⟩,⟨(R u44 Z2236 44),Z6464,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7514,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4858 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1428 91),Z5634,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2404 u39 39),Z6788,(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3276⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5008,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1566 27),Z5819,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2587 98),Z6977,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3550,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z911,(R Z5037 u51 51),Z911,Z911⟩,⟨Z1629,Z5858,Z1629,Z1629⟩,⟨Z2753,(R Z7056 u71 71),Z2753,Z2753⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3817,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1112,Z5188,Z1112,Z1112⟩,⟨Z2042,(R Z6138 u71 71),Z2042,Z2042⟩,⟨(R u121 Z2931 121),Z7348,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z639,(R Z4778 u8 8),Z639,Z639⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5440,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z6611,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3174,Z7673,Z3174,Z3174⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4884 u8 8) u51 51),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1504,Z5736,Z1504,Z1504⟩,⟨(R u44 Z2442 44),Z6838,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3306⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3618,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z935,(R Z5078 u36 36),Z935,Z935⟩,⟨Z1653,Z5967,Z1653,Z1653⟩,⟨Z2793,(R Z7084 u71 71),Z2793,Z2793⟩⟩,⟨⟨(R Z403 u71 71),Z3874,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1134,Z5294,Z1134,Z1134⟩,⟨(R u57 Z2076 57),Z6252,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2947 57),Z7405,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4805 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1357 u74 74),Z5490,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2356,Z6725,Z2356,Z2356⟩,⟨Z3205,Z7803,Z3205,Z3205⟩⟩,⟨⟨(R Z803 u8 8),Z4908,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1521,(R (R Z5769 u36 36) u51 51),Z1521,Z1521⟩,⟨Z2469,(R Z6893 u71 71),Z2469,Z2469⟩,Z3352⟩⟩,⟨⟨⟨Z173,Z3690,Z173,Z173⟩,⟨(R u52 Z1007 52),Z5115,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39) u51 51),(R Z6029 u71 71),(R (R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39) u51 51),(R (R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39) u51 51)⟩,⟨Z2859,(R Z7127 u71 71),Z2859,Z2859⟩⟩,⟨⟨(R u10 Z482 10),(R Z4735 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1175 85),Z5348,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2209,Z6338,Z2209,Z2209⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7463,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z699,(R Z4837 u8 8),Z699,Z699⟩,⟨(R u91 Z1391 91),Z5596,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,Z6767,Z2382,Z2382⟩,Z3264⟩,⟨⟨Z821,(R Z4961 u51 51),Z821,Z821⟩,⟨Z1546,(R Z5787 u36 36),Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6943,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3390⟩⟩,⟨⟨⟨Z192,Z3753,Z192,Z192⟩,⟨(R u85 Z1070 85),(R Z5153 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1935 101),Z6072,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2875,Z7302,Z2875,Z2875⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4755 u8 8),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1237,Z5399,Z1237,Z1237⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6489,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z3112 57),Z7521,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z724,(R (R (R Z4863 u8 8) u36 36) u51 51),Z724,Z724⟩,⟨Z1447,Z5647,Z1447,Z1447⟩,⟨Z2414,Z6795,Z2414,Z2414⟩,Z3280⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5014 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1585 91),(R Z5828 u51 51),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2645 u99 99) u116 116) u119 119),Z6986,(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R (R Z2645 u99 99) u116 116) u119 119)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z890,(R Z5020 u36 36),Z890,Z890⟩,⟨(R u91 Z1596 91),(R Z5844 u51 51),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 (R (R Z2668 u36 36) u51 51) 52),Z7011,(R u52 (R (R Z2668 u36 36) u51 51) 52),(R u52 (R (R Z2668 u36 36) u51 51) 52)⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5165,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1940 101),Z6098,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2900,Z7312,Z2900,Z2900⟩⟩,⟨⟨Z596,(R Z4760 u8 8),Z596,Z596⟩,⟨Z1246,(R Z5408 u51 51),Z1246,Z1246⟩,⟨(R u37 Z2278 37),Z6504,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3137 121),Z7554,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z735,(R Z4869 u8 8),Z735,Z735⟩,⟨Z1476,Z5674,Z1476,Z1476⟩,⟨Z2430,Z6805,Z2430,Z2430⟩,Z3285⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3572,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z920,Z5043,Z920,Z920⟩,⟨Z1635,Z5870,Z1635,Z1635⟩,⟨(R Z2774 u38 38),(R Z7065 u71 71),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z392,Z3824,Z392,Z392⟩,⟨(R u85 Z1123 85),Z5201,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2047,(R Z6158 u71 71),Z2047,Z2047⟩,⟨(R u121 Z2936 121),Z7374,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z654,(R Z4784 u8 8),Z654,Z654⟩,⟨(R u10 Z1319 10),Z5457,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2329,Z6654,Z2329,Z2329⟩,⟨Z3187,Z7686,Z3187,Z3187⟩⟩,⟨⟨Z777,(R Z4890 u8 8),Z777,Z777⟩,⟨Z1509,Z5749,Z1509,Z1509⟩,⟨(R u44 Z2447 44),Z6869,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z971 91),Z5089,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1658,Z5981,Z1658,Z1658⟩,⟨Z2801,(R Z7094 u71 71),Z2801,Z2801⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3882,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1139,Z5318,Z1139,Z1139⟩,⟨(R u121 Z2106 121),Z6276,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),Z7426,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z681,(R Z4811 u8 8),Z681,Z681⟩,⟨(R u91 Z1379 91),(R Z5500 u51 51),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,(R Z6733 u71 71),Z2367,Z2367⟩,⟨Z3210,Z7816,Z3210,Z3210⟩⟩,⟨⟨Z809,Z4920,Z809,Z809⟩,⟨Z1530,(R (R Z5774 u36 36) u51 51),Z1530,Z1530⟩,⟨Z2477,Z6917,Z2477,Z2477⟩,Z3372⟩⟩,⟨⟨⟨Z180,Z3726,Z180,Z180⟩,⟨Z1021,(R Z5122 u51 51),Z1021,Z1021⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),Z6040,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39)⟩,⟨(R u55 (R u52 Z2864 52) 55),(R Z7158 u71 71),(R u55 (R u52 Z2864 52) 55),(R u55 (R u52 Z2864 52) 55)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4743 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1203,(R (R Z5377 u36 36) u51 51),Z1203,Z1203⟩,⟨(R u44 Z2224 44),Z6372,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3052,Z7480,Z3052,Z3052⟩⟩,⟨⟨Z707,(R Z4845 u8 8),Z707,Z707⟩,⟨(R u91 Z1421 91),Z5606,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,Z6776,Z2389,Z2389⟩,Z3269⟩,⟨⟨Z826,(R Z4981 u36 36),Z826,Z826⟩,⟨Z1551,Z5798,Z1551,Z1551⟩,⟨(R u52 Z2554 52),Z6953,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3508,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z901,Z5025,Z901,Z901⟩,⟨Z1620,Z5849,Z1620,Z1620⟩,⟨Z2700,Z7024,Z2700,Z2700⟩⟩,⟨⟨(R Z272 u38 38),Z3799,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1095,Z5174,Z1095,Z1095⟩,⟨Z2011,(R Z6110 u71 71),Z2011,Z2011⟩,⟨(R (R Z2907 u116 116) u119 119),Z7335,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4766 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1250,Z5414,Z1250,Z1250⟩,⟨(R u37 Z2294 37),Z6516,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3144 121),Z7638,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z751,(R Z4873 u8 8),Z751,Z751⟩,⟨(R u85 Z1487 85),(R (R Z5712 u36 36) u51 51),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2434,Z6824,Z2434,Z2434⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,Z5052,Z927,Z927⟩,⟨Z1644,Z5956,Z1644,Z1644⟩,⟨(R Z2779 u38 38),(R Z7071 u71 71),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z396,Z3837,Z396,Z396⟩,⟨(R u85 Z1127 85),(R Z5237 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2057,Z6234,Z2057,Z2057⟩,⟨(R u121 Z2940 121),Z7387,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4794 u8 8) u51 51),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1329,(R Z5469 u36 36),Z1329,Z1329⟩,⟨Z2345,Z6706,Z2345,Z2345⟩,⟨Z3198,Z7711,Z3198,Z3198⟩⟩,⟨⟨Z784,(R Z4898 u8 8),Z784,Z784⟩,⟨Z1513,(R Z5757 u36 36),Z1513,Z1513⟩,⟨(R u44 Z2452 44),Z6877,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3319⟩⟩,⟨⟨⟨Z149,Z3661,Z149,Z149⟩,⟨(R u91 Z980 91),Z5094,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5986,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2805,(R Z7113 u71 71),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z450 65),Z3887,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,Z5323,Z1148,Z1148⟩,⟨(R u98 Z2148 98),Z6296,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2978 121),Z7433,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z685,(R Z4825 u8 8),Z685,Z685⟩,⟨(R u91 Z1383 91),Z5505,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,(R Z6740 u71 71),Z2374,Z2374⟩,Z3240⟩,⟨⟨Z813,Z4933,Z813,Z813⟩,⟨Z1536,(R (R Z5780 u36 36) u51 51),Z1536,Z1536⟩,⟨(R Z2484 u108 108),Z6926,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3378⟩⟩,⟨⟨⟨Z185,Z3743,Z185,Z185⟩,⟨Z1032,Z5131,Z1032,Z1032⟩,⟨(R u101 Z1895 101),Z6054,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u55 Z2868 55),(R Z7166 u71 71),(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4748 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1225 u8 8),Z5383,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2230 44),Z6450,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7507,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z717,(R Z4855 u8 8),Z717,Z717⟩,⟨(R u91 Z1425 91),Z5625,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2398,Z6782,Z2398,Z2398⟩,Z3273⟩,⟨⟨Z830,Z4988,Z830,Z830⟩,⟨(R u27 Z1559 27),(R Z5808 u51 51),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2584 98),Z6971,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5032,Z908,Z908⟩,⟨Z1626,(R Z5853 u51 51),Z1626,Z1626⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7035,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3813,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1109,Z5180,Z1109,Z1109⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z6124 u71 71),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R Z2911 u116 116),Z7342,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z618,(R Z4775 u8 8),Z618,Z618⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5433 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),Z6532,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3167,Z7662,Z3167,Z3167⟩⟩,⟨⟨Z760,(R Z4880 u8 8),Z760,Z760⟩,⟨Z1501,Z5728,Z1501,Z1501⟩,⟨Z2439,Z6833,Z2439,Z2439⟩,Z3302⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3613,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z932,Z5069,Z932,Z932⟩,⟨Z1649,(R Z5960 u71 71),Z1649,Z1649⟩,⟨Z2786,(R Z7079 u71 71),Z2786,Z2786⟩⟩,⟨⟨(R Z400 u71 71),Z3866,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u85 Z1131 85),Z5282,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2061,Z6246,Z2061,Z2061⟩,⟨(R u121 Z2944 121),Z7399,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z673,(R Z4802 u8 8),Z673,Z673⟩,⟨(R Z1354 u74 74),Z5477,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2353 u38 38),Z6719,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3202,Z7724,Z3202,Z3202⟩⟩,⟨⟨Z793,(R Z4902 u8 8),Z793,Z793⟩,⟨Z1518,(R Z5764 u36 36),Z1518,Z1518⟩,⟨Z2463,(R Z6887 u71 71),Z2463,Z2463⟩,Z3339⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3668,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u52 Z1002 52),Z5101,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6008,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u55 (R (R Z2829 u39 39) u51 51) 55),(R Z7122 u71 71),(R u55 (R (R Z2829 u39 39) u51 51) 55),(R u55 (R (R Z2829 u39 39) u51 51) 55)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4693 u51 51),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u55 Z1167 55),Z5336,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u44 (R u35 Z2172 35) 44),Z6308,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R u121 Z2982 121),Z7441,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4834 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1388 91),Z5587,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2379,(R Z6747 u71 71),Z2379,Z2379⟩,Z3260⟩,⟨⟨Z818,Z4953,Z818,Z818⟩,⟨Z1540,(R Z5784 u36 36),Z1540,Z1540⟩,⟨(R u121 Z2516 121),Z6938,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3385⟩⟩,⟨⟨⟨Z189,Z3749,Z189,Z189⟩,⟨(R Z1039 u116 116),(R Z5149 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6069,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u52 Z2872 52),Z7296,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z565,(R Z4752 u8 8),Z565,Z565⟩,⟨Z1234,Z5393,Z1234,Z1234⟩,⟨(R u44 Z2239 44),Z6470,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7516,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z721,(R (R Z4860 u8 8) u36 36),Z721,Z721⟩,⟨(R u91 Z1429 91),(R Z5643 u51 51),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2406 u39 39),Z6790,(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3277⟩,⟨⟨(R u65 Z866 65),Z5010,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z5820,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2589 u116 116),Z6979,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨Z35,Z3551,Z35,Z35⟩,⟨Z913,Z5038,Z913,Z913⟩,⟨Z1630,(R Z5863 u51 51),Z1630,Z1630⟩,⟨Z2754,(R Z7057 u71 71),Z2754,Z2754⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3818,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1113,Z5189,Z1113,Z1113⟩,⟨Z2043,(R Z6139 u71 71),Z2043,Z2043⟩,⟨(R u121 Z2932 121),Z7350,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z640,(R Z4780 u8 8),Z640,Z640⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5441,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z6612,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3176,Z7675,Z3176,Z3176⟩⟩,⟨⟨Z773,(R Z4885 u8 8),Z773,Z773⟩,⟨Z1505,Z5737,Z1505,Z1505⟩,⟨Z2443,Z6857,Z2443,Z2443⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z941 27),Z5082,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,Z5968,Z1654,Z1654⟩,⟨Z2794,(R Z7087 u71 71),Z2794,Z2794⟩⟩,⟨⟨(R Z404 u71 71),Z3875,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1135,Z5297,Z1135,Z1135⟩,⟨(R u121 Z2093 121),Z6262,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),Z7406,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4806 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1358 u74 74),Z5491,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2358,Z6726,Z2358,Z2358⟩,⟨Z3206,Z7805,Z3206,Z3206⟩⟩,⟨⟨Z804,Z4910,Z804,Z804⟩,⟨Z1525,(R Z5770 u36 36),Z1525,Z1525⟩,⟨Z2470,(R Z6895 u71 71),Z2470,Z2470⟩,Z3353⟩⟩,⟨⟨⟨Z174,Z3691,Z174,Z174⟩,⟨(R u52 Z1008 52),Z5116,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R u35 (R Z1791 u33 33) 35) u39 39) u51 51),(R Z6030 u71 71),(R (R (R u35 (R Z1791 u33 33) 35) u39 39) u51 51),(R (R (R u35 (R Z1791 u33 33) 35) u39 39) u51 51)⟩,⟨(R u55 (R u52 Z2860 52) 55),(R Z7146 u71 71),(R u55 (R u52 Z2860 52) 55),(R u55 (R u52 Z2860 52) 55)⟩⟩,⟨⟨(R u10 Z483 10),(R Z4738 u8 8),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u85 Z1176 85),Z5354,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6346,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7465,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z700,(R Z4838 u8 8),Z700,Z700⟩,⟨(R u91 Z1393 91),(R Z5598 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2383,Z6768,Z2383,Z2383⟩,Z3265⟩,⟨⟨Z822,Z4962,Z822,Z822⟩,⟨Z1547,Z5789,Z1547,Z1547⟩,⟨(R Z2537 u97 97),Z6945,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3412⟩⟩,⟨⟨⟨Z193,Z3754,Z193,Z193⟩,⟨(R u85 Z1072 85),(R Z5154 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6078,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u52 Z2876 52),Z7304,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4756 u8 8),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1240,Z5400,Z1240,Z1240⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6490,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 Z3117 57),Z7540,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z726,(R (R Z4864 u8 8) u36 36),Z726,Z726⟩,⟨(R Z1468 u21 21),Z5648,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2416,Z6798,Z2416,Z2416⟩,Z3281⟩,⟨⟨Z883,(R (R Z5016 u36 36) u51 51),Z883,Z883⟩,⟨(R u91 Z1586 91),(R Z5829 u51 51),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2658 52),Z6987,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36160 ok36160)
