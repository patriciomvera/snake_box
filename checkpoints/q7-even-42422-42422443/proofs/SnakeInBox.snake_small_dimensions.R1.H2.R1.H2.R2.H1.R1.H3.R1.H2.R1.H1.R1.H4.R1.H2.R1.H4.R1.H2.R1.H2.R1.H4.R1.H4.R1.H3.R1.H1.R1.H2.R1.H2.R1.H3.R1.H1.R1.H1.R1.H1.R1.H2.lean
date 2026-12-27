import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 93468018163726) (lf 57349)) (node (lf 53330676293661) (lf 116557561462868) (lf 140753461313646) (lf 53330676293661)) (node (lf 4362592287) (lf 864783493874843688) (lf 4362592287) (lf 4362592287)) (node (lf 138554371768492) (lf 16577822828) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1253513) (lf 3441023) (lf 130851816718356) (lf 1253513)) (node (lf 2751782949) (lf 5829873772398985314328) (lf 2751782949) (lf 2751782949)) (node (lf 14698602707) (lf 7822284274044454305838) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 8707556831907562078216) (lf 16712114357) (lf 16712114357))) (node (node (lf 6641530511650192507012) (lf 864777999202385950) (lf 8781713113267584204826) (lf 6641530511650192507012)) (node (lf 25841409253391) (lf 6346391615862070296604) (lf 25841409253391) (lf 25841409253391)) (node (lf 16846119067) (lf 9371972926716181774420) (lf 16846119067) (lf 16846119067)) (node (lf 1153060609606910172) (lf 8781695088973470040072) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1286173) (lf 954870335063883822) (lf 8117540263416377835562) (lf 1286173)) (node (lf 2023591) (lf 1116978477548830748) (lf 2023591) (lf 2023591)) (node (lf 130307497681061) (lf 12013649934) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195149) (lf 972854491232043020) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3211615) (lf 8117540248023215046670) (lf 1204363)) (node (lf 864779649745649816) (lf 1026938372113596502) (lf 8707908158857985982556) (lf 864779649745649816)) (node (lf 4362592317) (lf 92366493712424) (lf 4362592317) (lf 4362592317)) (node (lf 70926084202601) (lf 1153057308789440600) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 148436083138566) (lf 954846693215076376) (lf 9445804903823055896596) (lf 148436083138566)) (node (lf 1400875) (lf 711652311524687896) (lf 1400875) (lf 1400875)) (node (lf 134705007206549) (lf 7896071253637961613364) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950943320) (lf 8191093033839028895752) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10671546503) (lf 878297596123529256) (lf 120957017227296) (lf 10671546503)) (node (lf 4362461229) (lf 7084306414808068325404) (lf 4362461229) (lf 4362461229)) (node (lf 138553297895580) (lf 1117018059967430756) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445881521099734106302) (lf 6051198665889813790732) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51131384602653) (lf 878307492533633076) (lf 14764703804) (lf 51131384602653)) (node (lf 12416622745) (lf 774706004842872862) (lf 12416622745) (lf 12416622745)) (node (lf 61029808365639) (lf 1153019920830693396) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424537) (lf 8560181039900245147660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 8781343814799604269076) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 136352529055840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 6862972516317008347180) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 9445363544462503018504) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 756690508633669660) (lf 990876586591354906) (lf 1204243)) (node (lf 1417261) (lf 8412490000317058220056) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 102262098362426) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523849851) (lf 990866690986704904) (lf 8523849851) (lf 8523849851))) (node (node (lf 84122774184073) (lf 1116985075893731368) (lf 8560289137286418513952) (lf 84122774184073)) (node (lf 417811) (lf 774704905331245084) (lf 417811) (lf 417811)) (node (lf 139652943757470) (lf 16577003528) (lf 139652943757470) (lf 139652943757470)) (node (lf 70926889590881) (lf 7305604284502109274124) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 990879889489084564) (lf 878307492936286266) (lf 1153042459476590652) (lf 990879889489084564)) (node (lf 105015911211163) (lf 1116979577060458526) (lf 105015911211163) (lf 105015911211163)) (node (lf 1908841) (lf 16577232932) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 9445777877827245113356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 93468420816916) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 126456924340326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564253833) (lf 9298023798844391161900) (lf 14564253833) (lf 14564253833)) (node (lf 1728691) (lf 81372987424776) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 1026906486276390940) (lf 8117540254620284813338) (lf 46732801155093)) (node (lf 33538124849165) (lf 9371810764144247308312) (lf 33538124849165) (lf 33538124849165)) (node (lf 136903762043093) (lf 1135012667535917120) (lf 136903762043093) (lf 136903762043093)) (node (lf 114852675792889672658419804) (lf 9445624753240890982408) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 32437673631771) (lf 1026915282369413164) (lf 130852890460196) (lf 32437673631771)) (node (lf 1098977826827436180) (lf 7822284264148849655836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12987084341976316444704) (lf 806237801183264780) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 141304291885248) (lf 738667308729532428) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 122608365592719) (lf 963875882702389312) (lf 130856380121176) (lf 122608365592719)) (node (lf 35738221977645) (lf 810740298346299432) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638257833) (lf 13289021510) (lf 15638257833) (lf 15638257833)) (node (lf 3408183) (lf 8707556835206096961550) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286727) (lf 3293511) (lf 972855590743670798) (lf 286727)) (node (lf 10625756967207516225564) (lf 1035944471856726100) (lf 8707854103567829532742) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 9298023796645367906344) (lf 8523341871) (lf 8523341871)) (node (lf 69826572574767) (lf 17181335680) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171595) (lf 878287699444989976) (lf 8191327227616722354196) (lf 1171595)) (node (lf 7046766629) (lf 6641530511643681980440) (lf 7046766629) (lf 7046766629)) (node (lf 1744981) (lf 1035923578652721198) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 6272613635771236352008) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957683957892) (lf 86870747512862) (lf 93469226123296) (lf 7822230220957683957892)) (node (lf 131403384971431) (lf 7084261378811794538524) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555767837) (lf 1117010363385905238) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023726687) (lf 5903597691702104670220) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 51129505521691) (lf 107214061436974) (lf 8781623050071129653290) (lf 51129505521691)) (node (lf 4362543157) (lf 6346436652957855711262) (lf 4362543157) (lf 4362543157)) (node (lf 134706081079461) (lf 990890333842407438) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162383) (lf 1062926485121630220) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3342687) (lf 8707863079980758712334) (lf 1597587)) (node (lf 11476967587) (lf 117660831318102) (lf 8707908159957497610334) (lf 11476967587)) (node (lf 70922862567457) (lf 8486529186987256873000) (lf 70922862567457) (lf 70922862567457)) (node (lf 8657969261) (lf 1062977067421630568) (lf 8657969261) (lf 8657969261))) (node (node (lf 10671480967) (lf 107212585041944) (lf 8117288053041151606810) (lf 10671480967)) (node (lf 1342097980676988962) (lf 7895963151853741735960) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1098999269653364884) (lf 98963563479092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445145505848) (lf 765686707470549000) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1253401) (lf 864783496760524840) (lf 130852622024736) (lf 1253401)) (node (lf 7583834159) (lf 8486258964412544385052) (lf 7583834159) (lf 7583834159)) (node (lf 69825498701855) (lf 1135043453861691504) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 7305577262904345001996) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569869) (lf 107214464090164) (lf 15972810812) (lf 51131384569869)) (node (lf 16711688377) (lf 783713203023888414) (lf 16711688377) (lf 16711688377)) (node (lf 128108608643271) (lf 972862189894041626) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162395) (lf 8560262104693537964044) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3285391) (lf 7969714097152671875092) (lf 1105927)) (node (lf 99517413499043) (lf 139651063988320) (lf 99517413499043) (lf 99517413499043)) (node (lf 179226167271430) (lf 7084360466799689891884) (lf 179226167271430) (lf 179226167271430)) (node (lf 2007267) (lf 6051171642093026263048) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 108861986488346) (lf 10134659219)) (node (lf 7315234859) (lf 7084333434206809341976) (lf 7315234859) (lf 7315234859)) (node (lf 1777753) (lf 9150620990736868098106) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 108860778528776) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349909) (lf 1144021519011135528) (lf 8117333094534983532580) (lf 101715631349909)) (node (lf 1466515) (lf 783712104586002460) (lf 1466515) (lf 1466515)) (node (lf 53332690051105) (lf 999897532694511624) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889394241) (lf 8559982881516640485388) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1302559) (lf 1026922978950807610) (lf 1153051255569743932) (lf 1302559)) (node (lf 1126002723126591642) (lf 6641602578033813061672) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66528037642343) (lf 12013879338) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 6272559595874242691086) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3506553) (lf 8707628896098669903892) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1144040762276560998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908873) (lf 963864884700430380) (lf 1908873) (lf 1908873)) (node (lf 8121131109) (lf 8707529810309797806088) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980732527781374738436) (lf 107212853608476) (lf 8781623041275036631066) (lf 83418980732527781374738436)) (node (lf 130303739125901) (lf 9150539907251877609496) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711885013) (lf 1035933474928508992) (lf 16711885013) (lf 16711885013)) (node (lf 114852565098911132447113276) (lf 8707836055084459556872) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1270046982769180699) (lf 107213927350316) (lf 11408998442) (lf 1270046982769180699)) (node (lf 1515699) (lf 9150449837458353291292) (lf 1515699) (lf 1515699)) (node (lf 15369789603) (lf 12013633548) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 8191093036038052151308) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843104910) (lf 1026926277485690944) (lf 129757136912476) (lf 8191210140627843104910)) (node (lf 68723839311917) (lf 9297969753449839362088) (lf 68723839311917) (lf 68723839311917)) (node (lf 16712016041) (lf 14496489560) (lf 16712016041) (lf 16712016041)) (node (lf 3391803) (lf 720654009731645454) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 118756785979406) (lf 1138821)) (node (lf 106113677910173) (lf 1117009265149542484) (lf 8707854113463434182744) (lf 106113677910173)) (node (lf 17114341567) (lf 9150539916047970631720) (lf 17114341567) (lf 17114341567)) (node (lf 13503584177088541540398) (lf 1062958375723958342) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 3020136461) (lf 878294296514854936) (lf 8191345242015231868948) (lf 3020136461)) (node (lf 128104447402149) (lf 7895909108658213191704) (lf 128104447402149) (lf 128104447402149)) (node (lf 102762974726248130400632852) (lf 1116988373153480750) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040503) (lf 8117288043145546956808) (lf 1040503) (lf 1040503))) (node (node (lf 5838675991) (lf 86870747643934) (lf 10737909792) (lf 5838675991)) (node (lf 131403384938639) (lf 8412426952121298173980) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103053766869) (lf 136347495825504) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304358985967) (lf 7305550241306580729868) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33537051025421) (lf 95666840666158) (lf 8560289142783976652842) (lf 33537051025421)) (node (lf 4362543145) (lf 8412471989217083588638) (lf 4362543145) (lf 4362543145)) (node (lf 1099008066820260004) (lf 1071955127135223822) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293455) (lf 120955675049996) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3490145) (lf 6051225691885624573972) (lf 872488965)) (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 1035920280788975656) (lf 141300197695649) (lf 141300197695649)) (node (lf 1007733) (lf 6051162634893771505672) (lf 1007733) (lf 1007733))) (node (node (lf 1171597) (lf 83572212760600) (lf 738675005310926874) (lf 1171597)) (node (lf 96218878664867) (lf 756688307798474776) (lf 96218878664867) (lf 96218878664867)) (node (lf 52232641470535) (lf 1135006070466281524) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956185305) (lf 8191120055436793167880) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 31338296188937) (lf 963877533915988008) (lf 8117540257918819696672) (lf 31338296188937)) (node (lf 7583834153) (lf 9371702679952213475356) (lf 7583834153) (lf 7583834153)) (node (lf 1576329145255452702) (lf 806221308240166920) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70927023841345) (lf 8559955859918876213260) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 86322065875085) (lf 98965375549492) (lf 990910671452045372) (lf 86322065875085)) (node (lf 1531963) (lf 837756399626174494) (lf 1531963) (lf 1531963)) (node (lf 131407143526567) (lf 12013797408) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293467) (lf 8191345237617185357836) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 8781370836397368541204) (lf 2617368583)) (node (lf 95119098552453) (lf 125357412712548) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430036103) (lf 7084387488397454164012) (lf 14430036103) (lf 14430036103)) (node (lf 2023651) (lf 8117206978352254140424) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 878304192388087836) (lf 127553684439066) (lf 14161240211)) (node (lf 59927477723179) (lf 9297969744653746339864) (lf 59927477723179) (lf 59927477723179)) (node (lf 66526963769431) (lf 9298276008120105762874) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846119099) (lf 127552476479496) (lf 16846119099) (lf 16846119099))) (node (node (lf 119309428072601) (lf 878304193461829676) (lf 1044925280483246116) (lf 119309428072601)) (node (lf 93089501971846011145191444) (lf 810733702350274588) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 70925010313305) (lf 1062947927477813256) (lf 70925010313305) (lf 70925010313305)) (node (lf 70926084087873) (lf 720652910220017676) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 52228882915343) (lf 107214866874426) (lf 127556637229126) (lf 52228882915343)) (node (lf 35738222026781) (lf 8412490009113151242280) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129454227497) (lf 1466428) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 8559955861018387841038) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188972293469052934) (lf 3375485) (lf 1044916484390223892) (lf 1188972293469052934)) (node (lf 11745435815) (lf 138551552344176) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 1135001672419639340) (lf 1794187) (lf 1794187)) (node (lf 8389566549) (lf 6272586614173472079880) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525670547) (lf 1135014318951071772) (lf 8707854079378573721626) (lf 117108525670547)) (node (lf 1062944631225090188) (lf 1116976278525444120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967087323) (lf 9298276011418640646208) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 8560280116893024223240) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120409073885339) (lf 1135014320024813612) (lf 118758665027626) (lf 120409073885339)) (node (lf 2023609) (lf 9371909845535072895004) (lf 2023609) (lf 2023609)) (node (lf 64328745951333) (lf 1112507864612274188) (lf 64328745951333) (lf 64328745951333)) (node (lf 3383707) (lf 7305676342096147333132) (lf 3383707) (lf 3383707))) (node (node (lf 18144022470681) (lf 107215269527616) (lf 129757271130206) (lf 18144022470681)) (node (lf 68723570810909) (lf 837761896110571560) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129722662957) (lf 16577691740) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309885) (lf 8560009904213916385294) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 129751902421006) (lf 1138823)) (node (lf 10805813401) (lf 1144030862913814612) (lf 8707908156658962727000) (lf 10805813401)) (node (lf 12819226783) (lf 963862686750916648) (lf 12819226783) (lf 12819226783)) (node (lf 17047609518) (lf 999917876545306712) (lf 17047609518) (lf 17047609518))) (node (node (lf 11611119757) (lf 878297595049787416) (lf 8560289130689348747284) (lf 11611119757)) (node (lf 1044936279962468516) (lf 6198817661073102192664) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311307530389) (lf 837768494254080052) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089207) (lf 90169080578056) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 1144021518340046878) (lf 1044923081459990560) (lf 10268893319)) (node (lf 1071952929991475342) (lf 9371657643955939688476) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138553297944788) (lf 1144050653250650208) (lf 138553297944788) (lf 138553297944788)) (node (lf 140204578824415) (lf 8707502790911056789516) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 33537319477269) (lf 1144021519413788718) (lf 8781713122063677227050) (lf 33537319477269)) (node (lf 8120639529) (lf 6420241643651337650206) (lf 8120639529) (lf 8120639529)) (node (lf 57731273482311) (lf 16577101844) (lf 57731273482311) (lf 57731273482311)) (node (lf 3227925) (lf 130851279847436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 7969687075554907602964) (lf 2483134469)) (node (lf 55528894341157) (lf 126456924258400) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922720) (lf 1134999473396514856) (lf 140750441922720) (lf 140750441922720)) (node (lf 974931) (lf 7305541231908302716936) (lf 974931) (lf 974931))) (node (node (lf 1155209) (lf 1134990678310223896) (lf 8117333089037425393690) (lf 1155209)) (node (lf 783720904639398026) (lf 6862963498122637312024) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122610110882003) (lf 9298023806540972556346) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445854497302812229816) (lf 9445498652451324379144) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252196339615170568) (lf 1026927928699289640) (lf 8781623044573571514400) (lf 84628054252196339615170568)) (node (lf 1369155863667130408) (lf 7822194192156302082076) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 140202699579551) (lf 806234502379896840) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023743073) (lf 5903651734897633214476) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 121506840682637) (lf 1135006071473012788) (lf 1071975465952673852) (lf 121506840682637)) (node (lf 34638576050203) (lf 86868935573534) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870068535266394278) (lf 1112507865954451488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277089) (lf 8560289126291302236172) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208302727) (lf 3391859) (lf 8117306064141126238228) (lf 11208302727)) (node (lf 99517413499013) (lf 1135032463510175844) (lf 99517413499013) (lf 99517413499013)) (node (lf 1777863) (lf 7896071249239915102252) (lf 1777863) (lf 1777863)) (node (lf 2056403) (lf 5682263782215928414216) (lf 2056403) (lf 2056403))) (node (node (lf 46730922074131) (lf 954870333855924252) (lf 7969885237237047148570) (lf 46730922074131)) (node (lf 7315234853) (lf 7896071238244798824472) (lf 7315234853) (lf 7315234853)) (node (lf 53332287332377) (lf 963875880890449984) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926889492541) (lf 8191246156226359771144) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7969822186296669536392) (lf 954870334929666092) (lf 120957285662756) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 837755299040804892) (lf 101716973625493) (lf 101716973625493)) (node (lf 12987084341976450695256) (lf 666609718650896396) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304358969537) (lf 8117288045344570212364) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122606352326807) (lf 1144016569262653498) (lf 120960775323736) (lf 122606352326807)) (node (lf 68723570860085) (lf 783718701655769128) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904835916005) (lf 135804182265916) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 693632411967373326) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 120956211920916) (lf 92919001325703)) (node (lf 11745419399) (lf 1135043458626453624) (lf 11745419399) (lf 11745419399)) (node (lf 892941) (lf 1116987273641852972) (lf 892941) (lf 892941)) (node (lf 7852433461) (lf 7969687068957837836296) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 774706006654812190) (lf 8707863086577828479002) (lf 99516071190661)) (node (lf 1433647) (lf 9150620972045170425880) (lf 1433647) (lf 1433647)) (node (lf 14967070931) (lf 9150548947436481200212) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527069) (lf 8560289124092278980616) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043492070650799079562) (lf 878304193596047406) (lf 129753781469226) (lf 8043492070650799079562)) (node (lf 1564839) (lf 1026906484464451612) (lf 1564839) (lf 1564839)) (node (lf 13134604255219359170596) (lf 1153057303689166860) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3260681) (lf 8560054939110678544396) (lf 3260681) (lf 3260681))) (node (node (lf 53328528793625) (lf 1135014321366990912) (lf 130857453863016) (lf 53328528793625)) (node (lf 95509714830349899919622172) (lf 9297996775047603634216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139104127590573) (lf 15570722920) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440961) (lf 90169483231246) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7969759129850410778638) (lf 155653)) (node (lf 53330676293657) (lf 116561319559252) (lf 8117540278809540624454) (lf 53330676293657)) (node (lf 8523358271) (lf 8412580081105698816040) (lf 8523358271) (lf 8523358271)) (node (lf 1957999) (lf 15972810803) (lf 1957999) (lf 1957999))) (node (node (lf 1384585) (lf 3539327) (lf 140747421515796) (lf 1384585)) (node (lf 57727112241189) (lf 6198808653873847435288) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134419) (lf 7896071250339426730030) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 8781343808202534502408) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822122132367603810436) (lf 878307491057238046) (lf 9445804907121590779930) (lf 7822122132367603810436)) (node (lf 34637770743823) (lf 6420178592157042720796) (lf 34637770743823) (lf 34637770743823)) (node (lf 9224371956933029675162) (lf 1144030862041284692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703836) (lf 9445777875628221857800) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18143888236565) (lf 963865987097739310) (lf 8191327239711350259754) (lf 18143888236565)) (node (lf 2023575) (lf 1134992876326748188) (lf 2023575) (lf 2023575)) (node (lf 134706081112293) (lf 891811142040076302) (lf 134706081112293) (lf 134706081112293)) (node (lf 3244301) (lf 990868890009960460) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3244383) (lf 8191327224318187470862) (lf 1335435)) (node (lf 1335331) (lf 1026938375871692886) (lf 8781695135152958406748) (lf 1335331)) (node (lf 4362575929) (lf 1116985074618466344) (lf 4362575929) (lf 4362575929)) (node (lf 7584211049) (lf 999920075568562268) (lf 7584211049) (lf 7584211049))) (node (node (lf 148437156880390) (lf 954870333587488792) (lf 720660606801412122) (lf 148437156880390)) (node (lf 32438747504683) (lf 9150296712871999160344) (lf 32438747504683) (lf 32438747504683)) (node (lf 1098999269854716114) (lf 864790090944610356) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950943288) (lf 8707601867903835865096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429708439) (lf 878300894658461736) (lf 122056528871456) (lf 14429708439)) (node (lf 7583686701) (lf 7822176177757792567324) (lf 7583686701) (lf 7583686701)) (node (lf 1826911) (lf 1144039658134306916) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 6272559594774731063308) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33537050976269) (lf 954870335466537012) (lf 14898937916) (lf 33537050976269)) (node (lf 16711622837) (lf 9371720695450234617886) (lf 16711622837) (lf 16711622837)) (node (lf 61029808136231) (lf 84670381785114) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473689) (lf 8707754992490189996044) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 9445426601454356086804) (lf 11074117765)) (node (lf 88255274414894044227608580) (lf 138547794247776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1859779) (lf 7084333445201925619756) (lf 1859779) (lf 1859779)) (node (lf 111830139851395718072385586) (lf 5460875831733246869512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 878294296783290396) (lf 1044919782925107226) (lf 1812111379)) (node (lf 3020251173) (lf 774702706307989528) (lf 3020251173) (lf 3020251173)) (node (lf 9076770979996205891734) (lf 1135009369001033786) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389615675) (lf 1044909887320457224) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280507029) (lf 1116999921246863400) (lf 765702100633337892) (lf 119307280507029)) (node (lf 1482931) (lf 9297933718055750565916) (lf 1482931) (lf 1482931)) (node (lf 1144036915530088606) (lf 1112497968739041288) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889590849) (lf 7969687071156861091852) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 990879889489084556) (lf 954865384912748602) (lf 1153043558988234812) (lf 990879889489084556)) (node (lf 855786745484361882) (lf 1134993975838375966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 62129454243941) (lf 972875936809287716) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457321) (lf 9445795892225754628108) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 7969759133148945661972) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 1117019164512288870) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15637995657) (lf 954857685445673004) (lf 15637995657) (lf 15637995657)) (node (lf 9224480056518695862450) (lf 7969660047360073564168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 1026927927893983260) (lf 8191327230915257237530) (lf 46732801187861)) (node (lf 59927477723149) (lf 7896161310237346398232) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311441764505) (lf 1144019866924875840) (lf 119311441764505) (lf 119311441764505)) (node (lf 114852675792889672658419772) (lf 8117540244724680163336) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 32437673615379) (lf 1026927928967725100) (lf 140748495257636) (lf 32437673615379)) (node (lf 466967) (lf 7896071240443822080028) (lf 466967) (lf 466967)) (node (lf 1859683) (lf 1112482575844458508) (lf 1859683) (lf 1859683)) (node (lf 141304291852480) (lf 90169349013516) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 7010483411371519295630) (lf 963877535526600768) (lf 140751984918616) (lf 7010483411371519295630)) (node (lf 35738221977629) (lf 8486313014205142695976) (lf 35738221977629) (lf 35738221977629)) (node (lf 16712016101) (lf 16577511494) (lf 16712016101) (lf 16712016101)) (node (lf 3473719) (lf 9445426598155821203470) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 990869989521588238) (lf 286739)) (node (lf 10625756967207516225560) (lf 1035944475614822484) (lf 8707863110767084290118) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 9371810772940340330536) (lf 12953575611) (lf 12953575611)) (node (lf 69826438291503) (lf 17181892736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 711652313336627224) (lf 8560262109091584475156) (lf 1269899)) (node (lf 57727112224777) (lf 6862891440528599253016) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133264076821) (lf 95665028595758) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 720650711196762120) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 107212987695134) (lf 7969759139746015428640) (lf 7822230220957885309060)) (node (lf 105015105904783) (lf 7822131141761518780444) (lf 105015105904783) (lf 105015105904783)) (node (lf 68725987057693) (lf 125351842578528) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634747966) (lf 6051171644292049518604) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15944730714125) (lf 1026916381881040942) (lf 9445705836725881471018) (lf 15944730714125)) (node (lf 3825639465) (lf 6420223629252828135454) (lf 3825639465) (lf 3825639465)) (node (lf 1099008067021611234) (lf 999897533097164814) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211535) (lf 1152998479011217420) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3375457) (lf 9445732842930482954254) (lf 1597603)) (node (lf 15235063971) (lf 1117010364661170262) (lf 9445777922907221852254) (lf 15235063971)) (node (lf 8657575969) (lf 1026913081534218280) (lf 8657575969) (lf 8657575969)) (node (lf 8657969257) (lf 5239505895649074839560) (lf 8657969257) (lf 8657969257))) (node (node (lf 11745353871) (lf 1026904287253135384) (lf 8191075029336124031002) (lf 11745353871)) (node (lf 1342104577880981547) (lf 756688306724732952) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1098999269854716052) (lf 1135006070466150452) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 141303956283625) (lf 93467615510536) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143619751945) (lf 878307491728326696) (lf 140748226822176) (lf 18143619751945)) (node (lf 4362444841) (lf 756690506821730332) (lf 4362444841) (lf 4362444841)) (node (lf 69825364418591) (lf 1144050653250650224) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 7969660049559096819724) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521223397525) (lf 1026919680415924276) (lf 17180917820) (lf 88521223397525)) (node (lf 12416524441) (lf 783713204097630238) (lf 12416524441) (lf 12416524441)) (node (lf 131407277777095) (lf 1112507865551798298) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195163) (lf 8707836057283482812428) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1006706695) (lf 3309935) (lf 8117288049742616723476) (lf 1006706695)) (node (lf 125905692565667) (lf 1035953267949748324) (lf 125905692565667) (lf 125905692565667)) (node (lf 179227241013254) (lf 8412526040109193527340) (lf 179227241013254) (lf 179227241013254)) (node (lf 2007251) (lf 6272532570977943535624) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 810733704162213916) (lf 118757591285786) (lf 10403094675)) (node (lf 33538124898341) (lf 783709905562746904) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332287348821) (lf 1116994970223247418) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980598971) (lf 118756383326216) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307817394325) (lf 878297596391964716) (lf 11006345252) (lf 119307817394325)) (node (lf 1482805) (lf 6862999529118679597084) (lf 1482805) (lf 1482805)) (node (lf 70925010329689) (lf 1112511162878771208) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926621089889) (lf 8707556834106585333772) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 18144022454287) (lf 1026927929907249210) (lf 118760544075846) (lf 18144022454287)) (node (lf 9224227823600260169882) (lf 6862963506918730334248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243881) (lf 972870983906385962) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178801) (lf 81373390077966) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061028098481635332) (lf 3539321) (lf 9932603412) (lf 9740061028098481635332)) (node (lf 8412526040113757855876) (lf 136348770959472) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638143113) (lf 9371909854331165917228) (lf 15638143113) (lf 15638143113)) (node (lf 8121131093) (lf 8781316786604770230280) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516071190675) (lf 1116978478823964700) (lf 9445705827929788448794) (lf 99516071190675)) (node (lf 130303739076749) (lf 963853889584152600) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368537) (lf 1116998268758130752) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792886373586534460) (lf 8781623031379431981064) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1270046982634954770) (lf 1116987274916986924) (lf 972870983906459690) (lf 1270046982634954770)) (node (lf 1564857) (lf 9298023790048298139676) (lf 1564857) (lf 1564857)) (node (lf 15504007331) (lf 16577036300) (lf 15504007331) (lf 15504007331)) (node (lf 3416479) (lf 8560027917512914272268) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843072142) (lf 1026927930309902400) (lf 130856648556636) (lf 8191210140627843072142)) (node (lf 68723839311901) (lf 9371756729744811786280) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117020816129425576) (lf 16577658968) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178813) (lf 87970459942926) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 120955809267726) (lf 1204357)) (node (lf 10805829785) (lf 1117009268907638868) (lf 8781641089758406606936) (lf 10805829785)) (node (lf 12819325103) (lf 9298113868637915480104) (lf 12819325103) (lf 12819325103)) (node (lf 140203773452463) (lf 1153030368271532102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1206988891270258692) (lf 774702708119928856) (lf 8560280123490093989908) (lf 1206988891270258692)) (node (lf 128105521160357) (lf 702645111196188696) (lf 128105521160357) (lf 128105521160357)) (node (lf 12544308436063486623764) (lf 1144009971320356910) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974951) (lf 8191075019440519381000) (lf 974951) (lf 974951))) (node (node (lf 5838725143) (lf 107212987826206) (lf 972865486348320800) (lf 5838725143)) (node (lf 131404458745999) (lf 711654510547943452) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510733455517) (lf 138546787516512) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304358985951) (lf 7969633027961332547596) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 51129237069837) (lf 107214061568046) (lf 8707863095373921501226) (lf 51129237069837)) (node (lf 4362543129) (lf 8486258965512056012830) (lf 4362543129) (lf 4362543129)) (node (lf 1099008067021611172) (lf 1153019920428040206) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326223) (lf 122055186694156) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 6272586620770541846548) (lf 1409359877)) (node (lf 29140078370853) (lf 1144031966183538774) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624272032) (lf 9150620980841263448104) (lf 106115624272032) (lf 106115624272032)) (node (lf 958563) (lf 6272523563778688778248) (lf 958563) (lf 958563))) (node (node (lf 1171593) (lf 107212585173016) (lf 90170288537626) (lf 1171593)) (node (lf 102816082665643) (lf 9150341748868272947224) (lf 102816082665643) (lf 102816082665643)) (node (lf 52232641372183) (lf 1144013269855240244) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956054201) (lf 8560054936911655288840) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48930482233353) (lf 92368305651752) (lf 8191327234213792120864) (lf 48930482233353)) (node (lf 1369129474180087848) (lf 6641602571436743295004) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 140202699612375) (lf 806222407751811080) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023808625) (lf 8707529812508821061644) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 121506572230805) (lf 107214464221236) (lf 999917870841004092) (lf 121506572230805)) (node (lf 34638710399003) (lf 864777996316704798) (lf 34638710399003) (lf 34638710399003)) (node (lf 127008828350631) (lf 16577200160) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178785) (lf 8560280119092047478796) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 738671706776043540) (lf 4764852231)) (node (lf 125905692598437) (lf 1117018061242564708) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 837764096207568940) (lf 15503777927) (lf 15503777927)) (node (lf 2023635) (lf 8190993954647226564616) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 864776899690758172) (lf 129752707727386) (lf 7748434236364146507923)) (node (lf 59926403964941) (lf 837753101091291160) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332287348761) (lf 954868680561950784) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144052860663316666) (lf 129751499767816) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 6789122479188201341064) (lf 864785695783780396) (lf 1062939679261163556) (lf 6789122479188201341064)) (node (lf 93091568025198314593337380) (lf 9150395794262824747036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555800609) (lf 1153019920025387016) (lf 53332555800609) (lf 53332555800609)) (node (lf 116061638510497148122693696) (lf 87970325725196) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 88521357615255) (lf 1116994971498381370) (lf 129755660517446) (lf 88521357615255)) (node (lf 68723839311931) (lf 774711502401011752) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500738601) (lf 2023484) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326257) (lf 5903651735997144842254) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1188972293469052932) (lf 3391869) (lf 1153002877057728532) (lf 1188972293469052932)) (node (lf 15503532199) (lf 139647305891952) (lf 15503532199) (lf 15503532199)) (node (lf 14631321738) (lf 1144008871808598060) (lf 14631321738) (lf 14631321738)) (node (lf 8389566517) (lf 693629113432489992) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 1144021518205829148) (lf 8781641055673546145818) (lf 117110136283283)) (node (lf 129753983303820) (lf 1134990677303361560) (lf 129753983303820) (lf 129753983303820)) (node (lf 14832853203) (lf 9372062987713613070400) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719085) (lf 8707854069482969071624) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120409073901723) (lf 1144021519279570988) (lf 120957688315946) (lf 120409073901723)) (node (lf 1564851) (lf 85769423945756) (lf 1564851) (lf 1564851)) (node (lf 59930430971941) (lf 1112510063635562508) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178761) (lf 7969759128750899150860) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749213) (lf 1116998270033264704) (lf 130856782774366) (lf 35736342749213)) (node (lf 68723570745373) (lf 8486340035802906968104) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727060930605) (lf 14899634270) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 8707583856803861233678) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 130851414065166) (lf 1204359)) (node (lf 106113677893785) (lf 1144030866671910996) (lf 8781713147352444665944) (lf 106113677893785)) (node (lf 17114325167) (lf 9150548923247225389096) (lf 17114325167) (lf 17114325167)) (node (lf 139654017630382) (lf 1112511168247480408) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 774704907278172292) (lf 878300893584719896) (lf 8781650059574266019860) (lf 774704907278172292)) (node (lf 1044928033423917192) (lf 6346391613663047041048) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510330785941) (lf 9150422829054728552500) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023655) (lf 7305649318299359805448) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 774711504212951080) (lf 1153009474127495200) (lf 14429659287)) (node (lf 1071961176664260750) (lf 6346436651858344083484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510666338460) (lf 1144052852273938528) (lf 121510666338460) (lf 121510666338460)) (node (lf 140204578824383) (lf 9445372553860781031436) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 51129505521685) (lf 837768496066019380) (lf 9445795908718429044778) (lf 51129505521685)) (node (lf 8120639513) (lf 7084324430306089467934) (lf 8120639513) (lf 8120639513)) (node (lf 61029942616135) (lf 972875935735545876) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277077) (lf 140746884644876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 8117261028144852451348) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 9329049696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231119008) (lf 1144006672785473576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1007715) (lf 8117197971152999383048) (lf 1007715) (lf 1007715))) (node (node (lf 1319053) (lf 1135014318682636312) (lf 8781415875692177211418) (lf 1319053)) (node (lf 837765199746654346) (lf 7084324427007554584600) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 122610110881991) (lf 7896161328929044070458) (lf 122610110881991) (lf 122610110881991)) (node (lf 9187586568371679461560) (lf 9127297032) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84628054252200188107210760) (lf 1035935127954047016) (lf 8191345248612301635616) (lf 84628054252200188107210760)) (node (lf 1369155863667114024) (lf 7895981168451274506268) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 139652943790294) (lf 806237800914829320) (lf 139652943790294) (lf 139652943790294)) (node (lf 70927023743041) (lf 6051225687487578062860) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 121506572181645) (lf 1135014320561684532) (lf 1153040260453302332) (lf 121506572181645)) (node (lf 67623924883483) (lf 1026907583976079390) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076843046387410583718) (lf 1044933530578911264) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195173) (lf 8707863078881247084556) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3539315) (lf 8191093040436098662420) (lf 13355786375)) (node (lf 125906229502117) (lf 1144039659006836836) (lf 125906229502117) (lf 125906229502117)) (node (lf 1908935) (lf 864785692898099244) (lf 1908935) (lf 1908935)) (node (lf 2056371) (lf 6051198663690790535176) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122323) (lf 963856091493089308) (lf 8117459189826991996954) (lf 46732801122323)) (node (lf 4094009357) (lf 864774697781821464) (lf 4094009357) (lf 4094009357)) (node (lf 66526426865689) (lf 1026926274868412480) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889361469) (lf 8560181037701221892104) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7969822190145161576584) (lf 963877534184423468) (lf 122056797306916) (lf 7969822190145161576584)) (node (lf 134702322458773) (lf 837755300114546716) (lf 134702322458773) (lf 134702322458773)) (node (lf 106390194929471084095537184) (lf 1112470481216372748) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224751809) (lf 8191075021639542636556) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 122608365609119) (lf 1144021520219095098) (lf 122060286967896) (lf 122608365609119)) (node (lf 33539064438813) (lf 6862999535715749363752) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257893) (lf 127555362160700) (lf 15638257893) (lf 15638257893)) (node (lf 3506485) (lf 84671925010446) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11342520453) (lf 3359103) (lf 122055723565076) (lf 11342520453)) (node (lf 15503581351) (lf 1144050654123114616) (lf 15503581351) (lf 15503581351)) (node (lf 5839167571) (lf 1135001672419770412) (lf 5839167571) (lf 5839167571)) (node (lf 16980582645) (lf 8117261021547782684680) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108257235077) (lf 783713205909569566) (lf 8781650062872800903194) (lf 117108257235077)) (node (lf 3154468879) (lf 1116976278525575192) (lf 3154468879) (lf 3154468879)) (node (lf 16846151899) (lf 1026937269984690260) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345131228) (lf 8707863076682223829000) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8043618172539944263818) (lf 864786795295408174) (lf 130853293113386) (lf 8043618172539944263818)) (node (lf 1564823) (lf 9150611967044938924060) (lf 1564823) (lf 1564823)) (node (lf 13134604257418583777316) (lf 806229005224329230) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3293449) (lf 9445498654650347634700) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293663) (lf 1144019867797536832) (lf 140753058660456) (lf 53330676293663)) (node (lf 95509714816837451367415836) (lf 9371783751342576058408) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16913375460) (lf 15570231400) (lf 16913375460) (lf 16913375460)) (node (lf 3506497) (lf 8117306060842591354894) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 8117333082440355627022) (lf 286725)) (node (lf 10625612834976808796184) (lf 1026937272601968724) (lf 8191327255104513048646) (lf 10625612834976808796184)) (node (lf 4228341791) (lf 864783494948585512) (lf 4228341791) (lf 4228341791)) (node (lf 69826572574823) (lf 15973376110) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11342651529) (lf 3309953) (lf 8707754996888236507156) (lf 11342651529)) (node (lf 57727112241161) (lf 6346382606463792283672) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 864786792409727022) (lf 14698569875) (lf 14698569875)) (node (lf 16980549845) (lf 9445426594857286320136) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230220957885309074) (lf 954849991749959710) (lf 90170691190816) (lf 7822230220957885309074)) (node (lf 61026049810447) (lf 6641539521041959993372) (lf 61026049810447) (lf 61026049810447)) (node (lf 1810525) (lf 1035945568885276758) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 5460875833932270125068) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 18143888236557) (lf 963877534318641198) (lf 8560262121186212380714) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 1144000075715706908) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 130307766132901) (lf 972875935332892686) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 999876089398919180) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3277151) (lf 9445705821332718682126) (lf 1597579)) (node (lf 2885984291) (lf 1035945575126450262) (lf 9445777921807710224476) (lf 2885984291)) (node (lf 4362575905) (lf 1134999473396383784) (lf 4362575905) (lf 4362575905)) (node (lf 8657969263) (lf 1044957171353976926) (lf 8657969263) (lf 8657969263))) (node (node (lf 148437157003279) (lf 963877532842246168) (lf 87971265249306) (lf 148437157003279)) (node (lf 32438747488291) (lf 6641584554839210524696) (lf 32438747488291) (lf 32438747488291)) (node (lf 990910679573217428) (lf 864790092018352180) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 113643749955258445950812216) (lf 8781388844198808289288) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 837761898996252712) (lf 127554087092256) (lf 14429642887)) (node (lf 4362461225) (lf 756690505747988508) (lf 4362461225) (lf 4362461225)) (node (lf 69825498701911) (lf 1117019159479058534) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 666609714691473420) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 51129237020685) (lf 963877534721294388) (lf 15570108476) (lf 51129237020685)) (node (lf 12953526441) (lf 7084333437505344225310) (lf 12953526441) (lf 12953526441)) (node (lf 108203214782563847118798886) (lf 12013748250) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490073) (lf 9445624755439914237964) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 720657308266528788) (lf 11074183301)) (node (lf 95119098552483) (lf 138551552344160) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630279) (lf 783720899605282860) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 5682236760618164142088) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 774704907143184412) (lf 1071941381091983386) (lf 1812127763)) (node (lf 4094009387) (lf 9150359763266782461976) (lf 4094009387) (lf 4094009387)) (node (lf 9076798002144061472918) (lf 1026922977138868282) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523833403) (lf 1062924286098374664) (lf 8523833403) (lf 8523833403))) (node (node (lf 119307817394327) (lf 1134999474403246120) (lf 93469494558756) (lf 119307817394327)) (node (lf 1532083) (lf 6641611578635998052380) (lf 1532083) (lf 1532083)) (node (lf 53332690051161) (lf 972875934930239496) (lf 53332690051161) (lf 53332690051161)) (node (lf 70926889525345) (lf 8117261023746805940236) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 990878240020267148) (lf 102263910301754) (lf 1062977062656868412) (lf 990878240020267148)) (node (lf 1126004372998078634) (lf 1144001175227334686) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500755045) (lf 1112507866222886948) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162411) (lf 5682263785514463297550) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 8117333085738890510356) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 1135033559263707238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1908953) (lf 9150539918246993887276) (lf 1908953) (lf 1908953)) (node (lf 2007157) (lf 8117233999950018412552) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122309) (lf 1035935127148740636) (lf 8560262112390119358490) (lf 46732801122309)) (node (lf 95119232770189) (lf 954846690329395224) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885015) (lf 1026926275673751616) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 8191327221019652587528) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404224882845128286226) (lf 1035935128222482476) (lf 8191327236412815376420) (lf 10404224882845128286226)) (node (lf 516119) (lf 864776896805077020) (lf 516119) (lf 516119)) (node (lf 6913040483) (lf 98415686418444) (lf 6913040483) (lf 6913040483)) (node (lf 141304157634752) (lf 7969732107153134878732) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 8191075032088930599054) (lf 105562445185088) (lf 122060555403356) (lf 8191075032088930599054)) (node (lf 68723839311925) (lf 810740299420041256) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835899561) (lf 14496235571) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522871) (lf 6051252710184853962766) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1161947396767268868) (lf 3375445) (lf 1152999578522845198) (lf 1161947396767268868)) (node (lf 10625756967207516209176) (lf 116557561593940) (lf 8781713137456840015942) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 7896161319033439420456) (lf 12953575599) (lf 12953575599)) (node (lf 1648379043718676526) (lf 999907980940656710) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1400971) (lf 878288798956634136) (lf 8707836061681529323540) (lf 1400971)) (node (lf 7046766601) (lf 7084252369413516525592) (lf 7046766601) (lf 7046766601)) (node (lf 12544308438262711230546) (lf 1116988373153349678) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16443416757) (lf 87970057289736) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 1026907585788018718) (lf 8191120068630932701216) (lf 1237015)) (node (lf 131404458746027) (lf 7895918118056491204636) (lf 131404458746027) (lf 131404458746027)) (node (lf 68725718556701) (lf 1144039658134208608) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634616894) (lf 639588116927201292) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025429) (lf 1026927929101942830) (lf 8560280135584721895466) (lf 33537051025429)) (node (lf 3825639449) (lf 7084306415907579953182) (lf 3825639449) (lf 3825639449)) (node (lf 1062977070778040484) (lf 1044933529370951694) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3244303) (lf 108861046964236) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 8707908115977032499214) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1117010368419266646) (lf 8781713150650979549278) (lf 11476983971)) (node (lf 96718788228421268288241696) (lf 9150611973642008690728) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13577380161132323242088) (lf 5460866824533992112136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 783713206178758790) (lf 1026927927625547800) (lf 8560009910810986151962) (lf 783713206178758790)) (node (lf 1342104577746755618) (lf 8412471985918548705304) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1761367) (lf 9150620987438333214772) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 7305676339897124077576) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48930482233365) (lf 954855489308098600) (lf 7969885240535582031904) (lf 48930482233365)) (node (lf 7583670313) (lf 9150341751067296202780) (lf 7583670313) (lf 7583670313)) (node (lf 1576329145255452758) (lf 1144052852273938544) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70927023841393) (lf 8117234002149041668108) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88521223397517) (lf 1026927929504596020) (lf 972886377069330492) (lf 88521223397517)) (node (lf 16711622825) (lf 810734801861902366) (lf 16711622825) (lf 16711622825)) (node (lf 131407277777063) (lf 999897533902471194) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244315) (lf 8781623033578455236620) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 8191075026037589147668) (lf 4764803079)) (node (lf 125906229436579) (lf 1035953271707844708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1468229559387742214) (lf 810742498443296812) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2007219) (lf 639585917903945736) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 878300893853155356) (lf 120956614574106) (lf 14161191059)) (node (lf 24741897609229) (lf 7084360455804573614104) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 1135009369001164858) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114816731) (lf 120955406614536) (lf 17114816731) (lf 17114816731))) (node (node (lf 101715094446217) (lf 878300894926897196) (lf 972867685371576356) (lf 101715094446217)) (node (lf 33538661720085) (lf 7084360458003596869660) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690018337) (lf 1044933528968298504) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926621089857) (lf 8781343810401557757964) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 52229017165851) (lf 1035935129162006586) (lf 120959567364166) (lf 52229017165851)) (node (lf 35738222026805) (lf 7084324435803647606824) (lf 35738222026805) (lf 35738222026805)) (node (lf 66527500754985) (lf 972870985987063850) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 7969660050658608447502) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188963496369373188) (lf 3187075) (lf 972858889278554132) (lf 1188963496369373188)) (node (lf 3154452519) (lf 136352529055856) (lf 3154452519) (lf 3154452519)) (node (lf 127557845958792) (lf 94565516967980) (lf 127557845958792) (lf 127557845958792)) (node (lf 8121131061) (lf 9445399573259522048008) (lf 8121131061) (lf 8121131061))) (node (node (lf 117108257235091) (lf 1116999920441557020) (lf 8191345245313766752282) (lf 117108257235091)) (node (lf 95119165653132) (lf 9150548914451132366872) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711884953) (lf 1135012667536048192) (lf 16711884953) (lf 16711884953)) (node (lf 141304224768237) (lf 9445705818034183798792) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1270046982769172498) (lf 1116999921515298860) (lf 1044928579018129450) (lf 1270046982769172498)) (node (lf 1515687) (lf 954848890426392604) (lf 1515687) (lf 1515687)) (node (lf 1035953273856082082) (lf 891811141905858572) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3514795) (lf 8707601870102859120652) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 1035935129564659776) (lf 140752253354076) (lf 8191210140077751713934)) (node (lf 33538661785629) (lf 7084387486198430908456) (lf 33538661785629) (lf 33538661785629)) (node (lf 1941613) (lf 14764703795) (lf 1941613) (lf 1941613)) (node (lf 3195197) (lf 7969714093854136991758) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 122055320911886) (lf 1335429)) (node (lf 106113677910169) (lf 1135023663659057236) (lf 8560289168072744091736) (lf 106113677910169)) (node (lf 12819325087) (lf 9371900844932887904296) (lf 12819325087) (lf 12819325087)) (node (lf 17047609574) (lf 990910677290549336) (lf 17047609574) (lf 17047609574))) (node (node (lf 10537246853) (lf 878296495538143256) (lf 8781641052375011262484) (lf 10537246853)) (node (lf 128104447385737) (lf 702645112269930520) (lf 128104447385737) (lf 128104447385737)) (node (lf 12544308438262711230484) (lf 7084387492795500675124) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 974935) (lf 8560009900915381501960) (lf 974935) (lf 974935))) (node (node (lf 10268893331) (lf 1116979578335592478) (lf 990879885126238240) (lf 10268893331)) (node (lf 855780147877691534) (lf 9150296715071022415900) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 139103053766813) (lf 139646433362016) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358887647) (lf 8190993956846249820172) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51131384569883) (lf 1116988374428614702) (lf 8781650071668893925418) (lf 51131384569883)) (node (lf 8120705081) (lf 756691606333358110) (lf 8120705081) (lf 8120705081)) (node (lf 1892455) (lf 81371846901780) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 127552744914956) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 693635710502256660) (lf 2483101701)) (node (lf 55528357437477) (lf 125353654517856) (lf 55528357437477) (lf 55528357437477)) (node (lf 140750441922744) (lf 9298194933431208296488) (lf 140750441922744) (lf 140750441922744)) (node (lf 958547) (lf 630578718649188360) (lf 958547) (lf 958547))) (node (node (lf 1319055) (lf 1116976279800709144) (lf 7969732114849716273178) (lf 1319055)) (node (lf 102815948431523) (lf 9371702677753190219800) (lf 102815948431523) (lf 102815948431523)) (node (lf 103367511432038939215151126) (lf 864793389479493690) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360920) (lf 8707628889501600137224) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054144109948558278664) (lf 107213658783784) (lf 8560262115688654241824) (lf 84628054144109948558278664)) (node (lf 1369155862459154472) (lf 6862963500321660567580) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 122610245099679) (lf 806229004821676040) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023808609) (lf 8781316788803793485836) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 121506572230797) (lf 1116991672963498036) (lf 1044953867785797692) (lf 121506572230797)) (node (lf 33539064422427) (lf 864777997390446622) (lf 33539064422427) (lf 33539064422427)) (node (lf 131407143297191) (lf 891811143248035872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 8781641047976964751372) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 90169885884436) (lf 9597689991)) (node (lf 125906229469349) (lf 1117018065000661092) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 9297996777246626889772) (lf 127008023044231) (lf 127008023044231)) (node (lf 2023603) (lf 8707502788712033533960) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 878307490923020316) (lf 130852219371546) (lf 1220629)) (node (lf 4094009381) (lf 9150422813661565763608) (lf 4094009381) (lf 4094009381)) (node (lf 66526426882073) (lf 954868681635692608) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 130851011411976) (lf 2072701) (lf 2072701))) (node (node (lf 7969714099905612644488) (lf 878307491996762156) (lf 108862657576996) (lf 7969714099905612644488)) (node (lf 93091568025198314593337364) (lf 9297969746852769595420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 70925010313249) (lf 806222408020246540) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002361) (lf 7305631306099873546252) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 105014166282395) (lf 1135009370007896122) (lf 130855172161606) (lf 105014166282395)) (node (lf 33539064504365) (lf 9150359772062875484200) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642281) (lf 118759269007420) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 6051225688587089690638) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10268778631) (lf 3416479) (lf 108861583835156) (lf 10268778631)) (node (lf 11745419427) (lf 139651063988336) (lf 11745419427) (lf 11745419427)) (node (lf 893021) (lf 1026915280557473836) (lf 893021) (lf 893021)) (node (lf 7852564565) (lf 84671522357256) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516339658901) (lf 756691608145297438) (lf 9445723842328297963546) (lf 99516339658901)) (node (lf 1062944631225090188) (lf 1143997876692320280) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16846135515) (lf 9372081002112122585152) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719069) (lf 8781641045777941495816) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 120409073868947) (lf 878300895061114926) (lf 122057199960106) (lf 120409073868947)) (node (lf 1466535) (lf 1116978477548699676) (lf 1466535) (lf 1466535)) (node (lf 13134604257418583777378) (lf 999897532962947084) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3211529) (lf 8117333081340843999244) (lf 3211529) (lf 3211529))) (node (node (lf 53328528793629) (lf 1116999922857476160) (lf 140752387571806) (lf 53328528793629)) (node (lf 95507501207548606221221916) (lf 837761897184313384) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68726792429613) (lf 16577708126) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 6272631653468280750094) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3195229) (lf 140747018862606) (lf 1335431)) (node (lf 12953329821) (lf 117657073090646) (lf 9445795934007196483672) (lf 12953329821)) (node (lf 17114325151) (lf 1026913080728879144) (lf 17114325151) (lf 17114325151)) (node (lf 62129856946281) (lf 1044953872819093592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 864774700667502616) (lf 8707908119275567382548) (lf 1171471)) (node (lf 1044936279962468488) (lf 7084261376612771282968) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007239381) (lf 9297996781644673400884) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023639) (lf 7969732104954111623176) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 878296496611885096) (lf 108862389141536) (lf 10671546515)) (node (lf 1071961176664227982) (lf 6420223628153316507676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138553297944732) (lf 1035953266137808996) (lf 138553297944732) (lf 138553297944732)) (node (lf 140203773386943) (lf 5682263784414951669772) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 33537319477261) (lf 878304193998700596) (lf 13288128572) (lf 33537319477261)) (node (lf 12953526453) (lf 7895981169550786134046) (lf 12953526453) (lf 12953526453)) (node (lf 61029942616103) (lf 1112507865149145108) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375385) (lf 7969885229540465754124) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 8191048004439824875540) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 13087146080) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441873568) (lf 9298275998224501112872) (lf 140750441873568) (lf 140750441873568)) (node (lf 1007699) (lf 8190984947447971807240) (lf 1007699) (lf 1007699))) (node (node (lf 1319049) (lf 711654512359882780) (lf 10335256602) (lf 1319049)) (node (lf 837764100167843978) (lf 7822194189957278826520) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122609976631495) (lf 954865383100809274) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 891787497708158984) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107194376) (lf 92368305782824) (lf 8560280130087163756576) (lf 84628054252200188107194376)) (node (lf 434227) (lf 774704904257503260) (lf 434227) (lf 434227)) (node (lf 122610177982622) (lf 98415417982984) (lf 122610177982622) (lf 122610177982622)) (node (lf 70927023611969) (lf 693631312455745548) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 720662262378037388) (lf 1144021519816441908) (lf 999920069864292412) (lf 720662262378037388)) (node (lf 94905178124558541550665754) (lf 1035914783230836766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266164902) (lf 806237802793877540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 8781650055176219508748) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 8560027921910960783380) (lf 10134610055)) (node (lf 125905692565637) (lf 1144039662764933220) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630345) (lf 864785693971841068) (lf 1630345) (lf 1630345)) (node (lf 1859795) (lf 6272559592575707807752) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 85771235885084) (lf 8191246166121964421146) (lf 29139004497941)) (node (lf 7315365933) (lf 864774698855563288) (lf 7315365933) (lf 7315365933)) (node (lf 66526963769369) (lf 105560633245760) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366077) (lf 8707754990291166740488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7969822190145161560200) (lf 94567328907308) (lf 127554355527716) (lf 7969822190145161560200)) (node (lf 1098979476296319140) (lf 9150422815860589019164) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12987084341976450695200) (lf 806229005090111500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304291885304) (lf 8560009903114404757516) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 122606218076303) (lf 954868683447631936) (lf 127557845188696) (lf 122606218076303)) (node (lf 68723570860077) (lf 7084360464600666636328) (lf 68723570860077) (lf 68723570860077)) (node (lf 16712016103) (lf 129754385449020) (lf 16712016103) (lf 16712016103)) (node (lf 3522869) (lf 7969687072256372719630) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122437) (lf 3383707) (lf 127553281785876) (lf 1122437)) (node (lf 15503515783) (lf 1144050657881211000) (lf 15503515783) (lf 15503515783)) (node (lf 14430150867) (lf 1144008871808729132) (lf 14430150867) (lf 14430150867)) (node (lf 16712114405) (lf 8191047997842755108872) (lf 16712114405) (lf 16712114405))) (node (node (lf 117110136316053) (lf 878297595452440606) (lf 8707908122574102265882) (lf 117110136316053)) (node (lf 7449468971) (lf 9298275989428408090648) (lf 7449468971) (lf 7449468971)) (node (lf 14967070875) (lf 116555749523540) (lf 14967070875) (lf 14967070875)) (node (lf 1153060609606975724) (lf 8781650052977196253192) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8043618171440365453450) (lf 878307492130979886) (lf 140748897910826) (lf 8043618171440365453450)) (node (lf 2023615) (lf 1035913683719208988) (lf 2023615) (lf 2023615)) (node (lf 130307766132963) (lf 806232303759261710) (lf 130307766132963) (lf 130307766132963)) (node (lf 3326217) (lf 9395732492) (lf 3326217) (lf 3326217))) (node (node (lf 35736342732825) (lf 1144021520621748288) (lf 130857722298476) (lf 35736342732825)) (node (lf 95509714830349899516968988) (lf 7822284270745919422504) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15906668716) (lf 16577790056) (lf 15906668716) (lf 15906668716)) (node (lf 3522881) (lf 8191093037137563779086) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 9529950222) (lf 155655)) (node (lf 10625756950164884652056) (lf 1026937276360065108) (lf 8707836089169320017990) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 9150449844055423057960) (lf 8523341883) (lf 8523341883)) (node (lf 62129856897071) (lf 16577839214) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155211) (lf 702645114081869848) (lf 8117540251321749930004) (lf 1155211)) (node (lf 2751766537) (lf 6420169582758764707864) (lf 2751766537) (lf 2751766537)) (node (lf 8043744303020015894674) (lf 954858784957300782) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549813) (lf 6051252706886319079432) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230218758660702340) (lf 963877533244899358) (lf 7969732118148251156512) (lf 7822230218758660702340)) (node (lf 96218744414351) (lf 6862900449926877265948) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057749) (lf 117655261151318) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 5682236762817187397644) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477275) (lf 95666840535086) (lf 8707836073776157229098) (lf 33537319477275)) (node (lf 1515577) (lf 9298275991627431346204) (lf 1515577) (lf 1515577)) (node (lf 134705812644005) (lf 1112507864746491918) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293453) (lf 1044912086343712780) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3318163) (lf 9445723835731228196878) (lf 1335443)) (node (lf 11208532131) (lf 117657073221718) (lf 8781713149551467921500) (lf 11208532131)) (node (lf 8657575997) (lf 1144006672785342504) (lf 8657575997) (lf 8657575997)) (node (lf 7584194665) (lf 1062971569863491678) (lf 7584194665) (lf 7584194665))) (node (node (lf 1215997190170861574) (lf 83572212629528) (lf 7969714100451206758426) (lf 1215997190170861574)) (node (lf 10994520702001000833058) (lf 7084306412609045069848) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1098997070630109332) (lf 9298023803242437673012) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643491687329514818043960) (lf 9445471630853560107016) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7895918115861830975622) (lf 878304193193394216) (lf 129753110380576) (lf 7895918115861830975622)) (node (lf 7583686697) (lf 8412471988117571960860) (lf 7583686697) (lf 7583686697)) (node (lf 53332690001951) (lf 9298276032309361573990) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 81373255860236) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 51131384569877) (lf 98965375418420) (lf 15838576700) (lf 51131384569877)) (node (lf 12953526425) (lf 7822203200455068467230) (lf 12953526425) (lf 12953526425)) (node (lf 131407277777123) (lf 972875936138199066) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522841) (lf 8117540246923703418892) (lf 3522841) (lf 3522841)))) (node (node (node (lf 738671712145571973) (lf 3342701) (lf 87970862596116) (lf 738671712145571973)) (node (lf 125905424130211) (lf 139647305891936) (lf 125905424130211) (lf 125905424130211)) (node (lf 179227241136199) (lf 6862999537914772619308) (lf 179227241136199) (lf 179227241136199)) (node (lf 2056437) (lf 5903597689503081414664) (lf 2056437) (lf 2056437))) (node (node (lf 5570256915) (lf 783712106397941788) (lf 1153006175592611866) (lf 5570256915)) (node (lf 3020251149) (lf 9297933715856727310360) (lf 3020251149) (lf 3020251149)) (node (lf 9076798001593970114710) (lf 1035930176393625658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114833147) (lf 1071931485487333384) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954912905) (lf 1135014319756378152) (lf 7969759141945038684196) (lf 88520954912905)) (node (lf 1466531) (lf 7084333436405832597532) (lf 1466531) (lf 1466531)) (node (lf 70925010329693) (lf 1112507864343838728) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889525313) (lf 8191048000041778364428) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 990879889489035404) (lf 107214866743354) (lf 1071984262045827132) (lf 990879889489035404)) (node (lf 1126004372998078618) (lf 9298275992726942973982) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731273498665) (lf 98417699684394) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195179) (lf 5903624714399380570126) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 8560054943508725055508) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 1135033563021803622) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1777801) (lf 9298113870836938735660) (lf 1777801) (lf 1777801)) (node (lf 8389599349) (lf 8559955857719852957704) (lf 8389599349) (lf 8389599349))) (node (node (lf 83417800140907063963435012) (lf 85771236016156) (lf 8707836064980064206874) (lf 83417800140907063963435012)) (node (lf 130303739125925) (lf 954846691403137048) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564384921) (lf 9371972915721065496640) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 8560262102494514708488) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1270031589472165906) (lf 94567329038380) (lf 8707836070477622345764) (lf 1270031589472165906)) (node (lf 93696104730989123072213014) (lf 864776897878818844) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15504023779) (lf 135799081762828) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 8117306059743079727116) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104918) (lf 107215269396544) (lf 127558113624156) (lf 8191210140627843104918)) (node (lf 35738221912093) (lf 9150395800859894513704) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241449) (lf 14496981080) (lf 15638241449) (lf 15638241449)) (node (lf 3359035) (lf 6272613639069771235342) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 108861181181966) (lf 1106053)) (node (lf 10805829789) (lf 116561319690324) (lf 8191345279398627213400) (lf 10805829789)) (node (lf 12953575583) (lf 954855486422417448) (lf 12953575583) (lf 12953575583)) (node (lf 1648386740367253550) (lf 1044943977214443590) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1155085) (lf 756688309610414104) (lf 8781623037976501747732) (lf 1155085)) (node (lf 89464347826474012186542088) (lf 7822122132363240767512) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12544200349672429731860) (lf 1144009971320225838) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 991351) (lf 7305631303900850290696) (lf 991351) (lf 991351))) (node (node (lf 2080579607) (lf 1035935127282958366) (lf 8560054950105794822176) (lf 2080579607)) (node (lf 131403384971407) (lf 711654509474201628) (lf 131403384971407) (lf 131403384971407)) (node (lf 12839492374438441811996) (lf 126451354222688) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138711701987074490430) (lf 78074720927756) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 51129237069845) (lf 1035935128356700206) (lf 8707854088174666743850) (lf 51129237069845)) (node (lf 8120639541) (lf 756691605259616286) (lf 8120639541) (lf 8120639541)) (node (lf 1099005867797004452) (lf 1062947927880466446) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260687) (lf 118756651761676) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3473761) (lf 5903651739295679725588) (lf 1089541)) (node (lf 15235113123) (lf 1135024763170685014) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744801) (lf 9371972902526925963304) (lf 141300197744801) (lf 141300197744801)) (node (lf 974965) (lf 5682227753418909384712) (lf 974965) (lf 974965))) (node (node (lf 10805698701) (lf 1035935126880305176) (lf 8707583863400931000346) (lf 10805698701)) (node (lf 1342104577880973346) (lf 8486258962213521129496) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 52232775721031) (lf 1116991671688364084) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905641107641) (lf 7969759126551875895304) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 48929945329673) (lf 954870334661230632) (lf 8707755003485306273824) (lf 48929945329673)) (node (lf 7583834157) (lf 9297915703657241051164) (lf 7583834157) (lf 7583834157)) (node (lf 1576312652513853470) (lf 9372081032898448162936) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70927023841377) (lf 8191020978444014092300) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 121506840682651) (lf 1035935128759353396) (lf 1153030364848504892) (lf 121506840682651)) (node (lf 16711622809) (lf 9150395795362336374814) (lf 16711622809) (lf 16711622809)) (node (lf 131407143526599) (lf 1062947928685772826) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277083) (lf 9445705820233207054348) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1543626759) (lf 3441009) (lf 8560009907512451268628) (lf 1543626759)) (node (lf 99517413531813) (lf 125353654616164) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 9297969755648862617644) (lf 15503909063) (lf 15503909063)) (node (lf 2056439) (lf 78074452492296) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 837755301926486044) (lf 122056126218266) (lf 10403111059)) (node (lf 33538124898317) (lf 9150395792063801491480) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106603545) (lf 1144016568390123578) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114816699) (lf 122054918258696) (lf 17114816699) (lf 17114816699))) (node (node (lf 119309428007061) (lf 837764098019508268) (lf 990882084149493796) (lf 119309428007061)) (node (lf 64325524299813) (lf 810733701276532764) (lf 64325524299813) (lf 64325524299813)) (node (lf 70925010329633) (lf 1112516660436992008) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926620958785) (lf 9445426597056309575692) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 52229017165839) (lf 102263910432826) (lf 122059079008326) (lf 52229017165839)) (node (lf 35738222026797) (lf 774711501327269928) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642341) (lf 1071955129014272042) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244337) (lf 8117234003248553295886) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188972292462395396) (lf 3219847) (lf 990873288056471572) (lf 1188972292462395396)) (node (lf 6912548903) (lf 138547794247792) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 1116987273641721900) (lf 1794243) (lf 1794243)) (node (lf 8389566565) (lf 6051225685288554807304) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516339626131) (lf 1134992877333479452) (lf 8560280126788628873242) (lf 99516339626131)) (node (lf 129753983303844) (lf 83570400690200) (lf 129753983303844) (lf 129753983303844)) (node (lf 1117012018962530456) (lf 1144019866925006912) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 141304224768221) (lf 8191345235418162102280) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 120407060603027) (lf 1135001673426501676) (lf 108863060230186) (lf 120407060603027)) (node (lf 1515671) (lf 963856088607408156) (lf 1515671) (lf 1515671)) (node (lf 1876069) (lf 972875935198674956) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 93467883945996) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 105562445316160) (lf 127558247841886) (lf 1318945)) (node (lf 68723570810925) (lf 7896044225443127574568) (lf 68723570810925) (lf 68723570810925)) (node (lf 68727060930661) (lf 14765416540) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277117) (lf 8117288046444081840142) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 127552879132686) (lf 1597573)) (node (lf 12953329823) (lf 1135023667417153620) (lf 8781650096957661364312) (lf 12953329823)) (node (lf 17114325179) (lf 963862685677174824) (lf 17114325179) (lf 17114325179)) (node (lf 16040902830) (lf 1112510068735836248) (lf 16040902830) (lf 16040902830))) (node (node (lf 11610988677) (lf 783709907374686232) (lf 9445723839029763080212) (lf 11610988677)) (node (lf 828755251310133384) (lf 9150287705672744402968) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510599237843) (lf 837768493180338228) (lf 121510599237843) (lf 121510599237843)) (node (lf 2040055) (lf 738665109706276872) (lf 2040055) (lf 2040055))) (node (node (lf 10671562903) (lf 1144001176099864606) (lf 999887084515196960) (lf 10671562903)) (node (lf 1071961176664260774) (lf 9297870667660967264284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103053717661) (lf 1135043453861691488) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887615) (lf 8559928838321111941132) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143888187405) (lf 1135014320159031342) (lf 9445777894319919530026) (lf 18143888187405)) (node (lf 3825541145) (lf 9150341752166807830558) (lf 3825541145) (lf 3825541145)) (node (lf 61029942616163) (lf 12013699092) (lf 61029942616163) (lf 61029942616163)) (node (lf 3195157) (lf 129751768203276) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 84672327663636) (lf 1409392645)) (node (lf 55528894308389) (lf 125357412614240) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119008) (lf 1116985074618597416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 958515) (lf 76974940848136) (lf 958515) (lf 958515))) (node (node (lf 10805682313) (lf 1116999920173121560) (lf 7969759136447480545306) (lf 10805682313)) (node (lf 6862972516324592599178) (lf 6420241640352802766872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511405016791359471638) (lf 864793390553235514) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445854497302812360888) (lf 8781415865796572561416) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84628054252200188107210772) (lf 1026913083346157608) (lf 8707836068278599090208) (lf 84628054252200188107210772)) (node (lf 1369155863667130412) (lf 7084324429206577840156) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 140202699612319) (lf 806232303356608520) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808577) (lf 9445399575458545303564) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 121506840682645) (lf 1116999922052169780) (lf 1062968266563715132) (lf 121506840682645)) (node (lf 67624059232283) (lf 1026907583170740254) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076870068535266394310) (lf 972875936540852256) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244321) (lf 9445723834631716569100) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10134560903) (lf 3359091) (lf 7969732111551181389844) (lf 10134560903)) (node (lf 125905424130181) (lf 1135032459752079460) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575395639430) (lf 7822284272944942678060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056419) (lf 9445372551661757775880) (lf 2056419) (lf 2056419))) (node (node (lf 29138736029715) (lf 954848892238331932) (lf 140747824168986) (lf 29138736029715)) (node (lf 3020201997) (lf 7822284261949826400280) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769429) (lf 963875879816708160) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926889492573) (lf 140746616209416) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7969822190145161576596) (lf 954857688331354156) (lf 118758262374436) (lf 7969822190145161576596)) (node (lf 93091568007182266614972436) (lf 7084387479601361141788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 70925010280481) (lf 806225706555179020) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304359002305) (lf 7969714092754625363980) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 122606352326811) (lf 1135014320964337722) (lf 140750776959046) (lf 122606352326811)) (node (lf 33539064504349) (lf 783718700582027304) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282160193960349040680) (lf 118755242475580) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391797) (lf 6272586617472006963214) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3441021) (lf 118757188632596) (lf 1122439)) (node (lf 15503515811) (lf 1135043454868357240) (lf 15503515811) (lf 15503515811)) (node (lf 761869) (lf 1035922479812231212) (lf 761869) (lf 761869)) (node (lf 7852564533) (lf 7305604282303086018568) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108525703317) (lf 878294296917508126) (lf 8560289133987883630618) (lf 117108525703317)) (node (lf 129753983254668) (lf 1035911484695953432) (lf 129753983254668) (lf 129753983254668)) (node (lf 14832853147) (lf 963886874932985940) (lf 14832853147) (lf 14832853147)) (node (lf 141304224653533) (lf 9445723832432693313544) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6862900449933387776138) (lf 837765197531136046) (lf 127554758180906) (lf 6862900449933387776138)) (node (lf 1466519) (lf 1144000075715575836) (lf 1466519) (lf 1466519)) (node (lf 13134568226422340206628) (lf 1044933529236733964) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227913) (lf 8191120057635816423436) (lf 3227913) (lf 3227913))) (node (node (lf 35736342749209) (lf 1135012668542779456) (lf 129757942218856) (lf 35736342749209)) (node (lf 95509714830349899919687724) (lf 9150422822457658785832) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13429788193594314358828) (lf 15570108467) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3408193) (lf 738668408241160206) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3162463) (lf 8707754993589701623822) (lf 1597575)) (node (lf 12953329817) (lf 117660831187030) (lf 8560289170271767347292) (lf 12953329817)) (node (lf 1581121) (lf 1035920280117837864) (lf 1581121) (lf 1581121)) (node (lf 7584211053) (lf 1062968271328608344) (lf 7584211053) (lf 7584211053))) (node (node (lf 1215997190170861574) (lf 878307490654584856) (lf 9445777882225291624468) (lf 1215997190170861574)) (node (lf 1044936279962452104) (lf 711652310450946072) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121510599237781) (lf 7822284277342989189172) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926621024345) (lf 8117306057544056471560) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429642899) (lf 783718703467708456) (lf 118757993938976) (lf 14429642899)) (node (lf 3154485289) (lf 6862945485923151052828) (lf 3154485289) (lf 3154485289)) (node (lf 1135028616763703452) (lf 9150621013826612281444) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099734106334) (lf 5903624713299868942348) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129505521677) (lf 864790093830291508) (lf 14496235580) (lf 51129505521677)) (node (lf 12416622761) (lf 774706003769131038) (lf 12416622761) (lf 12416622761)) (node (lf 57731273252903) (lf 1062947928283119636) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408153) (lf 8191246158425383026700) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3539301) (lf 8559982885914686996500) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 136348770959456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 9372080988917983051816) (lf 1630403) (lf 1630403)) (node (lf 811091) (lf 8559919828922833928200) (lf 811091) (lf 811091))) (node (node (lf 87970460827784) (lf 878288799225069596) (lf 972862187813437466) (lf 87970460827784)) (node (lf 837765199679471754) (lf 774702705234247704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798002144061571270) (lf 963872582355566650) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 972852292208787464) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929301) (lf 107213658914856) (lf 8707854082677108604960) (lf 88520954929301)) (node (lf 483379) (lf 8412490002516081475612) (lf 483379) (lf 483379)) (node (lf 139652943790238) (lf 12013600776) (lf 139652943790238) (lf 139652943790238)) (node (lf 70926889590897) (lf 84671790792716) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8117288054694580748428) (lf 864793392365174842) (lf 1044956066809086012) (lf 8117288054694580748428)) (node (lf 94905178115550791936065562) (lf 9150620975343705309214) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076870067985174806694) (lf 12013830180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260709) (lf 9445732841830971326476) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 765693304540315668) (lf 11208351879)) (node (lf 125906229436549) (lf 126453166243942) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638143175) (lf 9150449846254446313516) (lf 15638143175) (lf 15638143175)) (node (lf 1859763) (lf 666607515668217864) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 107212853477404) (lf 8707755000186771390490) (lf 46731190542357)) (node (lf 7315234829) (lf 9150449835259330035736) (lf 7315234829) (lf 7315234829)) (node (lf 14564384981) (lf 1116998268757999680) (lf 14564384981) (lf 14564384981)) (node (lf 68726792364093) (lf 8781541966586139164680) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 107213927219244) (lf 129753378816036) (lf 1269787)) (node (lf 1098979476296319124) (lf 9297996768450533867548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12987084341976450662432) (lf 806232303625043980) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1157564759124410560) (lf 8707583855704349605900) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 122606218043535) (lf 954870336271843392) (lf 129756868477016) (lf 122606218043535)) (node (lf 68723570860061) (lf 7822230227550390878248) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835915945) (lf 13288128563) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359031) (lf 8117261024846317568014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342651529) (lf 3408255) (lf 129752305074196) (lf 11342651529)) (node (lf 1384489) (lf 1144052853146370172) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 9372062976718496792620) (lf 14698586323) (lf 14698586323)) (node (lf 16712114389) (lf 8559982879317617229832) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136348821) (lf 837756401438113822) (lf 9445777885523826507802) (lf 117110136348821)) (node (lf 7449468943) (lf 6198817663272125448220) (lf 7449468943) (lf 7449468943)) (node (lf 14698569883) (lf 1117009263874277460) (lf 14698569883) (lf 14698569883)) (node (lf 1153060609606975708) (lf 9445732839631948070920) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8043618172539877081226) (lf 954858787842981934) (lf 7969885246033140170794) (lf 8043618172539877081226)) (node (lf 1368215) (lf 9150620974244193681436) (lf 1368215) (lf 1368215)) (node (lf 128108474425509) (lf 806237801317482510) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178765) (lf 891789696731414540) (lf 3178765) (lf 3178765))) (node (node (lf 53328528777241) (lf 963886881576763476) (lf 140753327095916) (lf 53328528777241)) (node (lf 4362592315) (lf 7896071247040891846696) (lf 4362592315) (lf 4362592315)) (node (lf 16913375404) (lf 15839158380) (lf 16913375404) (lf 16913375404)) (node (lf 3547567) (lf 765690006005432334) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p37802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3841ab90590faa151c3b889c290af00441a58021140228d411b84ed020e229c40bc0e120a912de9668136877721d43cf426d92820e2c1a589e10d2a12b434b846508e2022c0448021002213241b4836b06de0ea435783af09d2041c13683bb13ba279444e867901c2044425b89bf10ae27ec48286c70e46148c29e924103c6205c0f787710f3a04da482c9dd0cf22794238808d011614644fb8507212640ec83283b90509215e34a84ad08e21c1c29284070a760a1484c44b7811a022c1e586cb0d9e27dc39789fa877712b4012802108e2121c008834b020e0dbc1b583690d2a251408884b7140211ec33c80e10776195c42b89c50d964aac5218731148d215e33c838b067a1a54045808907fe0f3414283551fa240fc3ea8771102e490429181d103da24221ddc38b067a023404583cb0cc627142b183ff079a0a141aa9067207e1f541dd87a58ee2215c32144b782220dbc1b6836b06d20e2c34a84ad011a022c10187510e7a241425b83cb141a080c08886950cf2038409b87a50f3a1c8c3b885231387205c92044b782221a5432b8a190b7611ec0708445026e12dc950879c920b1cf4012802108e2121c1c589050cae286433c80e113864aac4ec4a19945e1b1c50c49c38e92080c1c5833d0cf2038409b87a50f3a1b1c3b88a6513aa1f7c13792d0920b1cf4238838b011a022c1e589050a7a1c8c95f49058e92022c04481e3120a275451783ff079a19e4070828520e1241623886ff041e146a136c9e1095a009427483af075225041c5869708ca0064264905d08ae4acc4a2836d06d60da41c5833d0d2a02340458111259e28041368905145e1cf409d8a190f3a1b1c3b883cb0fbe270c968c3ff06cd4b3e088833d0d2a0234045847b0cf2038409c879d0f3e1dc43b588170fae203c920835509220f342a3929313894ace34a89dd13ca227423d867901c2044409c879d0f3e1dc43b58817101e49042a38490a0bb13a41d786af075225041c5834b067a2784232802300221324959826720ba277444e89e90cf20384088823702720d5c966ca090f3d417601080110696041c4a2811120b94afe50c867901c21e9282ed2bf140228ec51a80e10ba208dc82e52bf87160cf4101875102762834527879f0cf2038411b876b0fae0d5a959c0230022159c2c7858b04c217e495f8a6f256627ba929c5670b75282643a87d692ff1b3c391490586de0dac045808903de07dc0f1890484db09bc1368a0912fe16f43098a0d0e762862142c38b067a0a2c142925306ad289e3b887df06cd27862328697144e1adc1d484e513c1210643e8840945f28543a489dc944f139433d8a2f143a1d1451349e193c228743a88a26a5971d444d849d98e921cf43d286cb14fd1e9619e873d0406276409b83cd0f4a0d543b687da928b229c3a888b0928311944a08945127949461b392510f39251649986970ea21d14494894507524b2633d86b690a3214c42852c188221b1c9608722a58f067c81752c58ea21ce44fd52c38d8e198a960c4710116022401280230032004429e8aeb042a078a95fd2bf0ea21d144fb52bf93ca1d1c52152bd8d8e1bfa95dc9f30ea228fa95cd02f033e3c7295bd2b51e3e062479652b58326061482552b38e9228ea958c76d0f494abe53b929513a54ab629c81eca5570d1434c86cf0cc54aa61a1835ca54f0bec75652a58e7a27ba951c4791da54a8643e881686371b1c390431986320de418d529f811a08a415c529d87564a6294dc11502b12b1656284d715794a6608d81588f3721243cd529788fa129a382c4f702f11c0638286470e014a561a286cb07914a4e1a283c298231a14381492d9266250426b892c980f301c5fe84d71801164e34b8c108b1b1a6c13b856b0b7110f66038bff099a2ff20aec58d0c92164a0aac15d06de055221cc43d06d610e2948cc0b18021cd4603528f99c634543a68d18a51b33ac69487311a554a2e344858aa5130eac14e4843874e08540ad47698ed2210a943c3a5053a4a161bc8434a5070eb435e44ab94f628fc39e89f2894b129432584aa95e3191c32c84a2853f09cc2de429b85360db414f4aed875a1aea575c117022a14f4238802c95d32bac5748aed09962bc2940c0fd094d306e1d786bc98230ebc35d4c0d981a306c61184cb182130366068c17099a303a606c4d109ae3032575cae315d613345724ae389a2135c571527f8cfa1ad293ec1230a72107426086590e4549ee3c0886f0f9949e643687c4a4ef072c93ac053014149ce23f8662a4e309dc13a8616a4df00d4145806e8f931da43e4526d8056008c23947c1904e1f02935c4f90cc549a641982a88f8f21bc3e352678096028a932c05324c70bfc0515261814620ce41987c6a4bf13f4239525d809a01ba92dc2fd0551496633d86b8a4af0e9c21d485990ea2162400c86d100149564378774a4a70d9c3ea925190fa1f7a927c7c510da1dfa926c0530145492e3bf924990da1e22923c773248b21b43d452438f5620ce437878a8f7b21743de46e58a0e19c43724831906620c2920c47b096948fe20b86cf078d091e1238257005948f61d3821f02b548ee34c86131a4b09ec2df4c33a47234942e88c32a473170c2e38c36a46f09cc2dc523589ce48c2919c09905ed48c608d84c080c7018c22b522f8aca1692122c24504a200b2350c68f0d41) (ReplayFast.packedGroup 6 0x12ac3ef821112ba29dc36387010dfe1a1c4ec47df83d21d2c39a893d14e607a410887df03d21d2c25582150116021c01180110d8e259c4cf870114561bfc0e289cf0bf21a1c4738267149e26c41eb8237148d29fe3a589ee895707a42558940934f1fe4431c86510c50846108873f0e96290a255c4c903d2085416084ab0e961d0439a89a6948f022c0438a4694df454416d8f6a948f453c85881931ec128ae01080110d8e1bfc3428687020d269e5398a6f0e021b1c2fe89158d061bfa255c915043a267c4e284ab126524564cf89c51266022c04381c3095723741ed8a3b0e661cfc2ea8a47148612ac363904b134d08560f484710042004410a851b145606dc0838915073a10dc2088a6594ca29de5238733147529963a5873514e528ae0f4821508e2146c0458087037a087448a49dd83f224024dcc68713692516958886886c30d0c1b0421583d2132424f849d0429250640a87df8fbe07a210ac945122a26d44cf89dd0e961d0439a893d0582008c0088261011a021c10a8a2b1282450c1638f60842b26e410a499f811a022c1a2899e928302340458517252a250453288ca9373023404589b914fe0f54208929313a929961ed899a945708cc4d849f78d8e1bf24eec2c1004600441308933114e27144d3823307aa414c10a80dd0a2e23724a2c94512ba20540468087136a0bcc4ec8a430e7e28ea4a2c4710e961d0439a87df136a25140c0851d14e61b1c37e896713b30234043802300220bb42fc8266936b0d0c1ce835e928b239c28b8a6e92830fb41ea88ce922b1f7c40ac9e50e9a28ea3efc74b0fb71d3c4f742158fb6085425547db934e1d044dc44ab87321a3c19e866d04661a9c1a9828394122182136c26d14861d0c4f2426d8e821d3c4fb42158baa08465378741147507a60458087128209b410a89b5095607a410882830fb6127c0de47db8116021c0108011020e06f2141c94104da08544da84ab03d20844238808b010e0a0c0de8771893e14623b6c117083a078a141c26d095607a451f8941042a26d4108808d0116021c0de9295029e274c14183cd13e610dc208835194d61ce453d428384da022c0f48941042a26d42558211010e06f406a8517142219e4282838b067a13241aa87db0eda2054248847b09ce28aa108c219147e22d410880e11422145c1414211947e0844141ca770e9208744f94211916a07bc1c5833d011a022c04384c90a2e4a5450884ef13a619e41088915021e04dc3cf876b0fae0d541ab83d5046208dc4b58a530bf20bd20f4c4ab128209b410a846508e223ac4ec81e903de146c28e8945116a26d406e838b067a023404584c9252a274c1eb90711b2a417c81a83b909be28ac08881370f3a1e7c3b8876b0fbe1f5c1b3828306a12516255821513b225140f449d980420044271c49f021107a613688eb011602242718a3f03fe07d410088b5122a27cc08b840f03c507960f2837b03d1138e13688eb208e022c04390a503163d4a255c26d0116021c25584e3037e23ac4ec8a3f13ba286650c81a5145f063c79c49dd8116021c2aa8a2e93b3022c0438a6513b1138e255808b010e070c13682150956277473289b508e20234045808900420044475810109c6050c51f8a2b207e3f4429d8a7b252a079429289d3122a0f5c0fa91169fa31a649604e6594ee28fc3a28a6a93bb12ac1368215136a022c043802100222844732808b010e06fc47580e313ba2762732c1c3021112ae255894584da087c81f44ab84da08544a288eb043a40fa108c211095525160c08e64895712ac20e89449ccb23ac4da808d011639941f883d7255d399647589b50116021c0108011116a040406e8f25120b40d40c9906e842b09b40458087042a23ac73281c51cca09b4482834308e21464343835f073a40fa732c26d042a23ac48280f5116a39940db8471011a022c28c929513a640fc51f8471011a022c1ce84370822103c53d853f122a14a40fc911721560ed48864e6584da08544758e65043a3f42825c6870dfd3f4651f89f309561d2453b868725793996045808703851ff63b787fc842b09b44828a1108e2022c04380210022060410a8103029628fc28d85091cca42a47a2819d21813996732818503224452732cf59030e3e0a10ac181120a11c428d826d120a28440458087042a277450c89d9145f065c0c18f4493b3022c0438a2e842b09b44828a1113ba119c13689051422250423289d91cca22d42738fd1042a40fe95d8a6a9fa328ac51f84710116021c48a853d0a4e4244876818b1f61399606f828d1cc9299695b92b8945f4adc81d4a198116021c7ac904b031642a24fdd0ef1f66061489e49e188e2146a4eec509147d27660458087212643bc0c58fb2938729dc3a38a6a8f4321943d0499f88160f0a482c26d120a29aa4a2c08b0112048c9564905947e1a341a187450e724aec53b8a7b073a1b1c1af849f0dfd09b6232826d10ae269c34b89050d6e0ea4965899e920b19ec4dc8745136122e634b867d24a60db435b48578d2e1a041d186b684db008c1a5801108ca1a5c13686b70cfa099c33f867b1282215c45c8a150e8a283245cc4651282278434b826d0d6e199433e867b0cfe008c1a5801104ce215c45c8a570e8a293a45cc4710a321324276823707160d2c0108011020e241445c87451161241619e86950222)) (q (ReplayFast.packedGroup 6 0x12fa263c69d098d130634e84c0898b1a7426252ed811a4c8232ac65525d929de3948a7691ff100447f41e98e5207a2424c2e7253d20964248824a737022c01382b502f94e661c2814906b204029c5c4f527154e5e01f82290059212e413884aa72b1c243075393808a099202bc05700b20e1215fc08d057d4e46278853ca71f00cc097806c8efb1fcc3be5053806e00e482952eb809a4baa9b4c1330aa6083242cc04d26d11f861b3864310b21f82135c2930709098e135801504c54e3623f8502a71713cc331523fa47e4d1c9b79292a7131f243d847e586ce1ffc3f2531b8ec24c6c3b147ab90de1eaa9a3c30f0c311ee69a387b8a70f0e9421953858936198a7a8d0a31ea23cf40c48f82a147428c0c2819f2181428e88a819321454e0e1468070a7031dd43c0c86f0f014dfe129829aa6fb1104239537b80624d4a7e7d1a10dae46aa7e2cfcf032a069c7e24fcf9f9e06347ef52f381164bca9bcc345247d4dde278851aa6eb4dd47d881951e8d4dd60c881a921d94dce36683c2a6e30c2c1c2536f8e2e0c4c30c53498a3a146c365868526914d86207936103d54db61d3936ba682054a1e3c345082a0f1a9b4c13300d93ce679c819d030e06847a24f39a6d206a40ca8f38a6d33d640c890a8a6cf24744aa832512954d961da8cb489871a7423e84df09854d8e1a283c6a6c30dbc219535f8d3a130a9aed30104094d6e2128336a6af021c9ab5359884e0fe29abc2e504520af23e9c7f30fa54d5624f851aa6a70a3492e52f1a5e22daa9a8c04103624d3e0658108a6530c3c994534d89aa2d8a9a5d2450fd54d2624d9314a68f21243bc5345826601c23cbc54d0266081a3bbc86f0f2d01ce42e877700e301cc0008070a68748f41d3934186f610ca99fc33b267b1ddc42e87ce9087045c42152af8d3a4aba3ccc85d0f314cee416881990ca206299cc22904cd4cde2218472a66b08143d4c7a910da1eca999c3b5160d4cc6358875ca65f13c428e532d98a202645ab532b884a0822994c2bf003a02b2993c39d08654c9613383590709203e1798b3687770eec40753238186039a92ac1b70a35211692a8844a64308bc15f531f86de0dc4261531d8e2a186298dc67b0e054c66043804305ca026a98bc6cb07894c5623993138886198a988c2e5253d4c3e2a6813304194c3611482608fdb21bc3f6530b874e10ca984c3a508694c1e1ac8106a60b010c11482e504c11fbe42487eea6071c4430c530190921ee23e2c7c510da1f2a40ec86f10394bfe3588762a5fb13c497252fb89e214fa97cc30f253d4bde34286fca5eb022c0658704a5e7032c27e8178a5e3026463045438d3a1a642a152ef8d3a1a6429d52ed86ea197c2dc52eb806201ba974c0c102051ebe42487aea5cf08a417b52e58e2a14fa971c22904c94b861a4834700591f4641387d0a45f09bc91752df8756056a4bfc11f09811c8e34c841712fd0f0e34c872286bb0d141af835d0786011412480cb00594b761d6829ca5b70d0c07a83a106bd4b5e045808d068a4b5a4cac99509ba261a95ec0a1138701b43c4c78910da1dca136d2bd04da270a96cc36f06d607b296bc41507854b561da8191119d4b4e3c1806f25a321743bb46bd8d2e1af2967c31504f6185243dc4710a7e242429d47df8fbe21ea965c86f10894b2623480bea4b31a5c92c52a58116023404492a4a58b0ebc92c49dd810e022404080be9213022c044840f0246078a445c88b13ca2424453488b93ba222c44e49dd84062772960c08701124afe23380be95d7009401180110032046c57543bd867e0ef248bc36f06d6078a47fc3ff080623fc255891690fb21f443d52bd84da27ca95dc697075a1ada95cc1d102cd4ade1bd843aa567087421c52838bd24a0a957c12308fa130a956c95d12d6137444952a588320c548a8c37f03c5453e029844b0142450e402885d0f194436050800702cd1f6643287d88fcf21f43f3488b83f6222a484c1f7040624227adc41906293c260458089010e3d6c79c81d11e1142c62b28574a15702340459294a0cf09cc2dd5065804200440a58102a06b103481a505f8d0a12a282ed0471e4e061481b47d7830a41023b5c76b0fae0d5282cc57d0cc54136070907ca07f0a0c1aa44b7896e0d5281ac271062940be34b92c89fa3037409b44bb897614f27e3c4670539125e24b86629ed7103c21d4e658cb21bfa53bc1e914ee29fe34b83ad0cf617a435b4a7b8836185a53bc1e90fb60e9453f8a77147e1ce41088a7a94ef07a43ed83a514ed29fe0f487db074a29ac53bc21114c91f6e53b8a3b0fb629aa53bd2bb14ee1d2c4f24a778e9a1d3c51d4941a58a4a945394815862a185a1a8c351147d0846208843483d307a44a081e9102a1cd43a58a7f04220e9c7328a72902b29fc10881e9102a29dc1d38e65882210da40ac81503d129fe0f48e65102a07a43a78a7f1ccb087c1084d95835241c23eec1a71e8912ae20b84aa8edf1dbc3ee4355867a0d52523c6990d8e1c7a49ec08b010e24f45238f2f030a40f2523c08b0112073c0e68fc4945721d440749d98a3e276250cc8d30e9a239a4ecc0d50116021c50c808b010e065c0c1819b1e8926c60458087004200440e18102927b022c0448fc7209a074481747df90fa217a3e1c8530f8512ae046808b068a1b3c1e54215873a10d2108c1e9042a) (q (ReplayFast.packedGroup 6 0x1b2423954d1842602ac0f5440988121c2aa67c2fd0555533633686a6a9971b141de54c988164d8a4a2c66b09b604dc4a286a48803100421654c789ae1a92a62c68725b5530e0708136934f1d0c1ca86a5134e10b29dac6c70785202627884728ed3014c9da45d78b36175c3b48808a9071b2c15e5349a9064d22a60c415107552fe27b851aa97b1bdc3b254bb808206ec04d5433806650caa5cc1b1269105160a8814507094ede9db8772a96f06ac0eb9348a96b1a5c2f554b3806200cc79254b18dee1462a57c7750ee61eec400823f0b86112aa56c335014a52ae92487caa9531f4419d54a785f6492493c92630012523a04fc2c9009648e417d87c90f22027a930c2c924c14bce0ee92f2a9271a2ca4954a581920e12a51c00900dd52863659362a93f159c331549d89f611caa4dc7e510d5526627881bb26a9525e1bf81eaa92b1e4ca20549384b64aa2a3ac13328e9524617f80a4a91f0b24154548d85f60aa2a45c38f0d455226182924ca90f1e2c3d58166a90b03a4003806c8d9f030c98344178d9e105c3905483882a05f2a40c8270dc51ee63dc8206a89b073c2a4944ca8ff013401993a1278250caa3ec60d10961e42a3dc033009650cc3b99249288951e60e59336a8ef512405254758096513aa39c123098951c60c281cd0a5e208441187ab0fc6059c0038448a8df0e841af537189661f82183c30726e151b6267820683bf077c0f08384a8d7120c9af4bcf864a2f3aa34c1b328cf032c0be53ad90b2013425793aca8cb13c428c5463897a121a126c24d005951861b581e6a60f07340b3414f829e4c1aa2fc05d00be0e12a2ec4170d9e0f12a2dc1cb02ce1ea4103545983964ed69da8166a8af00741335455829e050c1c242cd860a0b34a29c8330149514621f8472a89f073c2a6944da882512e1039449a6021e3aa23c141070951160e580a0a887030c0745441839e028225cc4b9090d50fe045925ea87b072c04f543b845e15b2a1cc28b24b950de0999435809601b2a19c12b00d950c615c82bd04e2104c18e542f85f6028a06bc225058608ec06b800ca85b0bac021809aa8571e6c3c254298f321eb2a13c68107461ae2a12c1d10149508e080868d020550862cd8446a83f09c4a09541d8202040ca0dc68d255150663458360a82f030c0c592b8a82b08bc2c7541384c209942c4835ea8231bdc2ff540f88960be42ca8616859b0b349d3540d8fa20cd2a05c4af08914e9e11293a6a81300840815407a71611caa02c08927f316149fc5403861e0afaa00d3ab27ff1e2403553fd819a121a9c9d39306bd4fee225810ba2864932082c10b002604129fcc57f27e14fde27a84f726c54fb62c4858127d94fd627f8662a7e70c3c42453f18bf64fbe37c937d8de24e2c9be8662a7db4e2c28e851b0de2125a9f5c18b27654fa63c192d100d94f9e0e880a0a7cb1bcc33153e38dee17ea927c039044a024c927925aa77f0bec9e9878b0f021f1c9df8092a7c31dfc04953df873e0d7a9eec6d50bf54f6e9258092a7b31b1c39353d7841e02b29eac4170d9e1c9a82cc58320b14f4e17d924ca7a31d5437f53cf88fa13029e6c5850bf94f2e11482bca793104c9b153c78a5e4f164128806a7871a1437f53c190021dca9dfc00505514ef638a853aa777030c0c78166878f1b441e353b9823a048401653b7a49202829dac7af0f1e02829d9c0c302cd49a60ea817d10761472053d269014d4ec611282a8a75f0a1c11f53ad8ee62004224526185f6498491c53ab8096498a2bfc22b0afd4ea60d59348a74f0c1415453a5844e00b29ccc04527314e8e061816aa743166c225539f8c1a4e764258808a693032c0bc533780960282994c13f02920e122bfc57f262f169c2b6436790a20d9a973c06101594ad600e82bea50300040515241857e4b9c15d523985f60aaa917c1d125722b8e00380a0910b012c3bf9249014521d61a2934890e70234994486f811a11ca436c693245d21960c592b490bb1a34940485b89ba2b8a2d2c6930b4912d634a84b490a71a5492046a58d1e1a92354c68f0d511a8e34786a28d4f1a3c353470d8d221c32387c6910e1d1c2e348870a877f0cfc1df483d8b8a48e21a9c33d06a50d5e19e835690770d1498b47ff811a4cda3d3c7ff0f4d2046432883a8fe7219440847938fe61e4a3ddc86f0f7520e6429883c904f21d4439481f90ea20e23f4c8750fd1201641388848fe3209c3f8400d90ba00323f1c85d10091d9e436881e8c87216c32143678fc60d9a006c76700194c86045808903c94b1634b92c4a5071a5c94150678d36419a4bfc48312fd0c6e34c831a9173176445c52538d36494a382c08b0e0949f634c927c98371a5c60d527f8d2e49fa576c69715d90a7e34d829e82f7022c0bd4177811605da0bec08b02f905fe045817e857b023415e42b7811a0ada22bc43f08ad02b604480ac80c710fc031471f8d321c7a1e5c34507950f261a283c88e4f1a6439347218d321c821e2c34507890aee04682ba8573023415c4179811605e2243c441090d026e043809a8d771a5c35d46b78d2e1ada35ac6970d691c9634c872481a70d2406946b98d2e1ae21afc34306bd16ee34d85ba9a4b1a6c69245bf8d3616fa2dbc69b0b6d48de34d92368b731a6c2dc45bd8d3616f22b6c4430ad948d634e9234a4631a7491844bf8d3a) (ReplayFast.packedGroup 6 0x1914290849d09421a2433f868d0bf6117c30b830905f20a84278850506ce20f414e83bf051a3bec7628e551d022c5c734483d807e020c99c46e9907a30cc5f185d31861117e30b830905f2088427b84f529920a8427984f10a0a0bdc15e920b097e117417b829708b6117c42686e906cd21363478b41167e17bc5a1445f85ee117c42686e9877e0a341448ea2877f1ba41df484d8d1e189c63c8c770b8a31d2347c2df05b20b747b0445f85ee0d9c83e845f05b229ba22fc45f01ba312c62785ef1899117e5638ac30bde2b021b3cd8521f90cf62238521044213dc27a94c9085e10c415081ef08be17fc1738e1f19f20c2405e833d1b4e377219ec2971c3e4aa42f684f70e52180c28289b910e21a3c19e83bf0c5a213c4268863104e0d9c2028bdb17d21b0c1ef86670dc51016336948a86cf30f45f38bf70ce60fc436186e2867b215419e8afd15462b5456783f102c242f219ec36701ba0cf21b3c397195e32b45d78c9b0c5a1a4c1378405021e0cfc1b3433d872e0cf44348d291a4e2f1c668862d0d2609bc202810f06cd21a633983f106aa1bac3b7887890ab0e6442a86a90d46199c3368cab09ba2b4242ac86710d22144418862d10aa2e5c5698b7d198121565508b7d17711a3e2f68b510d1e2c4c57f885516292d465ad8b1f16ba21563168b5110c6213a347c5ed0d1e18b4427884d10aa218c413883116a62d445928a8316fb13742b04b5396a62e1c1ec86c30ce61b8a5a8c3990d46199c3368b548d1f101419f85ed077e2e0454a8b7316a22df4347839909ba043ca66826f293521c614b85fb255217b427b85050b82163c32f8385021a21c41df8bbf17822e5c5c08be58b9a2df25e0cbbd0b9a2f025dfcccb0b9a331a5cbc161217a0f7c1eb8cb0877f30e45ca8b2b17ca2fd4361867307be05841df48718a4213cc27b850510e2127c5f14b939e823c74717804d006601bc99e833290e3129c06a86e90baa172c5df8b7f195a349c6648161080a0fc43398da3050a39ca374cbf317261ba459485c916591ba60b08b97187a2f9c361867307be0efe37483bf0fce21c25cbc5c9186a307c55783df09ba42fa5c9cb970b922e4a5f9cbf70b922fca5f1cbe30baa172c5bf8cad15f254146934be3aa0e17245c98b29155e2fcc5f1816101ba40daa83cb2d187a2f9c559950581ba0fc483555039e623d247c38f1717863ee270fc69b0d3218526eac04b00dd366e04d80150579117e1108dd51bba111c27b84f5299210bc21884f10eba185c34c83091c3e482c15e8daf26ae117c2b6938b06920d0ca7f8d9b2a0311e46b454ff808a040222fc2211bba185c17c8431085e1d7434c8daf0a4213cc12e825b08be0e14a7f80c9020153fe27884f71c4e48a4a7b94fb818611e47be8f0f17863e4aa7bc4791e4d48a623c8f3e9c4f434c71380c320fd117e1a4810108de11c4970865f00ee129c945845f238936be05d82f69b37366c6d751c588de11c41bb806725c1389e83f91a723e22f0c80c4e1f9bba1d7434c852109ee13d4a6484f309e211bc2388e1f1c4e25fc2608377024a4e2c11782bd0ada00b484ec25d02b9389e26f85209c3f137c27984f108de11c44bf84c106ee04949c5822f0afe0af40168e19812e0bda6eec7590c2937561108431088e148427b84f529921a6c67c89b91b4f177427486ba9b3f030c6844d9b8686363c6ee8e271b3e2c5e0e8818d162e2c141ec8b069b0b427491491c5205a35b60618bc3831a34225d8c337295649325d6c1d117862eb41ec8bb09a13509467fd243257133e615f92ed068e4e2a4dcc6130eb9111e11084f709ea532420f84f10dee144437a875b0eae185430c869b05f2111c27789b90b5e16ac9c58343020a2ba470e8e1f1baa38646d38d851b36189c0e8818d16252ba6574885b19ef33dc26984cf19fd33de67c84d91a11216e26d885b09aa33da4dcc22109ee13d4a648431085e1d5c30c86150d36107c37b85110dea1d6c17c844724160af427783091ada023c17b8fa1137253dc01f808304ce53e62ed9252a9ef1a6c23685a729c64e2a708cd8f249a3842a71c4791bfd529623c91dea41711bc2388027003a005409382749f4301140828103068652926b7c5a7271535b6110875b0a22107c27b84f529921bdc37a87570c2a186417c844709de482c110841f09ee13d4a64844709de16542788d6d01763e826b6c69b09ee13c42d3938b0686041405d8d6f1ada35d46aa8d651aae3574257818d29c53e867d494fb1f7212bc7d0520b817a170423644478d36165427984f709e211bc23884ad29ee0ddc092811f2716169c11785af057a00b4160809700fa53fc9058f8d088e1f2ca7c8f190c4e0cda223c801088d482ea809249100211e4223901fa416437ca12901eaa031dcc23c91d326f63b4aa7fd4fb29fb11e48fb54fb9e2e3e84a7cc10b088d53de22784c6a9eb1a7427b84f1024607b41e394f386e61064976938aa9e3072429e54ef80a6112aa76c173057d53060be94c102f153ae38485308e0b06bc38254e9895e539e0298448a9cb13f40eb853ca9c707445865269a4d205e2a70c04d0891537e0958183018603a43ca924928f1537613785c7051d536e392871f06d6191c35c54d98bd213a4576455f8276157c3d38834a9af13f40bd4275805a4b8413a8384a9ab043c0fc813aa9a7)))) (q (q (ReplayFast.packedGroup 6 0x1e49f182f6867b169ca1d425180c61bd433f82190a41036616f825080f30edc03c845e80c713dc27880630a2a06dc0dc833d01b2083c10e87650ec21aac340867d26f217ec92082f91c4e11e441e8f3e876f11bc2389396871715cc7ca4281a48a49249174241869a3f2a08ec39b01c2251206cc4f700c606dc0dc833d0a2613c41df807b0c3608bc08e82bd05ce0b0428a85fb0ade13c427b8513036e06e430d844705f2060405e821d0eca178c14d80d904823fe47e590070502405a120c56f05360e2c01b80930f0e1dfc3e887c12492090442792671ce909068d191ef22b60a24120438b8ade0a6c1c5905b109e40c21c5c03901261e1c3c187d10f824b441a7823f048200240378e5e869f0a241438e6684830ccc12183e5079a2fe206cc4f709e21a441a7838b076e036479782411e390ede27b84f11ed2090479d40d985120d3406c438b89ee13c47c282411e7903665ee8be9154a2f6c5ef83d301b23e146848f3c869f3c347828f0b05030d341448bdd17d20f4c5ed4241a84a0744684878b0016000c1a080c3018e03143d587bb1e4a355c6ac8f2102d24e2c120823f07660edc2b1838b069e0a043f048558afa4e2a427d4251a121e2c00186e98f02024a30dc69d0d2e13bc5748dab1b0e37646b88d9d1c36074416d822d806e08b208ec0630a2a06dc1df807b088e0be427b81b9067a0604278822f057a0bdc30d825d023a08743b285e30dd120f63488f7d1f263c3c3138bac8dd31ba440cc4791c4d1ba634886e910323c3a416c04b00a638e240cc62710321ebc7c98d091e7d20667928f2f175a3c723d7c0c324511ba678c8f331f76367c7a5468f823e00b230dc3bf00f6018c28a84f7067a186ca1d8613043a1d8230dc2f9037206dc0c084f709e24e2ca718d5d1aae35d46cf8d54845f0d1c117938a88bf08a401f8266888f26d41af83a30ec901ee03d8cf8877f13dc27a80630a2a4de4a648760867b0c3c9eb801d057e0d1491f4063816a018a142c5af08ad08b69f5818b0f5e1e14049407b8d361a6430d406389ee0cf41e3807b00c613c427b833d25b20af415d8347045208b4117830d053207b41c1938b0dea1aac1df425185b60b5c8a9410d8d1e3e2416a8f6c80f713dc19e83c700f6043408e407b89e213dc19e8063078e4b6400a8251057e0c2403d829680c70cf427b84f108de11c40318285088e105415a93b903d9111e1428063067a047437a845f0a41047627b84f108de11c442781ed0706048408e8cf9056200b2142c33d09ee13c41e382bd05760d1c117830d03da0e0c9c5810d8dea111c290406389ee0cf400a8063078e0af2031c0970dd2043419e84f109ee005414281ed02460e0c1bb83c7057e4f8c30982f700c650ec01f938b0dea148433f849d0bd611b2374c33d09e213dc00a828503da0e0c1bb825d0e1e4e2c374857d1c311ba6278833d09ee005414281ed07060ddc387938b02461ba412e909d0dee0ba429080bd08da127c023410d89e20cf427b8015050a07b41c18377021a1c3c9c585670c291c3e37a86438d121482086c33d09e213dc00a828503da0e0c1bf8377021a4b6430c861527c60be432185110dea4e2c2d3809705ee3e841b3c36708f21a467a4950301863cc2321c2170ec10a1620c8415057d043627884f7067a11bc23885050b8220f429086f70dea0f1ca7a884f03da0ddc1c18121023a4e2c67c8563045e00b415e909d2876184c2e0909d25b207b41bf8855070604340f787290c0621a43ad86bb0992025c03e82f704623e8412c870f10f20a142b0882d10561f6440c887d0c86100c438870b0d8a32fc1988bee8c87190c6178bfb17d62cc455a867507a203841c483548c87190c1988d228c870e442e88675199e2e1465983d106a50a161428d151a1a174461342858d220a1460e8bf1182e2aac5f08b250cea0cfc1e886c508f60e3406e83550ede190a142c2850662342a142c4030d22174433a8cc116e62bbc65483d101be0a1472f4879937221e466e8cdb0ba2300243cc561105a1e8440c887110f126e66738cef0ba2302a43ccad916c62ffc5378ca090e31494429470f90f226e443885610e1e20b45b08ad7193e2ff43d08a6f872e3f42438cc0f0ba233ea387c56110e21c3a4dccd010ba23052387c4030e161c3c3628525197521e665e8cfd1a0633542b084030d8a1c2c438c87d105521a610b876290ab094414c484f86fa53ca41ec33d0b82117c41e851109e213dc3b284e90eca1d8435d871706de07b2426c3690d7520f610b833c8dd316bc031445f8a220cf4223c67f077f085c3b2433d888e148419e86890bf619fc11084f709ea53243ae83bf0c2602ec92043bf8176185c18482f9088e148419e86890bf61a3433f84a1093a191411084f709ea53242178431083e13c422f8229057a0efc41e80bd053a213483e86270dd22de46628b9717752136a7d9228907b0b042f5883d04fe0ccc22d87cd0f961f3c3c0924925a2213423c8b92909b213c4269075249a4bac782484d806601bc426804d03163e32427ce4f249a509476c484d806601bc049804d1f190efe11084f709ea5324218842f088e0cf43228521093a1284344867f0d1a17ec22f8229057a0b0430b82f9083e13c41df85eb04fe0ccc22d87cb2492407c9269018877f088427b84f5299210c42178447067a) (q (ReplayFast.packedGroup 6 0x11c4043808d0112087c28d8ce7028e3c4c8019021058e333a0a3caeb08e203d407e851b010e02340a38f7308ee46020a3caeb08e203d407e851b19ce021c17d81471f4e022c043808d1f020ed40ca88cf118e33462099292828f0bec0948aeb028e11c407a80fd0a36339c10f82c7199e3b8c018804b00da1dd43b987810f8e49246688092999f0e840c988dd11a6333c50a86872552239c12783311181339e04580871e86332623b90e095d70e84045808d0112340c6648fdd216e339c05e929902b22bac1bd837f21c60bec18a898311f6149c4c34ce78426340a664ccc902520d2c046808919ce3f34693900299cf340c1d08cfb06f6339a67dcd030742339c67d8cc9011a02241bf8117062a348c45e88c703a22bac17d91829a47045c046818b20c60bec57588fb03a24222681ccfb19920e84094834b02ae0dec1bf81171a0634c40468089062a348a698c08d0112442c68690029a4702246918fcd1a4f00dc061818b058e039ca1580929a473434824818b1a0134360c281cb1179340e045808d01123f7481c90b7214e065c18a8d0185f6231a67dc21913b933e667c8fed039a408a67cc1d1039644ca673c0bd02b13326043808b1e8602347b98f2b07420d7c7c08647076a06341e488cf1992071266bc20f25c9334e17d8cd1a85e02940048161054d333e10c88c499970b1c9df4cc981ea11c41d0835f298a1a3428c4a15999214242858a149993235c28388ee998f10fc2208aa0998b0ea43ac821099830e9c10d936a997f0cdc93d8092997b4a040494cbb81723b4a659c27b063932be932805322864e82050c0a10a5d20a63c98828995b0294a5583369943469c16d8f96993f0b549ad4c9b836a026a63bc9b90ae931d6112925a98c3138494b4c51825e01c2552c55508562a92062c0c5021e059a627c47723d13136893818521a5312e9d582ff187930d60c681cb084a04ac61a4c4785f650bc61ed4ab066930d61029449266d2f762138bdc97e3166c17e8bf0985f0e94138829c982f0eac14b4c1583064eca307c60f01452fee1da82ac97f3014c9d04bf78d024b6a5fad1791f2e0b3c8d3460f8f22212c3074bf3806a50e25f8d39f10a52fbe2db85bd0cae4bb43ff837909fa4d8a5f5c5670b6d0286414879301412f9e23b8f9697c7072c0b44be18f1e20942984bdf809a49749e093a097bb1b6c1fc4bdb876a06540b54bc7839651dc10440cf819e074c0bc4bc383424caa5e0c5890b02198a5dfc38f06ad2eee0e780fa975f0b9c9e54bad8b0a2e5e17585fc9727014c9248801281e028a5c3d4e900a652544054b85809a12bc9e3844896fb06240b34b63833a024a5b0c8012492014ca7380a1095a53c2429c04d089518d60688486892b13c4a58448f89e221ba1b1c4950c6a123a09ec38d2985044e0898852826b04f41b1813496bb0e3c3524b5996b233ac39c8cf296b31cd43a58cee96a706d4a5f4b5183ba05fa59fc3b518a12cc6109853c95a32d845688b64962f020410c815495fb474c22d91f695b3087c56bc08102a92b56278853a95a72d645b283cd169d2b4626b8b68959f337c66984cd19ad2b36026806c958f009c00a810695830bcc99c82f6954711ec248481990322a8c06f80dd193d2a8e5518a8c956b04ac544c34d15112a96095820c95472b340718ad69543046c9af4a6f86f60dac0ad49c3809a502a4dcc81f10c12516007945690f3009c1334869895a539a40cca8d169a03845b047af83a24cda271c1a305c2024a1f3c4db0cd61a921b3cff9203215cc80b433d899213045744251844e11bc238803f00b200b20a8c3e707da0f6c64a40d981b2043459983cd166d046682994b31c69043606c83d107ae312207dc04b276e01ba076c3430692138a06ccb35188e0f8c628407b81b2043203cc07918c2313c1e68c5480f301e462883d9189101e61e983e5188d018e03c833d0dea03ec031857f04a1018e07d8229067a1bd405d85110dee01e4076806309e613dc27880bd246a387c05a821f27161d8c38b937900f60af417c83090c264ca4944943b04ba04641c2815106ce1ebc79384791cd242341468c0c8f5f20647c98e271e1e48a47be87af178503ee19e86f501761bdc27a84f705ee03ec70f822e88bf4de430c40fb81f60ae219ec06301da087c3b2411988de11c408ac119022a00b2128ce1f271503ee18682f726c60af203cc64d068a01ec1878347057a197c1ba80ed00c601e41df80bd08b6087c8e2876504ba1bdc2c840798c9a0d1403d830f068e0af41ba836906ee0d0c1a4806308de11c49f180fb00f24a2414b8879048901e603c825081f74f8c1a2864d00f60c3c17c836906ee0d0c031812901f64d5c22f9339005e01140ac8459067a354423c8d30867b0cf4036877324925404708483d8096270c051433d809601346c14251816e0bda07dc347068a0af49f18dae81db018c23784710d2e0ebc128822f067a06dc0a3814b027e1aec348852101f603b4016883d10d221e622d806690d30c3c9b78cf9068a0e1241ec5ad0612185a348c7550c37177430a456386120c341c2433d867a13b40314447851230aa1dfc58b05ce163a19ec25100c60ebc34b822f09ea13dc2378471067a06e405b815925360dec08c9363005a025c6cd433d875e1aec34b85e306be08bc19e938b06920d141bb82bd02b2) (ReplayFast.packedGroup 6 0x348c006839703a2157a1cbc08b017a39e2006c05106060bd4460821d12520b04045808d0062108c00690b686070e5c181839f0d160954954439780a207bc0a3891b1182223c10e820f126624a447f8393072e18dc3fd883108ee04ec2b04637827610b21cbc2cf072d0c0e23c808d017a0c0c2fe8ee90846461a317c47723b1124600689528847348c018804b01261dfc210d249285d0e5e47a84710116023485b916b199e0f3c29f84ab12490c0e04682a5858e0b6c8b5413b8e52509c3ed405180a202f469181470116023404488e7043a27bc192832b0276264418c82a500620a34006830321b10a96043808d12ce239c458821d041e0e5c17682f3147627bc488823104b6535419288ff0bf6293c3ce87a3132242ac43e87c3139e537452f861314e625040b1c6c50a521c32028c33102c60c9c1968d23011a02f409d805082c7083c10b88d282774efc9268eaf0f1600c437440518116348c1968327017a0a940468089066204ec18c860300a2058c73c90d9051a0c0e22d90e4854b213c6738e7882c704ec691884f0696021c046816312a60bb4179825b1b561e1c3c88cbc82c70234044831908e20e744cf821d081a233c21a83b525ca460a09dc97b043a231a028c0bd00a23b94902828d08b64852028c0bd08e2014497291b880a301448da828d0c563bb2028c45b23950036691800d01261dfc92492450012002c0b381c9050201440068d2301261dfc924813b083e058c152924d076a46b43ed845b06031a046ae4163884e02348b5413b81261dfc922800b02d50146238808d24c650bc8c4918325ca462a027c069017d003621088c5028e224c0498d230696022c04388fb027606f40e180ff12ae014400690bf214e35543c387f1069611c421183fc801b024c3bf804f001901460438089072e0e6c48d896b0d022bb46a88295017d013e92280c4801b024c3c387c9009e022c4628087038614140de80d50efe4924006813728f204e2027c30307720a9a006c79f14561e74049877f248a49243c1800d0c5e18dc3388a271a4e0c04028943d22250036248863f0c7218f432080c7009e0144006413b91f6108446281471126024c3bf92452492348c0f7821d041e254c4ae88f911fe0e4c08781630e92247c140888502761e9c95888350ff6156c2168bdb000e50ba48fc7870f92022c85f83d30559058e0a38893021e0e4c0f7877f24921e0c691834b011625bc855894f067e058c48f888585f6221248fcda903de04ec3ce8a2700a250ba0b1c33f021e349c0b18dd717f523ee21088c5028e224c04987830efe348c045808d1b9a372c85b916b0502460c47d89530726247c4a783b312ee07bc10788f9021e058c5fdc00d009636ba4bbc08d1aaa442a48fc47109564b5c29f48fb811a45ac04587870fe20d2c2388087083e08744da83fd0386108e36a85188843024c3c3834b010e02346c38421083e0bb412d84231b5645aa210c42111a60bd4460833111cd108e6918d9b012510866c38d3101261e1c3e48d23011a247c4bb8421228e2fec8a6442185ea1dfc92487871a46051c1a5808d0112096c6ce8dcd1b9645ac6d18dab084610942108cd722160c648c4820f112e23ec9d59263021e36be09d805124a136ae3f893dd07f9368e691808d05fe462466b8929064e27ba66bc471011a1094213910b19ae462a6cecd231b371e1c3e4948c92ef1e1c3e4808b011a523485b491f8efe348c045897704b6247a4bbd0b50502459248fc08b1a461dfc6cd87870fe21f241a5808d0bf61b5448f83fb05f2367415490b6923f1e1c3f885fb0daa0d2c0458d230efe366c1fe90ab05ea02344bb8d9d216e0bec48f83311321367614083b52305366e85f8281236525de4df8977064a24926c3c087011a0bca6c2c1ef2642222a6c1c0ff0a3135c61d1835e9abb0e8c35d4d59811602348db9187076a439a6aac20312b934c6045808d1a62290c6aa8d5d0c8e0f246ac4d5d9aaa08c4045808d25520dac9498d59929e355e1da919e9aab02348b84d5187461a049544d318462021c04682ec809f34c4025804f24a204e2698c00d018a031c3f04d2783220ed404983fb0fde1e12691c0892021340e112823a943328644754cfb8786185217ac087011a0e7c12782f525521a2c34385fa99cf00c44428092936b1a3407f89b495d706440ce90a69487022c8654a15942a290c2868a00828f2bac07a80fd0116021c046808919ce045c67d8fdd1e8642dc0a381e3214e278420c90e1033e340267dcce7010e33ec68182131ead340e6818cfb19ce2bac07a80fd0326084c4f091309a0733ec6738aeb01ea03f446b82131a06278447791310a0e237267dcce7022e2bac07a80fd0742022c04481ef03c6056c20c841d081e278467d8185118e234c03f8325118133ee043808d01123dcc7898fa70312231c18286191f59339e0a38ce719f5340e046910b15d603d46814ce795d603d407e8471010e023428d8ce71eae442c898819311ba2854681d0ab119e0ed48894ce788e2146c043808919ce3c4c7d381cb031222f2673c4710a3602240c28d0d11ba22f481081fb0aaa285467c88d319ce409267dc14715d603d407e84710116021c7a190a70a3643840cf88dd117a15240fd8555142a438c46990eb19cf1d5c29f4ccf811a022480181d12305051e57580f501fa))) (q (ReplayFast.packedGroup 6 0x262a31fc40d0c6f023404492cf063112ee36a8087011a293c2fd832308470bcc4b04137801a04dc53b8a570976108c52d44bb801a04dc53b81e9011a022425589c9097640d41d28411131610ec52b847101160234044821d042e23844868a350a3a05842858fdf05f642e225dc00d026e29dc52b89e90e8e293a211c72d149d04de238808b011218dc211813713160bec7f183b5139212ac96b8a5b121a28d429f8529205504de043808d026e258421182ed0046004404487f913d240d4206821504cd108e31b800d08e2022c0438089201a431c7c582fb13161f6488d8423041e1dac47044238112403404590c70c6e0bec4c5863f1392021c7c58137001a11c4486816108464efc25d91ae8fb307bc0e588f48ed7064c0c591c126aa41ca31bc08d22f904de160808d026e021c7bd85fd08f2466a09bc2c10bfa021c1648fc3059e4722006c6370bfa18dc0438023002202243f389e9026e294c3ec826904ca0034041876b017d1f6631b87d88ed7087c3b58a34826f18dc4b08137010e008c008942704d201ea3f3c6370fce258231bc08d010e0bcc2fd8087011a0bb409b883513d2231452987f5215627241ff83950c6e022c0448231049e26ac4498a090fee293c3a6900d218e10b419481ef0396262c47ad2a51219231609b9427010e008c008808d05e60bb413383ad24b217ea41ac087011a20d4529884f0bf60bca41ac8c5026e021c0118011011a0bb421c899f04ce272441a9308918b04dca13899f073a294c4e48435087220d620888c48c6f04dc3fc89e908724acc4cf821f11c2272451a88ab07ae26ac00694270c6d1fe63fc883193560bd43fac7f5126d1fe61e688308feb0cc452747e7865e293a2b0c413062904de09b87e71b0e258404380230022158403d47e7826e021c04682f3026e008c00882690fb32584043807a8f3f19fca6c463789ba294a2b0c265001a28d42b086370bd2294a3b5c4dd11551c360f7838908590ef63398354826f1ca4045808d149e17ec2fe92950dee272409b8a53109e1d544f48a5b146a0ffc47c81ef077a23841e8864110fe220c3f487fd299610b40b08393121a084c45546418d8a0ffc04680890c810ef60f7808b011a4a544e486c507fe086410788ab121a0e4c294870d11061ff42168331079a20d449b824f135504de045808d0bf64a544e486f70bfa293c394808711ea27a41ca88f903de0ef44708219041e071451a88ab121a035426e810f001a04dc4d5879f079a19b43b543bd91f207bc1ff83950116021c1e8842d0ff21fd43ec88630fce23ec8608f3d077a069431883550d4626ac2ea82f5126d23ee0438161121a084c51a88ab09ba3e040c991b091f3022c04381c311c20f447a848f5811602342fd929513921bdc0438757146a296c46281c310f61244470890d13ba3ce429488ab03f2445a462ca5b146a11c4045821f043a085c45588e1121a14fc26e81610a52438a460c7fd08591906320870b1316180c18c48938cda0d4a447c39d110b1a1c954484f8eb60ea492c4835879a26ac3438d5114a60f341e889ab11c200341b094c501fe22ac26d8a0490630f944e490ab14ad1fee238808b010e03540de835f11c21a1c34689d88f4f3f9c7f483b51fa51e8e08b81e28f4319b45ae479d82c22382360c67b0d691906304873b0d8a102231fc08b011a334231ec6c10e1918e620983ca8c6f1584529868115d9158626884d709ba288450288ab01fa021494e4423a01a07448e143fb8826186209dc189178d04d64df899b07ca2752006c08b010e0234044834b001a3dcc7898f43026a04ec0c08561076a0bec1fb87eb07ea0fec20f8427084a1b547d78f570eca0e8c34086bb1aa20d7c0db8fa70dbe3eac2c285fa87ef49e4155413b810e022c0068f4301123c4c0468f7302763e04045808d076a233c94984131a0104ee09a8087011600347a180891e2602347b9834b08461b5409d841f1f020ed41fb87eb249249e4669413b8846021c045800d1e8602347b98561032a0ed47d3813b215604d44a7800d010e02347d786f705e51586043800d1f01108e043808b001a3d0c238851d1f4e06547c04147a8a64e9a09ac087001a3e041608087001a02347b981351f5617fc85586870bfa022c7a182cb076a3d944e793cd04aa3ea46ae89250baa274a09ac2d11f01014633389a6801b00345218191233d00360a3808b001a04d44438423214e01440fc88dc80a3022c211800d026a051c443805121d6429c45e8cc908e2237428e82030922234a2afc8c10baa23aa248c08b0112079423889090eae14ea211c135001a348c046919f223e45c468683b525ae233a09ac135001a01448f1808b010e070c04682f30dee0e5a09ac051001a051c0458087011a022421190ab03861244449895d129e157c8dd9113026a07e43ab88f910f607922afc08b010e070c2af86f708f235622afc08b011a462c1da90ea8923124416782e323161bdc8c34491a37645ac37b82d3236d108e0068396826b014400681470116224c4ae8953129e0e4c10183ff214e10b424887f9006200dc3d08134872f11c40458087037a360c0e143518d8a1c32181c1cf21c50146006813b0e52509c1ce8729086e10445328350801b014418182f51182087409d81ef00a20c0c17a88c112660874494820f028e223c1c988f5021e) (q (ReplayFast.packedGroup 6 0x6dc2904f51829606dc2908221111e04126eec14b093e37720a7c045029d3d061468bde9e7b10ac1064f3b888608ac0164f398a9e10ac1054f338686041a795c30f01592de62e98b789e4309ec2de4f1989ee05fa785c185260d3bee34185909ddb04bc0c780e89d8b0334251426b84d6099a72ac3b5299d389e30985ea9c370d640824e198d3a1a642a04e1185ba1b7c2fb4ddd836e040a6ecc7570635375e20684349b9b22140824dcb830e04ac1a693229b4707346d1497f83921f9a3d4c18712fe1ea45514ce78c3e339a6d7c7ab260d36ae0e693350d9d36a634484a29b4f06640744da3830e08126cec47d26bd366e0968a5a9b0f104439244b9893212e26c1c5b508ad25fe1da897e8973033425c4d5da94608ea6acc22b0ad935561da81689a6310946734d2785fa293a691c2c1297534361da818716ad1d4e21587090ea5340602182e525c5339e17e82c5066d335e0d8946696c711ec3f046e3804e0304371414d829a2d8a669c7150ec533461b68316999f0d0c1a38266999313ac28c4cbd85062312525c59b14952fee01e81410192040a5f1c3b1055d2efe2578a5286430cac1908bd696c70d64a7f4b5d85ba4d6a551c1cd14e529ee09193ce949f0b145274a73830e4caa532c715268d1b8e0b683b1057d199e09586cf0f621eb43e092d10ccd0a4624f86e284d70a441354a5f836a13dc28f4a5b8332083252bc2c5030e0ed4a67938912fd294e0e6852e949f10941da833707ee1f2a0bdc4f702f5253e27e894e94970bf43064a43881e10ca51ac1b102c528ae215833a944f288437a938a94431474290849d271528560ce8208940b13dca3449e98aaa10a6214820893b30154030846c90cb21944ec8197034a42a24ecc865258e40ea126c25f049927561a1834704d1274e0e3894f0385272634d869d00c2115a4d5c181033a065c85191bd25e641ba4d3c1a9034a4112270c4e1133f11f4251499b8322068c72c498b8322068c819497f839a05a24bdc349068a05f24bbc22912c125be34484a692d714049fa4961857a4f2415c495d804e05da0eac1d5028a4e624abc017005609824a7c0cb02fd250634592a8926f191c32b858e92671a6ca5a49258bfa163c34185fe923f0af45d7941492370624a2c41518312516a0a3c305028d04360a8810c9223014c930490d858e493a17ac38f05e924260c48be291ff060450a48fb80622d8a438c4cb10e123e601994de90b704a442d48f586ea4712470c66b298d224e20c94d0852b0b9c14a41138996044a203c38f11250d462038350918b19b45df48c18cfe369a25cc4f9097122ae0c793a290db171c436488383c2106c05648818d3a25fa43fd24302d9098e9c9826290c7045c0f5483b8dee147241ac4f7035e1472418c40d06391fee30f860c8ff3151ca7547f7835607540b1840b04410d06345858a867f0d0419f816a8feb29ec30a47f3811a52723f4c12b01cd1f9e0d992f48fb3001c3da877701d11e862a684af0a5d0a5601f829504521e762c282648edb04b4103476b85d2026a075c0eb00591c3602594408e1711cc372c44126251b8ea5d81bb0082032c27b94b926a205f4081851f0d0e105441d83a105ca4aa2367c1830d9d1b160c194428d5319fc35a46a597261dca333c06b0c83002411f463f89fa52da1e3c34b0302039a0b9c173078d12ee143804b006a1246210806e8143073c2a480a0884310843b9442d88fa12fa1f3c2d701250e66159841310750bd644982830809058e0658176828b10fc03293a4826f3ce47a841138a4e044a028c6690ba60e64351400d8116023409b872900a2295c0b19295139200344b083cf07aa0f6c4f489ab11c21d6c0a289b5298a294c4408a051156218c1cd83e6801b014452b81370e520034264842d13d21d6c5278a53028a22044318491126e0bd43d089aa89230e642ea86a8828b022c046805114ae4a540a289c8885b014452b81630116023494a89c9079a20c20b1c16313d2014452b81370e520034045808d252a27241ff849114b61d5421692c114a621ac0f7839511811246527816313d2022c046805114ae4a544e483ff026e1ca4043832f0662258449b82f30c820bd437b8883135623e43fe870c885b014452b81370e52003426487550d8e294c52783950d4a1aa4332866d0cd617544d58a05126e0e7c1af82f5093e17f46084423893e0d7a0b1c13700a2295c3ab8a5b21562724203800d028a21fc3f494cb2582085c10e879d1219051609b805114ae1d5c52d8a4f0e52051420386c5085e1c2c31b8609131505160288a57026e1ca43ab8491146a296c486840702c5014609b8729001a132425d869900a227a4208875914a628d45278667084610b443b88630fe61a943508b5d070e0e6c1cc85c9135622ac49b8a4b068609cc27584e7028a281451087fb0a0e2a8a211c6d5097617ec25589c9010e02341ee8422885b12ec09b805113d21d6452986670daa17ec52784ab13921b0c3948087011a1b8c2f9842280a312ec25589c9001a13241e983ff146a18fc4558393040601442168a528c7f28d425d84ab13920ffc1e9800d0992022c044863f14a601440f781fb0eda2432216ca35097612ac4e483ff07a61b0c09b8729001a18fc4558203085a1fdc41386e509d2281231fc4ed001912ee25d86d50ec204da25dc63f0976) (ReplayFast.packedGroup 6 0x18c43754423a84e0e8c2114c9d86860e7c1c243f388364f621f6c73b1a350f6e1ed83d507de0fb45af43db87b62d2c1f98c9c87b70f741ed8b54992b0fbc1ee8c9498d704ac6d34c698cda40fc2024ba3974631a45cf852b18e52e8e6358b9d0a4a2e8a635c5270a5231aaa2cc3cf07d20f8464e528d9ea24a34a2c8ceea86b04aca1a5457a8ae535614394a3851a4572a2bcec305123a5a7a8c70728ad33de24f8f5090b7216c67b4c75858631d2a35c58129454d260659348a72f19e49cb4f61836e3d82270c67f09c1224e08b8892823f047ca35487589e221d2a68c08b08e552160199484a8fb4eac17f947ca99b1e341468072a99704aca1554c78e221852a62c0530e2a530e30c861505f216549fd54bfa28653baa5bc001285d52d670f8229175e0b9c2ff85fd0d061b2c85c86e5287d52ce01a828700dd4a962be92a4a94708ac2d7856ca93f096c083549d85b208fa3e2c6230f89526e30a87f526e5525621591aaa91b2bc49e14a2b8c5628aaa45c2292171520e14680faa03f00c480f51b7a36e1e2a9aed35d0f1d51dea3b91f70c5647faa3bc6290c4e47ea9ced14329cd18365fc939d0c1951b620d872087170e2c7b154699f22122c7935467a8b24a34697d4591a5d515ea33928d28b2515aa33c7330e761cb4678545b88320c72697c7471a5d51663a687370e8634b2a2bc72b0e6a3382a29c3a51bad51367c680531e1d30f661e80a2a87b0bec6e3942e8edb15343b6543983365132a15c1cf1fd14f0602689c327824e3aa0ec1d12776490c93a540f893e4fd627b81b30a354f16a0593c50f414fae2128caca7bb131c27753d793a6535a571c1cb14e61ed43d987ab24922b8a385c08703761c2a9e6c7d1066d4f2e1ec82f4a78f1dfc92493aaa77f187c65653b78c3e2d72382c1d70e094ece33f86baa753077429f53a789f213ec38a85ff0bfa1854379949ea74b14dc30c470b8e1614729cfc031012515ae13b856b0b754e6625793c729cd4e5e1c680e106ad4e4e16d82d722952d5e330864d0945043624591a081b303640868b5716960f3c5a64b5787c20f545ab4d19a7264e5c66f873b1a314e5e39c875119e54e4e3a6874b0e66338a9c4c47723414dae1bf836d02b14abe27893bd255e4bf29adc19105b6024a99cc04b0396246c0018fe88f2f07343cb4f3d8aaa3cf299ac67f0d714c960db814b093e0412984c833276102561ba8369261202542c2829ca6471934330834306920404084814b094502561a3834305d650b404a8268a643129c28c449180961242989c347068601141335309868e0d0c02182eb04c14af60d792bca5eb0a2419a4d7f85824bcc6bf4dbd869a2f223e2d25b05fa1f1419a4d7f85ae0b1c6de4d659aca0bf417f8d7e9b9f1c9c3ae4dc7a9560cca6b2cd9105f6373a6b0cd61058e0b6c6e34d6186ea0dcc1b483771ac20b146b252f3868e0d1415e52c780a64b1a581c09916054b8e97181f903e22d92971cadb03ea2a3296ed4ab16b94b6e1a3834525b532661f283d319314b6e17482bc9e330d141a48f18a5af056c08052cf96d60f645ab407780ee01f497052c78186246a95ec4f712f54ac608183a102114aa60b992e6a54b160ca0347b98f7201c2103c7b3040d4a7609184c0a537066c7c848558b06215294cc29f17d616341325281907215e293dc0cb0385494627e81dd0a79493ea3f8f26a47f01349d050eba1d61482296c807104a14b2917c8fb270250ca5efc4fd03ba05e2145c03505162f7a90ac47522410abe00582aea41711e4902c4751f21472623c8e36a38b11d48ec51c388ea41e28e0c47522b146f63438360a37711d476651b78f5630528d9c47923f946be23a91fc9a0b1534682519b904a1e82682c4af1a09461e34f8d10a30711e47c7515388f23e52863c94d046e258a529c6590df9039e01d8199069a039a08dc11b0989208e01c803720a918762a681668c1b166c30e860c82cf12bc0e68a53030e208441187ab0fc6431c0b3500d85a240326b1d38902c935866b18d61070924962218924a2373e1c0c38f5ca077045ca0e470b8de21be43854e658c963992482c905032206a481d49ab833e26aa88bc49f296143f62c7868b0d122b1a59dcb3d1602149c59d50eb89ee06f272fc49b019a040a4cdc99b1ce6062c72f50e38d12128c32e858e96fb012ca1941d5836e0752571c1cb15c62df20abc37f06da055a863c0072815430606884a684eb09d413c8384a173520c4b050ab83963552854d45108d9428e26d84d918dd427633d86fea11b032c0d5817ca113009c00a8ac704320422839c4f124a9418e21f808b20b713dc2395053819606ac08050498dda198a822c1d129d540ce6108c270e763002818c4110c313cce1a48f32a04b0d0c1a38260a0470114667801d00ba4c92810c77d2869407e0998fe8a01b0ed4156800b02c93ebe1a28347057d353e0d58fae9a9b353c6a683849fdb068c8df4d959b2a424a7f4c04b25793f4e013801502113f460d181a9212d3f0e0a581b7093e37347b04faf81964e627d5c4f116c1075627b80cf036e011404584f72752032c0ea4fa7889e2ba27c5c6970d321d8a24ec78d0fc653a224bc49d092d3e269bc88729f0b15345df4f6d899651b27b4c3b114090fde1da83f69ecb09c496e417b835e05ea3f0c3ff0fc13d8624f85209eaf))))) (q (q (q (ReplayFast.packedGroup 6 0x2ccaab6c475239955ae70f86e527164122ab4d2a52091559e27a94d30a3d55966888d130e863372ab1c83b10aa4f8a0c5c18b034642f2843d2d118a140e68438193207155861b7836b03d50d560718354a54b11c495253df89e24abc28c4d0185ca08a49ef8d00aabf13fc5e0555d873a0e941334c69871e31a2aadc4430882161c2ed94c70cc5556637686f30dc9555ea6e9386aaab0a1c01a9262a5ef534c97b529d86f20dac14e45358a6a4a72aa9c40f03d5554621382d5066d3bb60618eecaa6b0b641439534aa9f42e42ff554d8362388aaa5c3a504e20a5a43fc1d110fe1ebaaa4ccff0f5d54ee138953b0539521e3d781d10186521aa9bd5371ba9551e3c595458f5605a2aa1c4f908e555062408bc0aa7f0b6c888511588ee44529efd3df04d152865d788490b0a104ca508600aa7b2ebc11489610d9617fa625c623051a312aa9dc36b063954e617594baaa6f1e240515263809637543c49262aa6b187c6255533809a1a94037553188361b1c9da88090dfd54be3aa93b4880307cc200552d87521adaa64c6d102e25322a95c41126e50d4e33983e506a5533e1d1868104c63542966c4e90d5104f69cb92cd02794cee04c81c68ab707d429381132676156a6b8c75708691a3e3408d70824b049434741398222133c09c4c618cfe318278cc2c5299d388e020876a82a3030c0a84dad9ad211dc6f74d7b9b5a073c0e68d891e3235ea6d6cd8b1c46072c78c8dac96a30d141a484fd16a154a62b7823caa4f1c5498d552589d21d92999c1cb030e4ccaa33cf5128ce33d2a91c0b9012954860188f40aa3f0a3461e551d98ea1f243c89264aa2f545c714551b884e0cdaa8cc2ff187935761f88d5caa2f11e46bb4d39a9aa0dd41b9836906ee35341448d38a18747b476b90c322c54a6e2999372a293185c39050c3850e2c8a7bad07f1f2e065c89342df85920b7c7b74f6788863c7a7acc4410a3a12a27a2c6d30dc93cb62ff815c9e3f17fc2c84c71881a10ea633cc671ece0b0c7ba4c6785ae0b1c8a44c138d1616425c1c41107852db604d80be96732db45b9850717052cbe4d38f5325363c9a517c865145e3d1479681831eb12c969248794945f2c945178f1e964b066c0c48f1c934f269c83c81972241269e0cf89a68a1b2ce42868c6718e11436286850b18c52c8e5978b250a16141c5914b2f982630942848b2e964b430c5924c678a12319aa8ac47108de00b284bc4f709e6034a7dcc4791f7127ee4fd90d10312064c7ae48f391e6064c0c78f3691e73edc0c590968cd711dc7c9435191a2236447988df11da19ac1a848e391c60034016435189ae1cd41a847df8bc60c021a8c6a10fbe0d427afc0811ebd4dd6a4985fe985b30b48d350afa6ea469c0d08195215d4dd68d3913f030e43c291ed23d227a44840c390cca47b468485e8189222144f60d081952149446e17d8a4ea187303c2868c24a15b4dd48d14d83881e079a032c0651b0541c6040923c9f9f235c26b88dc9ebf087c0a94f49833a06448524c4d88de146a616cc4d18591f763ee8f489e9741c47c381a5237d3d268d08f7d034a41aa690cb6f23cd347e68f911b1e91347e68f90c3033a42b268fc191030a4462619d0d1234a06447ca4c298d2e1a643ae46db8db63f3c8d346db8db61b648f442e3859e0b8c8bc4b7f96fe44648618189237d2dfe5bf90ad032a44f25f2c3b5059e2cd25bfc1a1030e43ba594cb7f17ca2ca42e48b2a97cb17545f24b7f965a2e042e58b7e8ba715bc2e98c28985b3d2c0c38f5e920b3df41688f6e8fbb24143ee8f1d032a3cb23eec18d0fb924160d189048ba7174c2e7893e9853250c53685d114a92dde6148c331a4230b468f4b718a1a142c5014b6f88ee3e5258ccb1916e22dbc2958b7696e314a42938b7096332c3c58685251631544e227935eaa2311e47c94ca199420b7416f8f7c96732cf45a185071671543e126894081d703e4075545b84e202aca2d4eed8066122c776420783960a04103544fa48a1ecc3b647d9839e513c3ec876caa1b127c839550b8fea4ed2a84c08d05ce2ebc11485fd0bfe16242c090b90d961b9433184ff08e520862a68820a987014ca6146b58d6a49fc33d85faaa0f073ca48439f849e0e7aa82c5690059540e2b3858ea94719a42e786a2a90308343da881d0a1d4f16a398881097e12040bf50a784e20c72824c08908e533e637b8520860733e485383031fb93bc63368405290221826aec0350f9a1f3c3dd92d11ab93a7e2fe85ff0b0615f48244243806a01aa11ec243000a08f26d7c6d112c12efe5df94a31d3d2efe14482871de120ce41982a6904307345df93c51042001c6d75501887e11b2a7dd1a529eb45dc1da90d0a9e7452c85983b5228932ae65583cd19c153c632e86570a0553ae85283b52211483e2aa85570a9e483aa6fc64729bd336632e86490945335666e8cd509963362616c5cb185934760e781cb21ed30a66148d1d185617146184d1d8ba6173468e4c298baa17242e78c28a9c7177c83354df8cae164222ac881005a115409284c4a32f46ac87f83b5232d53761bc836b052d4c2617d942f05864c22a6cc1d101f52fc63118bf0a82f186430a827b0b754f6601893aca487505c92187aea07f05641104da780a6513a68dc48b15c91bae061818d01d11b9e18980ac873f0e7c44246318dce) (ReplayFast.packedGroup 6 0x4fa64bd84392356498405f959927d209fc76b959b91f64e0497553e9ab321094495832712fa02ac48195951dae00c402693e911f54df64bd937d225556664bd912aab2f10fc8eb54e78d0e099a762c32f0656179c49f43d79382235476283d7073e2682a5cc2891d4d50d652889390baa2952930c0b924c202c480e52619dae25ec895809d087e475c026846f286a420c93090d724ee072c3c692d10fc652cca739163095a46ac21c8425030e240c46a809903ca14ec4aa9379058a4d5c8be5261887e475c026846f002e06c4a5c8cd7013607241d893370f1a4b44a59916305d64c648ff926122f950d676b897b225610fc8eb846f006650d409587731fd2073c5b091f4879f0f3c4aa83d513410f3e1e783cd129956560fc81f713cd275eaca895107de275aacac3d507b225c2ac8c891040624d29bec97b235610e421289f0a56f0cb44aa5283851a498a4bdc43f23ae02f476b897b23f602d405d901d1f360a3465780312a6648024bdc46512f5354e23c8f9a92f725ec05e802b002e10fc8f192b72abe11b4a1392830bc6268c49782671aa6281a95bc43f23c602f476b897b002e00a423692b726fa136426d812f1482420ca138106a6fb478c01580171152135c45b94272506178c44d82671122354c45652b7817a10fc8f191d708da11bc2208aa1256e12bc59891f4a56f478c0158017143e135c51694272506178c4d282671262288c6a9c23722c525eeac88d53235602f476b843f23ae25ec16d939f0f064b4495b497b830225ea95bd37b08ca47ea6a9d1e3091202f421f80bb1f36354c95b8181035e06dc8eb8ed721ae420c0268031018604bc074879b0ef24e3a95bcd53099202ec7cd846f08860094819851d09423824705937d256d354e05d8d52ab2302ec7cd555f9406284caa0c441087e137426888a3154227faa2fc6830b154b3e2578545143d4ade23c91fea06711bc22084a5094e1a1428e497b835247b4014846f0322435c0be897b0a3a1b2c28d86851c161b92762c8d513820f7c4fc4df1860e517a12cc24904b200b26b9c36f256d359e9678d5b879a0f945af4d3d86ee0da40ac4a538c96294a69dc5851f293486a24932a97cb09b44f384728e6b146407f851c84bf0414762810084af16042c48585077e17fa068c34901a22f0201fc043008a00fc12f8257043a071a12bd03304be1d6c5f28d21007e011412b80430e6a1a6c6b98d5b1ace069c5944735a066097c3ad8585007e2f9469d8011002e11ccaa08d210dda56440228257008616045e08d3d08fe1f74594873508b22b645748f8e84bf17e401f8be51a76004400b84732066097c02280431f1634f4a8481c5252a03647be4be588ee00fc0229079007e01140218017002217e46f78df12342068c23995091a7a4a548b981c517ca43329f6c47723c94a4623b91eaa0b711dc76650338d0600fc00b801129a61bfa6b0c47723d9354e8f684771f3534f6364955e9a77010c6b44d35aaf2494c30a4d21807e010c2c28d2098ff11dc8f34c7d88ee38da639c4771e4d306661d8525183131be3ad952c97d713ec5e047358b7655e45f54095812a1cd4639873318dd31e6ab7901a967f0b6c8d547358e721d2c63f409598f231f439a8c6c807f004400b905b00261a0c2fc85850022005c021803f012a34f437b80150b0242e469d929506fa34d459f4d3d8de21bdc2c085850d061a5c96686b517824e2c27284869a771bc49b185f90d0616140088017008600fc04a86f70b022cfc21a83711a6b4e2c85492b327d92cfe2fc8011002e097c37b959104ae2cfc8d58d191a6a34ec1958ceb19ba1cd46774d3b98f231743a78c6c9a6b34648199290967f036428a8472812b1bdc1a2836906e64bcc82d80951ac210d469e8d531a7634d42138b3eab23097c00b80110bf25644aca905b008636b2acac345008a010caca86f70eae071406c8dd0ab2b0dcc3638043002e00441e188091b595646363869904be01140218017002216042fc8683178211cc27f959127161bfaac9d01723de41f492190d0ab231bdc3ab81c526f203648d0958f88ee3df2819c41f18761cf4819409580d20da41ba8095053a40940228d6906ea01a41b4829d25e60d141a18dc91b2e37e4163828d17962f245e9862b1c1237440d183cd16362f3410e86f7038d550634e86c92a8154162219504ab1b1c7430c558b9aa2041a2dcc3790e2e16e202dc05b04fa16ea810c9c32042202aac4c5fb05ed21c603f92de8c7b1b1c33d87550df90d96292887d254218f41b28870a9470e3ca5143bd81c20ef2318c7450c614ea62068c65843e4c2a381c6cb0e052b1656284d909ba3192849c4fd2751124e23f84a287771a2494b413988f604e41dd8492896f0e3406e867307e212da318c5070c61038e0719092827b044409e421b84364c2aac3c23305e932f6099812b197a1a9aac2c04b188d520e0199482ab0700840088100a087410c0c58f4ea073062c81c545fa8be02b21dec38d0779037e07180df1135560623a8ee8aaff05840fa90a4aafb11d4901505da0ba062c7a981831e7d495e10f9256aaf702dc1764a43922e290aabcc61504f61862abbc56b0b76110c0165575922e1aea98ac49b09424c52ab9c6ed0bf518ce129929e8af70b5c1618f6e8aef15dc319857aaae302e47a9556f85f60bfc8bd4b3387b2)) (q (ReplayFast.packedGroup 6 0x2dc353c969063e375c4c945778e860ea405b832d064e375c4a543578e8625ec015843906ae0ea466284351bae102ca298619057e31e44c989990e7226221abc7430e5602dc13f85f912660a642f6897b088600ac00b8025087e17ac35785bf0c3210346eb821506d20e1c1d3955d27de22641ab8a5d14a21ccc52a4357888208dc33b857722b220fc40f876f10c20d5c06a86a720be205a44cc9b3136e1ccc4de48179426283c3998a1a8d4f038424586a7116d1abe05b827f0bf224cc3a18443002e0094014843f08221b1c91d8215086a1abc1b483a727de4f0c0838899064e29444d988b3102e283a44cc0170052041c4c689751132260440bc237102d20de00f956f12f91e7601580170f391d0e96280b70e86255419689f08e8725eca798743106e35445f248378e8653cc12d85fa8e8753cc96280b7053217b44bd8443087e17e44f589f1064e189453e897d046215dc41b884110da27b491d8742a9e753cc96280b704fe110c0158017004a2684ad385f913d6099c11b8dbf1b823d8c9f8847722b1569e962959ca9e74b1405b82eb05d227c4193897d013229f44d0959d08de00a42fc8399298227ac4e0823729e529f64bd8443004a0d0c6a88be514fa17e4ad3869927e1431e8638233046a26b2acec9f912f6565e4f8874513cd53d62f18be4a58b02dc19892c52b3a25ea962c29912f64b1421391a4a58b25ec96294f506861a1cacb86e50d8e567e20f959eab2f109c6e954f5816e09fc357959708d253d2acbc42712f556562668a1ea58b02dc4bd8443002e110401280290d2e19ec2329259284e4b141b493ef0946041c213867b0882128c8cf906b021a0cc450754f59d760a1c8a546af8056005c2c28266816f25ec35780b729ea17a4826557b94ea1cf451e504d926a1d4449f5033a06629b23a1c9fd0e72279a05bc0b70e8624ac4f886af12f6565c4fa83ad08ca49623a1c743016e41344bd556f815a31e2a7ac0b712f65664930c97b22934984ae28a6ca0671d44520502f883a0c6a3a1c0b70d5e25ec81790330e8629e43a78a448e871d0c4bd503392f627e4a7a89f4a05f17942fd4c7998f255bc17e9000928745cc17d901286a3109c2159110816f1abc4a180b712f617ec2f295a0816f250c1d286af086a0e9414c897b088600941bd837d06e60de4208840f08164fbc21c80b7073e40bc5d685e9087200a4237817f002e110421f846526be087c10e81010fba40cc58c8350a05f25ec1d28379082210e4206840b016e00ac15f957b052d02de2fe85850bca565414b80b72725250e4a1894912f624fc39c8934928708444bd83a9128624fc3a589348d5f25ec81786af2b5a107c1d483a52b5245244a355ad92f62f94ae6904d927e24ac3a389468d5f40bc35782991bf237f44bd8443002e009401493ef234a109cad4862523f21854363904b278656b449589a113be0eac826889eab5b005c01483a5074e248c4978891209b041c82655a9927e0e944f854f58e82279a3a1c7430e922902817c6af2b5225ec14c91a5084e40bca7a9599ab3227c2a7ac299234a25ec237802b0052375c21a8617081e102c8fc82bf02fe1894a7a89d0ab5325ecad895a0a95752ac19c5453803e085c0565285999645da8a4c73f12851abe2ca829912f645248d284270d5d4526221843f1f8f16ec395c36d25091abe221843f13da419c495429992f618ac14c42a394c6173c52642998b820a64221843f14c216ec1b683792b62572421a89f085331abcae795cb12f618ac4bd85c12b521abcae7937d0b2a294453689f10d3e0e9414c82a306ea3f1c6f3429992f617fc53882530e5624dc14c8a7506f209c48a442a38bf225a44928683087e1b94ad694532a121b2c69a8a7513260a8c4e8537da6fa56d453655cf8b8256c4ae683a913e256ce2e5892a8d5f17044bd95c910ae1ad4ad895cd0d5e56cc2e395cf0b961d1c49c85f9128d573e2e38a510bf25676ace8a708b8f170c2e3893eab9717142e18a6cab9325ecae495caab9b0eb4ad855cb8c5629b2ae4c97b2b8f1d34ae2c74f1479570e34c86c70dc90d4e1c48352871b26b450388ad14460e3409cc0e10271570628388deab7f45bc1638f8ca7274e4c7be82d51ec556f621f8de30b36381aaddc43f1f1a166c7cc55b9887e45bc2cd917aab6f19f42c742a38546182c8bd55b58b9a24faad9c44312ae163c2fe55b1a05e56be35b867d0bf556b6221802527de1b1c48a55a99bfa56a4ad5ce1f1c0d56a621f8de30d36166c3108a60ab4f25ec8258d510d8e29f2ad2c93f046e26caad1c4410bfa5654363905897cb2f945388a6d0e8627c2ad0d5a11482291439f8a3cab435684538874b14f156863a2874114d9567e53e8a750e6e29b24d4c9a90e7a26f2acac97312d21ccc4b64a7dab2a1cec3a68a7cab3b1d2451e559993ea565e3a589e6ab2b27f439989f497cb2f94930c7510e9a29025f2c46f17ca1d144fc51ff832642f26a9c477224125ee221802524c225ec6a98e091c163e6c8ff85ff27de3582806c7ab0f8e4032481d5951216080c4814d53a4c2354a9f4d0590bf520f6018883ca6fb17242e5894292f749847cd937d12f610e4acb91ab0582566421293e92b3a020c495559da6fa46ac16095972b324fa4059819d064e40749268ccb0f1645f43c0809308f200e48ff82e722c5) (q (ReplayFast.packedGroup 6 0x287a60bc4430882554a03fc07f182d56562208da8ab2729b42f9896caaf70d2c1f78954aadf11bc3448f58aabf0264179555d8d06570a72ac443087e3952aa9c3430d0e198aaa1c3e112a153cea798be4a7a31b1c33d93d0aa83149451447038e060af2a80c39913a153d62f889aca2934524acc54e785ba449a663c4c9114a2f9466394e6a9e729042658a2ca9cf135caca54e38cd2171435154b586e20df421954a181ee50d63429434a8a71a14ae154358882145c2545375936608cc4b452c58886110482f82990d36182434192c28c13110c21f8dab0b6d181e304860714e91826304860b14c14af61c083752ab14ace51c84d114494a1e220868d0945498650b85ef141d495e12d8c1291c7238c47850fda6ea17ea4e5c5ef11c60f7c4e550c794e226cc1f289f09a5f34bc4a3505fa6fa24ec53085d514c5413620583c4a06740c411b89b30bde26ea818c9470bde24fa6d5c017004a007c014843f2af255dc30a48e18bc631aa141c0950e520a0c47085f313660bd453648e1929a0bd44b642838bda025439484430b824a2c14185f312ca101e2e4896c850726cc51e8a6d141e0e3c203828311c1238e0158017003e00a447185ef11d1304e2218c1294ab0acca2e495592aa0f944a642a3854629b41518a610b8a2942151c2a30b86172452a45e58bca36aa72ac2730bc216ea45bc36f06fe0a72452cbe5114a136c26c8a40914b13244548a7f116d228e81888a51caa228a818d0311caa134c5015031943e13644ff5023a0463d1450f84dd1459408e45488b709a222927e3c46f088210fc25f935f024614fa4ebc9d712993d1626a84d31481395626784cb1151376618c8413175d375e345858e8813182c2044dcb84e220c2369c6d32b39021627680852a0136ae2218c6b0cfa094c2ff858a8d5f0d5c4b886af12d10d5e1ab85f30be229626bdca710bfe25a40ae80b7046226cc1f782f49ae3045caa94a338a4e28ca303c60714d1263e302898e9ab70dfc1b6815a9a5f248c1f2892a998b1b7c8f34c958056005c1338301053131be52885cb149931ae22195b697eb00cc63549ab83de26aa06fc41101bd0b8e33e82e297cb1324aaf4a7f89ae550253ec3e31ab50d9639783648cf30b1472a43558cf20d5250dc4412a85284e17294a093ef10446b849f5839235ea4f4c08708e51cee1f48c9489bf1cec69743bb89be0eea4edc67b18dd14d62408534936f10446ec46678066199a06bc7bd01ad26a602f90228fd300cc3f445698ad243f20ead2bd03a9268e01a8dca931b060c6d54905834227a244cc443087e538a0b0c161214908e68638939124608e448e483f89d24cd240bc1d1214918f623780170052041c28c81c48ba7094c0ae40df88de0df42058f4481bb037c4d180dd114512de25b818b1efa063479f44b7a0d640dc0c88f26884714245224095902e25ecae38095102e40cc4bd40b788860d0204ac817016e25ec04a863d2af61d4439d8a48812b174c25b8095016e25ec221802b002e108c133867d29ea162a211c42308de1cd434745d392f6205c13f88990ba512de25b8d51096e205c04a80b712f62f944bd868713ee567a25bc4b724c2205a25bc83f096e226640b897b14fe413225bc83f0cf612dc40b80b712f6226432d86fc913319ec34b86e50c7a1b2c4d4823722960f344e3873d13b520fe40b86d392f6174e2e986d3102d12de40b80b712f620fc22184b71df628dc3a78a54896f12dc51b875114a120fe40b897b107e29643a38a50907f025405b897b096e2f9240bc095016e25ec4f8959d13ce1ce43a589fd0c7a27d2211c095016e108c40b870113f1205e4bd80952b2d1e762f482668847108c369c97b0e921d1c51e46a7a2be0b248a24235888608cc11a89bb1826296225bc443096d108e211897b0ba729c43a88a44896f19f42c84423816e1c02171c4430b1616442f289568423470c83f40958872087421c82e3002e00a410f8101073a508c2118103096e084404a4423881610d204ac39d068602dc23780950d2e108c37287010da5025605b897b0ba6328404a44b7817610e2171c2e3016e11bc22084b70e02146c3428465094d12de4bd95a10f3a1a3c21c81ef042e087c3538a3d11d229c44d98a0f122622cc26c84b68d4f00a42378439042e05e44bd80bb0d4d1e76237867f1eb11a9e237851d0fba1a9a3b7c02b002e1a0ca73474388ca509a395c40d2061059e21f91e123aa44a48f991a902ce4352357c5ef12c51a9e478874511bd174e01584351bae174c17945f5802e1aba2e9c40b057d0b8e221843f0e5616ec05b947714c24acc474802908de10e410b8179017a02ec9438c330b8e4df4528867d2a590b4e5fa890505a60b8c8b4435794a217d453842998ba650d205bc7430ede103492b86a705320d5c6fc80b708de005c01484390e56375c95980b5017a02ec10b839d02020c547688f9502f2564ca5a94d48edf1d0c1ab86a7088610fc7e386168d4f0d5c14c897b23f21894353876f202e0bfc4c9476f8d4e1d0ca2984388d4f1a9c3a180b508711a9e3a1840d0e560c722bbc40d062d0d5e1ab85fb0bc60d5c2bb44b7821e12da2bbd5a112f50d5e3a180b704fe25ec00b83570f3a15dc353837106d2568c21c93930d5f087404d46a78e8602dc353897b065a25b43a5895e8aef0d5c2bb87430752) (ReplayFast.packedGroup 6 0x10061eb82a30bda08cc2ca80950e5229b452889690aca19a420085eb127e37e40288867107215e41189599111e1ff634395c3123110063348603012a1ca41cf89b3071e1014433886110d620e450487fd0af208c491982ef11d210044c78faf136e514c4f89553141d100604180950e52552c1cc945b2b5227c4200891287af187c15185ed0b2a0254ad583d7129247e46d587110c2e1c54a2995c30eae305c37a89bd01c625ea4dec46f0882009421f808304e222dc854928927b9038e00b80e3137302ec56049498b2a0a8c1eb89278bd6020c13f95ab012a11944818a2d233e478476586150e2a570c3ab91db0dea4764493911f084a15244f34927887e472c05a80bb20223e3c492c0312a65240e04a84410d0a570425143d7812a005c220843f06860d141bb836906ea37e47028dd10bd611a42328615052e379c9af875713aa528446883d68d1737e41abc4651bce2d5c51642338b2a0b0411985fd05461a2c1ab81ac8d4f0b6416e914a85270b6435341ada3ee17ac0d6915f05aa469a0d6c2c1012a00ac00b829312060ae415e84130eba32849bc809b035a10cc3b24903a2f20b148d3468b84660a8c16085fd0b2a00ac00b83dd0bd61a2c7008703a34e0b548af8269182e1b2c16282bd22f11a2e160802b002e0b7416482d9229609a4149868706be32848b494bb0e0517d60288565137215e2151c59505450f768fb82dd234908ce16085f50bfe17d41ee827f0582025400b84410dda08cc9be90250b0a37f45e042339ece025437682c108822494adc90592aba0dc470f8e071b82221411993750c0a26f2319c605235117d616083dd04fe18cc4ab82c104fe564c18f8ec5065a32844c989f10bea103499346338c660f74609868b05aa0b748af468b865a02543948a6d2b0e26ca1f7c443002e1934812859087bb0b04221801716e256d4ade83dd0c9a37e478f85e720490f76ada95bd16e20b0404a872907ba179c48191f702ba28cc1188d7b0be626ec16e82f487bb56d4ade893f128e17cc8d3893f2b7a251c2f98e010582564c04a844308820fbc1ee8923124e1a2c60992ab2ab6571c4a455bd85821654015801728be3bec34185e7204a24fcaae86151292181470391fd0dca46a436582d1057a45eaadacb71058202542ff95b50bce37e46fe9558ab6b0b042ff8f67002e56d481295b8ab6b24fc2ca80952aba556430a95b5129156e616092f31b7e0b2c6e44f67812a37446e9955896e30b0431982558b820254221844126fa17fc492868304aa2dc470f8dab2ab21d5c95583cf1ba12dc604a92bd0b8256f4aac83692b4918ce2e082c10b2a025421f945f02ba564c0418765074a0a7413886170c6656e416491d30b3647f2481c68b04aa3d9a44fc4791f192236220843f16e22a84481888d115207ec44f55cb8166405aae2c46f1f8e14ea626c2190a392926237851d2b8a31324c0ca49130227c24e9c46f079e02644e955c981723e3a4ccc6ef2389028625780a0931f181c4c98607131e2662ae3c60523f94cc604a8711266236aaae2c09508821a1425495c18dde1b9245dc095088210fc25f935f02461c4c97d48ad915a22eaadbc4af23e156d63028e06ab63020c2f4846ca9e71c4c9af83770dc9156e265855aa68303dc28e44038886110420183ff14ea4aac4e84981864a264a2e3c9810b8e29842e8893a8da71d9436952238bfe564a050c05301413e8e107817e9e671a24221802b002e17fc78f928b0bce0982663c21d002e02649c38ac096e3110421f8539097d26d623789b50a3a4a1a444c8d901ba222407088cc846b25c411a8946915b22cc2f788ac886f10441d48759086d25ee4ab815d12f5108e5b88a17084623c25b8cb712b82236208ec61f0c4e488a087c889021e0472637c443087e417c2dd8be586da10ca520c01700524c9c08348ed88ee3e8a08ec8ed1112236408e88cc93430dbc9a0468f8bc617ea06fc01700521a3c081821d01bd2606637893881bf0ea400b80291e66041c34080df086505f6221843f0546419c14c40e3a8be00ac00b826722ba08e423780292b5a567408488d516fe05f41cc8981134214240714a2d888210fc6638be5114a29042658aa114593876220843f06ee4d7c1ba846f002e009400f80292152517cabb80810546408c70e54a1a046528466394f2a8bf110ca2f55a788de14ec6d591a72346569c8e3c6270c3e471aad6ca3d13ce0cc449a55a993e20f444e855a7947a550453a53678bd22bb24bed36712fa24fc197892aab4b020c14e49db909e11944ed55a38886178c2c555a19df65672acfc3450d962672a7ac9b329ea2532464c2311df6223c11c48c391d2230c19388c8a07b06640c3903c92fb0cac18f897caa87061c820499d8d2e19ec37243cf879e2704aa1899c9df7110c77d49a19342248c1928974ab3b005c04c8ac091a3234446683d1133923461f183cd11a15666ad28a50ab2f11bc389853aaaf724d4498852711ed0fa62c2957287c30f844fc957b13410f861f489bb07c225c21f4c3e912a9564e0ae80b712ad554e1f18354a56f0cc495b48d59186235419888e892a30ed44a8514986e6037a524c327066225f24c0c92f13be0c944c04a33ab2629e2488c3b5122125ee11c915c923345243b1897a9217241c5248a331231241eaa9890b0a4a241aaa9c5290a56)))) (q (q (ReplayFast.packedGroup 6 0x87434c905922920da4219428f8bf6179c2c2858301320254221802b088210fc3b2875d043a26849558713017e119417684c3057e408c05591db22ae3b2c143957a80db039405b818100a208cc2ca8017005237fc700810f1f2e47dc13785eb00da3b4c235808123be041c34495950dca22ec811406d80a2043c8fb8233016e060421f91d3009a00c49cf877f0f062004968806d29c211947a291de84df10fc8e9827f01063b4c026803125a64e7a089c0e501aa014411980950e5225b44a689710cda17fc087840518d2219c430895513ae20e450488c50462044c8588962822700ac00b80291e66537c083904d27520ae2072c26f04aa02dc04a844101ca365c83e8d992ab23a7c2fd8583012a11bc2208765043a4cec232932081cb09bc12a80b7012a11bc221844101ca17ec2ff87650eba087499d869908221464219868906d20db425386e52556119499883bf22ee46948fc831705fa25e44cb83d912e9039605b943504de025437986f704aa08cc394828f013225b44a6895912be101407080e510be22549508081162e139c4ad84650162044c7688fe9202d0a3e2378443088200a40e381c5043a083c48c92ab02fd09be05b80510b2a02546ff8e0120fe043c8fb826f0bd60a3c15186832aba1b9448c86ef043a4cea151c099012a11043b2875d043a104423282f726160a5c2c384a6851f1654028810f23ee09bc2f58233012a1ca44b4896d12ae253477d915f080a0d34799897110c22564413863112bd09be028810f23ee10fc8e980b7030208cc04a872904fe179c0418ed30066013403787750f024e7c7cb809912d225b44b1894d0aca19a463b94a2821f08cc2e082a326fa0574129840712d102de028823308de036c05b85c10546043c12a945f02ba4df428f82530a1a47a212ac2a30b8209549be824f81064dfa087c09508de110c220928b0d1212a437b8f5881b7025423780170052042408084eb0102036c6ff8e0123be240c28e876523d2087c421912702f2154c869818911bd036e04a846f08820a0c41d84a2816f014404a824f016e365c6cc907f2ab209bc08740b780a211bc00b8029087e0a3c6ff8e0123a60d54094808114923b4c8f48033009a01b43ba87ab08ee3e5c04d838f0846469c0d380b7119a23648af80db05ca45e4a608bdb21a50e3e27584a486ab01441478e011bfe0374524846509490a3e04a844104de037414184a927c61bdcab742838d0a1a242fd40dd81ba2222137c095010209bc37686f308ca34f456c8f8b0dc909be2fd956f0bce16141cd424f80a2025421f91f71bf237f4aac824f0102292423691e709d6108a127c05123ee37e404a8dfd2ab2043e12785fa816f0d340d388cc80a301442f68233012a1ca42378443016e29b44b4925713660e3c087937d080a2184504826f1df616445388689141e0a0c1de8c6906aa22cc06a88e9162e332410c933a850729c44d983f1246623a2137c5ed00a202dc536823312d2495c087937d127e09bc14189b3012a1ca4202885f10fa21042b782310b0e0bd414786d50bee211c3e9839513e226041e69500872b165404a8729083e1d5c19b8a750c0e102431d85a4851f26cc04a8443088229c41ec89d125561d72141c9b3012a1ca420288611412219c3e1893f071e110ca2f815d251629c41188a0f05ea0a3c4629397218e0fc403480d511663304474410f8bce174a05bc0510bda08cc2ca846f0886043c2f3945f02ba02dc945823104a614644b6897105061724662410f80a217b42ca810f28be0f5c30a8395131e1194ad58e0523c2240c51643d78bda517c04a8441087e55743ab83771bc2119430f8de726be381438a8df3095e24c419889e2872b185423289191f8e10346328394821f01442f68443021e05742c88689073711bc23484650a3228b48ec91571d960a1c4a389350a0e24ba087d37d00a217b41198095021e25b4911891d12ae0fbc30f92b72b56556c232895f136a29fc8f0410f812a1d743b284110d3217b492b8443087e319408789a108660da412782972516130c232955b072b408c30f91e0852f11bc28c8a412675093e237801700521474080956f084622948f3846523b1043e04a872908de005c01481ef0176085c10e8179020212dcab7810f117d01461198595012a00ac00b82a3072a0144357824f0bd646943ae87650c3e10448fc861714aa0a5c118826707c64c9c10e89ca852f46942f6846f05ee457404c80bb017214741eb91e6849f1abc2f680950106093ca6e82f701764e1c3b2424f8d5e093c35785ed012a11bc00b80290eba1d942088cc718ca4e1c08080bb042e05e425b88e280a30e5415180950e521abc5368a510cd215942008579103e21843508051080a1a8c264903113660e1c1cd8083049e0a5c45995890176356a200c39514e21abc15185ed0b2a11bc11882f7013210042f591a50dbe14748f34401872a1abc2f6823105ee02644748a7104660254237827f01061d9451e851d083e142c8d08ecd1aba0cea1f1c2a3012a1ca453c8a59128e19a42fa43d78dbe25c44a38099050e23c40d08e8c872b0a8c2ca8401072a374449391a4872b10041eb82a30bda165404a8a51072a1d5c30a8e05124e47e21cac56514da19a4ad5823312d2025439489f112320e5436394e3182e219c4d9883907c615e447482312465) (q (ReplayFast.packedGroup 6 0x44c0418ed31da23b547648e61115a49842cd80e1135d044e015801704ce171c8fb903322b903dea63809481bb014434b809501b61ab4ad186e51a7e37e404185c681b7014434b846f004a42a48ee8de70106171c33e86e480db014434b80950886005c012801f005210fc72a86092aee16dc1ba87110dca1ab433e91dd192a455c2fd95990c4e477a028c05101b61b4a028c0db00da01447b380dd13da03dc1a18345135e0f344e640f780a2037451c806d012a1bcc23795592b861a749778a69144a14946fa40dd80da025437b92bd002e009400f8029087e1a6cabb83572ab1036e0368095087e036c95e86f701ba1a6c72a94f92ab20a6434540dd812a036c3ab861500a229a4530806d0dee0374aac868b0c46381206ec46f0d3a4bbca5a8df5042e241a06dc06d01ee17fc2fd811302fa06b406d824f20bd036e07b806d012a17ec089817d0bfe104434c85ed08de110c00b8025003e00a421f85b72aee1c441bf837506da1b9414185190436108c06d90791ebe03720d6c0f700da02542fd811302fa17fc208869908de110c21f8df9035a16dc38886e5050614648f384230437087410d8296835b01b407b81130bfe104402884430882299c4d781ad07e20f6463288e5139a08749558283052d06b603680f7022617ec8d2817d80da17b402880950e52110c22085c10b06176c9558a6314ce26bc4e686c307b23bc2089c39d21f903de3ae8094816f0374211907880db01440158017016e01b42e080f70bce39545308965149a17c47008703035903de03680b700a203dc2ed8a6112760cb44b2410f8c2a00ac15c898f22f60b448d440f780da02dc04a802b002e17ac13280f70d5e457c11c810f0eba0e748af823508de110c015843f24760ae48bc91a728360b2c28c89590226257a087c0b701ee01b42f58095088610fc3af923b12f903de05b801700560994036893301ee457c4648239234e305c36582bd22f20b2c4b492b7123903de05b801700560994087888f01ed043e05b806d1266005c0158265012a08e46df810f0dca1bbc8e0410f816e005c0158265047253d403685c10d0a025439486a712da25a448e8959080a0c9c95b886112964ea45049397112901b605b8095088610fc0be9593053201b40878dfd12f61abc2db86090e22305a0bec0b700a211bc221843f20ce29844b28a39021e517c9458a670a32282c2f981138a0e47a2087c051016e25940be83dc816f025422180b7010611a40408467017a043c089945f25161d74452841118de4772089c0b7017211a4041829922a601b2087c0b708ce11a4041809501ee24643b28e1d258a517ca2995c30dea038a05bc051022608cc12a80b714c2298c30f8627021e11948fc8f950c2e02c417c9017297e4932087c10f1f1e3b2c8f080b1009a185c80882f927f5043e51c8441087e4acc26e8aa1115d02de1198051022600ac00b869b1caa043c23285db05460d5405b8a2d04ce0e3c7468db1220a240c147438f802e26e21aacf8f05df02ec88f42a3821e176c2328e5500a2044c11982550886005c21f81ef0546349491d94c312323f1c395932727522b0481180b120210a8e0f7810f0bb602542328e550d3608cc0288113088610fc1aa809911860bbc15183790b7e1c5c30c42ef813202c434d809508de110c0158029087e0da41b685bf263a186498195610dca05e49bc82bf05de147491e42ef9caa1dbc17742a383de395415188c3086656b44c0820112550d560f78095003e35a471b80bf1f1e02b45168133120622b442187648547043c2ed84651caa1a6c11980991f1e02dcace410f9caa08cc0288113012a110c00b8025003e00a421f86092aee16e491d837506da0d5415180991f2a4b14087435586aa24fc3138f95017644921aac981086602ec71b828d1f290a8e72a843f0886182491d88c3002e00a400f80252aee0db42db80950e2a16e40f782a308662602151c1ef127e248449a8627065207d40ff8f95125623dc44880b11ae10956028843f1f1a3b2404c80bb223a095472a82a323a20a34313893e8547395421f8de11bc600ac00b84650bb6472c05b8a2d04ce240c8aa828f850e40cc49c4255887e298451c88e50c4e07d40ff820123a2243c45789ed08ca210a119c05108f2044e160843f23a63b4c0898f9710a610fc8e98e011bfe11bc401880b0f021df49cf937b08ee06048fb91e908ca146c481851c822710fc8e9804d01624064a77880b0efa1e4ca5993d322be0b948bc410f812a1d9410e843281ef0d0c04a87fd0ec902de1a1846f088228b434684a712061cd4943406d82fa47da028c0f700a2043c8fb80b700da02542328765136a28b48ef40f7816e025403690fd073a1d92072c4771f3102de03683430b2a025405b82552ab20dc46fe88850b0a03942fe40b780da0d0c34395c300a208cc2ca810f0c2a47dc8fe80b724ae03961cf85ea816f25a4302897280db0144119802b016e039407b811300da02640d891a721a642e48bc929512a1044e07b80b7012a095437b868b2ab23e2c10e94b481ef02dc089809900da095407281810886005c014843f0bf603dc8e88f95051e02040838689077e45dc66595ca851f02647ca843f08de11b43b88c7e81ef17ec04a80170052160c23480f7020e1d948a4821a81ef17ec2c18095088203dc3b2875d051e) (ReplayFast.packedGroup 6 0x21da00bc4c90226005c21f83431bc2333c6f98dbf095e043a015c4c90052014434b809508de4ef4acb86e501b63812014c0510d2e0254220843f097e53cc7e3401f80da13240898051012a11bc2218441004a10fc85480bd003e12fc7e3935f0e2a1d641b785b7111a1aec892867d0b8d007e21f806d0992009423790a9016602f4028830101c2044c34b80170882007c01488a3005619fc25384a30d7604040d9836906da245c37295770a7a03dc8f991290a9a059a089c051087e56c2015c06d01b6180c04284c900a21a5c04a846f088600ac220802501ba038485488a3017a02cc33f86e50d76565c1b6836b0752558418e876125560afc41b8c7913260cc449040dd810a014434b80950056005c21f85e30d5617ec13386e52b2e03748af915522b612bc071ca29146217bc51140dd812a014434b86ab0dca565c00b85e3010a17ec2648441005208e408780e3094e128c06e810103762b02087c9a5144608dc49840e3810a17ec21f80df206656dc8e940df946e132c50340dd810a132423784412682128a06dc08509920144015801706860da432686bb26ce178c13385fb1b7e37fc30f9598810b132402880950eaa57147e380850bba185406d837306ea38146f9898f121602ac18e40db80a202142ee84c90cf64d9c04a87551f8e5714acf875b0d2e11bc014899d12061bbc45180db131e224c485817f23ca433c8d1819511aa2fdc10c89d281b702540288755010a177430a84c91f8e571421f91eb23aa4b3c8f940858992025402887551f8e19ec34b80e10d76228c1b4890280db014404a808500da1d543ad80e513fa27c44f581390c1236ac4f686050b8647e2036c08500a21a5c04a806d0bc61ac435585dd0bf6379c8ef86e501ee478430f89f10eb20444ae28fc714ea55048ed406d80a20254237802b002e00a421f80e100da0ea43ac86091b56036c27484e50a32037c08380b7043a4cec2ff82e301ba1abc13491d323ee47f4145915e81b7014435d864701b501b6042805108de00944f880e3060242a48ee806d010656cc4f640e3810a27e40288697012a11bc2218441087e13a435684e50a32277c4f3876113c611ec28392ab0d2a12348e68def1bda479c4e0880d0dca1b0c3d293310b3216dc4f640e180a211bc01284ed010242a2042c41f01c20e1c1c883930712038c0428051012a178c2f486b10bf624e481891de810b01440428891124613b4180408580a2226404180850bca3d9445688b30bf6185c8fb862323f9038e028867b021e04e435d84ed11220e7c44d40e1883e014404a80e10eaa039409c86091b56038c6fc811d1c09038e070841f021e04e404a80512b3e1d5434b802b2ab22674377817d09d213940718083073e3d94ad382bf2abe2342071c051012a1d54237853b1b56182420f80e5087e171c6fd91d11bee47dc8fc91ef01c6187c089417d80a21a5c04a9559083e043c09c80e50cf6567c015801706022bb48cf82672b42234209cc09500a21a5c3588de72ab226744cc91de821f0394028959f012a00ac08785e90d62533c1e7919e821f025402880e50bfa1d543048dab021e47dc8fe811d8b8e263c0418f64821f014404a87551b561824072802b002e047413280831eca263c08791f912d225942e18962823b014404a87551b5603942fe959f00560af46a88293079e471c4b440e580a219ecacf8697012a568c3768f670bf2305c1e740e181c20d0c02886970d021b9404a843f01ca178c35885dd0bf6472c6f28de923be03dc8f0861f023a476c38995c4823b110421f8523097e044e1a180510d2e1a0437286bf14c2100c51485a30b4212c49b84111947a29142f78a3681cb0d0c02886970d021b9435f841f012a11bc2218441087e0c0427484e50a321d84acb9331255616dc089869501ca47446fb91f923ce47bc25884b3022228e44e385a30b421f82088c549224a02ec5b740e580a213a427281130d2a110c21f85b708de146408891eb23aa380c8f984b1096604742a491290176039208eca39138e167c2cc87e08223014427484e502261a54221843f0b6e11bc28c84ed023a166c2cb859d1bbe473c8e68139138e22a450183ff02222d8a09cc43f0a92447405d84772b750476237851914ce28e450589cd0a0e0f4c8d04113888610fc2db846f0a3228c44ff8a1f144a141c8e691e70b3647aa070c0510056005c21f81ad0272038403685ff05c6044c357826901063d948e991f71da6457c30b828b23f903860d6841f00a204742f2867d01c213a4276813c823b01b41608051087e17ec0898083010a1e7c7b2861708da02dc08e8181013205f208ec05108de139428c8a1f145228c44ff85070239044e2fd806d00a2044c2e38a2309ca47720d6c051012a00ac00b85e30bd21ac42fd826723be455cacc9033066224e209cc41f00a2025421f813900d211b427484ed0d5a04f20bec26f1f2d04f62218441012a1d849558051027a17fc1f095a30d5e469a09ec0b70052005c083846f0a32026499d8fa30c7902de0148017020e11bc28c80b6827312b402880dd0bf61794635823101c213a4276813d066222cc4d98139141d04f64489591124604f449740e1883e467c6978331218d0376036805101ba191cad180e123ba2bb42e340e180da037407b80510c8e568c00b8029087e13a42768107071a))) (q (ReplayFast.packedGroup 6 0x3cba319c11f15d118c638c94c28c130b9c2fe46078c02104c37c831d214e0db413145f5802621e22f8c0952aed17be24084be83ef4bf40fb81c9095a4e7493a459789ee00aa0d7c1af0b2d179682a90b30c7e456a28fc49f27ea147a2e9c41d0dcd171e793897f1e7d16fe27a82bc8b731a5422645a5877a07aa2d0c0c3052d167e7c493468b3b032c08345998f220bec9e645978e0a075ca6b811f28ba15022c8c563057d161e93b81cb236d15e6a06877a8aeb12cca9342a79d3215cc769423b844a00ec06183b517b60d343d887c10f9208ec19382a6852f014c14b4571830e072c93b83b52a8d05a60e583b5030e05a22a1c1bb00821dac75545278dee30a4ab1451faa1a143667b92d91f85142e11294ae89d7386c7d044e785f20fdc3b940cf819e353a261c6db23d90c7e18f8c84896713ec15e44b1834210949b444a984462f8a247c38306fa078c2a1417d9c3e05f2246c12b1f9911ee04383568473387c11c4473884a2632237c2d517a511562128d9a88870e0c1be81e31c3111063e38678887f0b8c1f0442380a64c22204d26505fe4b72203c2fd291d10163c793011785100e01a93ac88030ba42fe43ff884a52521f9d2c721a10fc618782b887df49dc0e583e3a89224121f0ce1f24d60af21eec1a1031239ca12cc35d0a05005e00b825887af005cab343cf802e501a1dfc01725ed0ef600b93b884eb005c13a4125802e04921cdc0172a610e5600b89e88727005c92f4115802e0452075c01701d50e4600b950e871f005c824438d802e115203bc01700ed093600b824c8713005c2474387802e4b821aec01729a50d5e00b880886ab005ca6842e3802e1fca168c017287d091e00b8246857b005c2394245802e0912016c01700590ab60c990a485472f0430042998cf23c647b490a482fb005c824817d254a17f432485a70ada08bc176429799fe4f9a149c2fb02d90a3e957851a84fb288451386ef092e146a0b6c3b503a250943c587ab0f8e09f40b6428389f2416213ec00b054d09be20c91510639095e6d782bc84ab358c156424f8da20f2211cc0172092021c404817d254a169c2fd93e32a16185211ac18d290d08ce20887572769086e38a8d3483ef13c49de41ad884e0cea0bec017011255a49f841678c96140a09ec6ed27c904e630983f2824306ac0b1411d81b225841e441138836184c18d411182222e345d28327176904460888b8b06522e52088c32506622eaa087d2e303f607dc0f98a9281ef022c280945081cb06eca5d808709ee038e00b80cb0082335c0bc934903d6558408b93b90242508c080939b06b9038630f947c81bf06cc27b80cb2982147206ed561207607aa06dc017287e1c8a05bc01710121c8a04ac01704ee09f40164085802e106c13a406d802e4dcc23940519e020a24752402b802e21ba014c95d057d009629b9372803f0ae494f9414802f005c3328051003e17b4ad1802b004a021409c86091b5600a45288a5d149a181431391f8805300ac0128085027236ac00f80170ae237e48fc861f016d009600b866500a2007c2f695a308de110401484e9094e128c0368735004901b600b866500a2007c2f695a3005200ac33786730dba294452e89ad0746230430a8633149900ae00b866500a2007c2f695a3012a11bc22087590eaa00a4a9284a709461cd4012866f0ce626b2014c0170052296433a8a168053005c33880dc804b005c52c86771375007e00b866500a21a5c04a801f004a036c3ac802909d213b4272802b2b2e1b941a1813c805700a400f802523e201b42fd4029812a014406d8759003e009400b86650d2e00a46f991f10dca17ec38885e30fbe468c8f991ef0c46431a014c0170cca00a40288697012a00acacb8de70dc903763378a0681b7036c00f8025002e199402880950ec257141d491f10d1e1aea06dc01f004a005c3328051012a11bc27484ed09ca14643b0853b23ca45248f884230bfe087414b402580a21a5c04a846f0eaa0094272853b1be655648f84025810a025402887552b8a476a00fc051012a009400f87550c3636aa00fc025002e1994028869701b617ec6ff801f26621b9206dc0170cca014434b8095087e178c69a871100da2134372402580a21a5c04a80db23fa3814aac80250bf5036e221843f004a036c04281390b6e037408985c723b9037606d8051012a02143aa8443087e04e42db898f004a1394233890b1eca106405585c7063a4af48fb40db804a005c0288095088610fc2fd91d3003e13a435891f70b6e166c53386711415007e21f91d30a46005c22084bf23be12bc00f8a30804b148c00b866500a211bc2208025087e178c47095a301b6095c03684bf21521aec05e80b32ac20c6463c88fd1312149c4c2406d80a2036c00b86652b4617fc2f180e1012a13a435990fd00d9036e02880950eb6039205bc01700a21a5c337867514e2283c274890280db02dc09e91490435007e3378a22802f01b42648113010a014404a801f0bc61aac2fd80290056005c06e80db23e2038c04281110992110426984cb115a217493080de81b7014400f806d010a178c2fd846f087e036c25791d30222134c2a2854d115a4734626911c81b70254028801f0d561a5c03685e3099200a401580170dca1afc2ee85c1010a1ca45148a31143e288c51285450bde159437085751022) (q (ReplayFast.packedGroup 6 0x242c41d497b9ada3d3a4bcc979234206448664979835247fa4bac93f1b9d1db60cc876c92e700d407d496d825625b24b8c2dd059245a24b6c13320ed2466212891892d346740d1907492cb06d427b8b530a3a1bd486094c092c727246f1495f830a3d2485e495d9ea63d24888495b9fd6401c0c38fda92af255c3f349599c8e0734722495789ee022c02281b3269216924aac54d15452546313833a9297061c4a5494d830e15344a5c80d14e519ce826867292930dfc2608064928f0ddc1ba8067070d24fe3b284110eb9111e313844692770db418e4939851215cca4e40cfa692033a356d4d50d591ed63b281390ec5115622a80370dd21ed241cc28d10724e7a2bcc28d0af23142223c573088d24d63c4938e926306645444013804e004a497c2b30c2d24ae8f7857322b5249e15992a905790f3e25083ce92470b748d14747851a5612031c06300550fb63948d151b0e291c35b88a483271d1c1f68ce0831f063c0c98f34831f062c7da818f1e992486638840d19a1247638f86cd057924660958a5a922710e41ff8cdc87eb4d2c1fa482990524112464cac5119114ae68a8bb90a56341a0b3c16705791cde68c873712261d3c39e8d2a92272d6439b490fa6d64a220c9d09503264102485c4f509e62f042fd48a385ce17fa3afcdd9214d0d561e2835525251ade392871f06d6191c35b431386265632334c2dd0cd108e60c4875e82fb08e40be46db8c46292a336c2e72a790146a6a8050890719b436d40138026120a39cc7450e711d1e3a388a290fb1a6443e4907874a5692482c4f928c5240e2be9316816f12ac05b48fd873a27da47bc5811ab123ce29090c291e33c845f746db826232f2324c7290db5156e0218d008a1314242ad43bd8c964d7a0f6c3bd03d90c8632486570dfd0c7e190831f180123a60e283d287c3021c1f048e5aa2a121a471c5f529fd238623b91cc91bf121433144838906049246cc4771f49049609284c691ab087428e48d1810e02340448f7b05f63c6a466d0430322063479b48938e56224a464cabf2146318a462c8c3202a448c0e590ce91871c3c7f581cd1fb523067e788ea917f3374636832b18411d4627c8bea8e971d143a5474d865a0cc462d47358e9a1cd45c0874f16cd1cd63a887348e9b2dd45b9874d16c922ee47990428e633454689873119b922ce47588d709b6221a457c24f0da225da456cb1b16820cc459b488f8bea05da1eac3d52355069e4478cb7194a0f6467641a59e96069479881a71f6522a6546934d16d11d2e3a5875119e10c964548b6716560c945a448a991520ca41938b2091532c741988b4687f751741fd9292914b55944528d170e9a3382452c7470e8a1cfc66f47398ea21ce467a48a38e5a1d1467143d39ace2d2c5aa83d31699226e5008a3f09b6229a44cc41d00d922568d58b3f058a3dea2e8c3e51956330a1f2c5d107ca0f6465a45d1992e0f4c65145cf8ba2173c6114893aaf2224618a8618911f326465883cd1999171667585c519d1223644388eb09aa236a0a6c045199e099c013822702020534a234889883a106430c4877a356222443b8fb6911306a40c890f490fb1a14961455f8abe239a1edc3db16862ccc59a48798d0a267a39bcd19251e344439b8cdc90ef06547a7468b8d1621dc2ea8b7890ef2e042e88b7a8e772a0458584db16290f567e88f37034e3eda03cc87700f21cec65383d51971137e7a89467251a137c39f8cf290ef107ca2c807890df0264590486b809654da149c2c50525219e1da8bec878b1b441e248618256012ca1c485f963e02645e5485da8ba0fec1e241db83b61c742a04837906e3002426c0410362026a423c41d2769210e0d186e89073421c3c14837984a1cc46134827889e207e3fa8cfa8853073c0ce8428902f0044a2848118e46058a140c18903961524140480d8f6a1ecc3d5924922190a0614087b314e5202601e86a28ffb11dc7c647f38aa604b40a847e1884a28523e9d35f0a811f0e8cf90cb076a45c23d8c67d0d750aee17c83b105751e9603182ec8d5b1ab471f479f926e19dc1e18d348edf1204281438f89ee0e3a214c54f08511d7e0e5954724ed1d6e14b828100064f8239ac74b16d11c4e1a4834306ee0da496b40d7806a035a00ac2e90ed60054aa7470f839e205a253c70f09e6129a36ec0530db914be414852e8e0b06446654703839e466c3c7417da80a05f2377c38f09ea4f8c2c085892ad51b9e92c836b27691b9609284c48843177457440d7850e50bc21080d70f190f8625983e081af035c03546e1802a1daa104c42b0aaa082236ec49d27cd1b6601b819727b65102369c42b0aaa33722ccc599285d1b2e9c0939e84d322dc94e82688d870dac18a46af926e1aba35fc48500591abea7885030c96163a356d4d5051238c2355c0cd0196140a353c08115d11a8e04580cb00591a062e594ee84eb185c3fa831482cf0d740b386fe8287050c13a868107091a862a487a8835b18ac0d640ef83ea07cc60040eb8456011404489a91e76099c07580ef01e613aa34ac045020e49ec275468b96562c9c2e78b2c87d70fac5f44681812a185a33fc36906ea0a748124269993a09a233bc37924a61fd2339d45d0ec519c616d951a8cdf03f413346698db24d62332c1c903961f9c869463d8346469a0d2cd95034a3fb231dce2d1386) (ReplayFast.packedGroup 6 0x19b450440738c4601cc80c86230c06270406f8a09a00e40046938fda93833f2c63c8e4f12e215e2039c1ef263206ec03989c120320b7480349c1a6320b940dd8155158505a605c8a0914923b9c8da93ab084a1e2c3c887ab0fa205a487281b5263250b48c28ce7243105a68da8c3502d2422c4e0918494933b448d293ab026610943c887d1144e43440da9319285a45dc67391f6944f10940e581871495282605c8a091d96467c9d5828d05fe188c21294aa941329240da9319285a180c63c8623144e3aec7698a091d552926524942d030206ec5138e751d7639840e58425025a292a524c2ff0c46289c73a8ebb14923b4a525d35d2921292616e81cb27d501c62a682068013002480b901101720a6c7fc862305122924a5d82c10586393c09980710ef61f4419d842514960ba47ff4a4b82ba0d9c6154a4983de05545588073826604b47214009817200248ae80731dce012c1439535006a4eac90c878b0f1a1f1c9688c7500d6461409582e92976422a039ca311da10026039800922ae0a241618ecb22e2012c01a93ab05d21e34a5d92d112da01aa004d1570012477a039c29b149629241448073058607bc755854307120e540aa8e611d9e13dc09681cf03ca2a62525ca49001201cc7694a499d3201ce09994d500e64eaa522c2ff050e4eac21282d51b8d1bae3aa86ea930f061c7be49838dca2ba244bc983130e134c44b4a4185fe183251ec1cf14790d06114930d0682099251bc29903de28dc05f4a3d83963d1a4e6c187139928de2348a3694730234015885527e128de5198f0e80130a2431182d900120004a8c4a33946611747c6400985120bfc31182d9001128ce6578f949463012c9d58133006a0a1c9ff47898f122162157c3b5055e0292513d3ab02665332039c0730f1921a65fc914329110a660ec82992241183eaaa8ecc853302ec7c881d98532076422d860e877f4ddc1df932e8c1f3d4c3078fea8c774ddc9978685252e1baa307d11f0172021c31d8041128e183c891849d2239183e27892ef0e164474278860f224d18ee05c8441a08e28a474641d98176076219bc4270c4a0cda0eccf0f053207647c9845b1f1a12747c741d9853211040db860309e241cc997849b0c7620ec22d86eb26be0dec0ec831b25f51bae513853c8c771bac31d8f8c8dd7116c14c463b89e2183c7cb4441817a11047898f051c5618ec78a93c10dd518ee31d86eb88b63c4231dc4f1025e00cc026938f0eea1dcc3bb880129c212b429e94e5041e3c1c9bb84890dd63c32220ce3708823e3c22d93ab14521e3479487e30c751106220886908b63e72434d3ab0f1a1f8c3c587c709e25384256802b29ca3e047b986791e851106278802b08b606bc9d58a290f163c9479184411e39127624e92648c1f187c17f805324ca183c3c687070fc621a429d49399f1a4f047c949358c4a4e5214cc29922420a6405d8f90853324e47a9957114623fc474a82991fe23a540259135126a413a518d5711ea628c4a5d8feb0582312c7464a319fd63a344ef9046853352ec9d595550f1645743e382e522320a648874939817624e47ca8f0f05fe188c05e81b71ad235ac71b8c4b27560a34aaa87911ec61f4419c8ca112fa28b67cd84271ef924e605e89391e2e3cc47d48e3f1453012c49ac935275524e67878f2713be38da1f6c54b0e120fb2414c54b10510026a8c8335001224e43e64a27a05e14ea512c4f125f614ec0ec8d9d26be294ca3247c5a2aa0b0c8b7431f863e1f12511c42b0b31288617c884918f1287e8b8919f149e432a50bc849221128565818b98941f0e248b84a0789ee281a49cc7bb1271282e0408a8e94132d74a5387ca940f06d428e4a03a3aa014c80d42419ff209048034a01906a069a161c289058527fe0f0830b25cd27f627b8e7e8f8b27f46224601a9d644420c6c18d1c79098e11482e70c021be413142c3844a0b0c3e249fd979e316a4efc28d13bd27e617f82fb233127de227853a93e327c4099812f20a127c6847812b227127b629a822093d7404c4f4d17323ca468414990cc93cf0ed462049e3a14a19e48884927811a249a49dc93b2825277e019926293af444416a910493ab00ac11482e520c6095a4e9d54d01bd06367168e351c5e06346cf49d1975e2124015841327ed27361da8255839655143c594450012001c12a42af8f161eac3e382af02c925664ac8e931cfa072c72943dd87ba3b0474881871cf50f7689e83dd1d15266e0c88e74831b266c717818d1c59272e38a86148d3344cc11a9112810b1a6404249c7a31e0ed487840ff81fe1292141c087096610041418394938306ec98c49bd85824be416949bb88720ffc56e43c7a6320f1c98249b983aa39d24dbc24f28a126d60e5944b28f126ce01a803320a91236099848c83af1a1494b417b83ae05ea4d7c70f266d26b644084c109fe05e20f6c88903d92566387895893534064a168ff8934b310c04c8b46933306842a489988813187c204494f8816103c4a7499d89fa4f5a4ccc1cf1a42541a4cbc2931e7d264e16d82c722d10a8e27982a292f725ec79b458ba846124c081414580ca22040a2455b8c8e195c2c5855a905320a4a12498f85b600dc0d18cbe835b32840d649898e0231ea4c2c8491303376465941a78ec21d949bc8301034d25fe227861488bf117c920497d8dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x499c3c8878d0fa21f8c4e1919d23ae0b6c19b48359d763b2476b82db084e18945d84829899207bc04e8299017a19c441a89790c06027437581ef011e183c51081b7126600c4933878d0fc6270c9418df91bfa47444be81d523f620a48684933836e180c04e86eb03de023c3078a211a7e3504768897d195e3b5c7648829137119c641a80bd03de02742648299011e183c375804f0c0637d48f28ecf1be606dc4be91f514424eac31287910fa219c48d14835817a07bc04e84c9053224cc4b488349303116c8e6496983de0274047860f0dd6180c510845b0a86499c3c5878d0f021f8c4e18969233a24ee16d939e8a8739847648ebb006e499416d8542906b180c04e86eb03de132414c808f0c1e02f45108979127620d40189283066a41f241aceab1cc23b4431188351d7525e67668a4523cd24ee264808d05ce4bcc5d78849045250c42098981063a23dc1c0836d04c616249c590a8926702f40278ecf145241ea471c2e7175e21241149431082624ea375c0bb0dd5231e16e8c4a8dd702f402786eb1f2e3b4c8f88a5327561e343f189c308b6474a375c4750dd50fb630183ec8dd707bc04e84c908f20a62027c0bb009d135623a8298835f023417183931279013e0f7809d149611dc46384d508b607bc04e804f0b0a292c17f80bd0c06132437593ab0062498c514883d0f1609fc3c08933131e0c642648993273e238c0d7863f20f1238e0c08129099225e425b84f127c6238ca1389950579263e17392f32a111bae7668ec91d760e2475581af1336332a26ac1ef013a292c23b88c703de027452582ff017a180c951804b27561e343f1847923d213c422d8a29107a474c83f8449071206dc25684d309aa0c6428e853b0dd63232463c1ef013a292c23b81ef013a292c46393ab00624a0c3c591e70f021f1c1c491a522ee4d6c78c90d1076205ea463ca5903de027452582ff017a180c7688ecd0c4632bc75d84f107123b2418c8eab106a398431f81b71336231ca28483585b600dc0d1898f0126109c3bf8ed707ee1bdc41a8e7494b307bc04e8a4b017a4a8c529c031250653f2489c1ef1225038e0d880e292ef06446aa47538a9e1d4a1b0cc1b06c124f617389768c6b13fc31a40138042004a328c93d0116062c784808703063d1c04481cf1e0d038e04580e281d7194407547538c4a1d4a11dc2c5047510fe046843e819f06ac0674a51a3ce32bc8e64a4da3ee32bc8e94a4b809e132451b80bd1ad635a471b93ab14521e2c79387c70c7e3cfc23a8f972a123dbc524c6791ef929160189282822b04540334a3189922ba408f8106942b0be44354a01948e1c7c3668518809f183c0278d530d0f3d4c307c04f0d0e11dc05e860e8d0f3d8c05e868693fb479c65789a588ba4732486cd0f1e42322a418cc1d21c6303a3f4d0590bf9183e30791588d0f555471b463389920d8431981028bcb11dc23c91e8893b42447778335825e20f20ecc04b24dd013e19a868703b2013c19a868703b211a474641d981aa132428281d90fd2116caaa803122aa12749e385e526b6452a3f4c0bd0fd23a640db80bd08b6350469f8ec92ac63b5c31282d705fe2ec42138eba8fd302f49514687899214140ec87e9224a1a1c882883110eb32bc421c45d22391fa6264850503b21a1c3f480bd10633b4416b82ff0512188c1618eab295a0e240158ecf09ee074473a47e9817a3a62271c1c90fce1c3a1b0c8570d52041219ac361066a3984aaa9054866b28a4264850503b20d8419a8e9909c61ba622d8ec889c749943c5878109c63aea346c6252aa10d862348335899214140ec8361066a457434695551ccd1a36346812f14111a3676182ff0346138c486877f1d6649240468389249a3be476d8d6d13fa514219ac361099214140ec83351cc21a1e018863da9aa498a19ac9df099214140ec8361066a18f475d82d709c61e1c3e882ff0c464bd231ece8705fe188c74b898f083e109c75386f714010cd64ef80370d0e11e417f862305120b5c19a87cd0c7a1ba2271c03909c51a1e23c8ea286c30d8405e9125099214140ec82ff0c460a24a9f82c3295a44241c4802b09ee23122a1c8430f150d8605e910482cb11e48934147853228dc04381ef02d202e40a381b509ee1a348ab81b50c060d8417f8165050e4eac504879102561f4483683cd884a0b54199416583de3afc2a18e62828f02e40b291572aaa051a0b2c165079a398c522906c879b0f340958a08879b0bfc75f8e791ada11ec7724165a16a415c74e81cb28f204ac06181830f161e3c3bb87ab26021fa40b28205079a45322a1c199069a10945a68687168905a614c8a37010e07bc05c8543036a13dc0b4868d81ca335c977887482d31a34518868d03de05540da83611cc205a475d468d9d3228a482a4687906210345f2454381721a1c51880b90d1a1a1c0a3c2ff29760b0473a8ebb039610940a38cad0a86187c76946879d3204cc343468d8d1a28c44d24a09806a012c1439400934b3aec4d2812d1383289c73a49a59cb20bfc16a84250396061c4d28147178e39742ab82e9282239b2346c9310d0f452c51390b286c30d84343868d14bd269621282ff0396289c6568133025a187c7344931826604b472d4169825a24c2039c1ef0396061c50a8a43134900260048169202205a480b81690172188c039942d036a) (ReplayFast.packedGroup 6 0x434a0fbc5f303ee47a22f9c70303ee04b426484a5113e02e40aa89810aa6066c2458a8f01322b9c55e832f0be652024c0cecd28f60b44866470383ee1c0c8f4800123e1248e66591928e0707dc4918703025a26448f285530336122c4c091a293230004a3a81992341248e05c889f83ee482a2bcc479113d07de26481f70af2264449184f10056021c769917928f612ec869821122bd248e0968ed323e200cca15457983ee2644264815508f615e23c4c099156d075e9bb81d7265d15e6096809d0af2079446286eb150206640c190bc8dd702644bc8923153515e627b802b0af2116c37591751d564f048b746eb8dd6066475d91a327824672375c12d0dd600cca3a91cf0f124f4a375cecf1b4e3b222bcc4f7005606d4096857922ea45dc2a6862715dd15e609682fb0dd606648d282c90c4e15e475d46eb952a189c3758ed0932307dc1e2489f9ee22e1c7bb41f7817207dc44f84f100563e5c7ba917908ba332c8e9489f83ee04b48f88f750a9a073c3d0845d23a507de05c84691322117444f84f100560b4c02981f728ee11e47b78a231f35264622e889f170e54424c0c4250dbe52024bcc54d039e2a7a4b2d1f31daa26cca154875800a3e623f0c55711491f6609681331c591f1671b8f2728f63cfa3d0d44b24e905a60e5901e809f13244f8812d1cd500160278169000a3a34234887522491ba6893911d14824492343c0b91d19110623b8f5282f3553442689d301720b44071c0cb03620104071858b14de218c0bc41b383660392108c1b5263225941df41b383764c6427880cb2982281a0b4c005099202740d98441011e08443d0812d0d0e14140b4942d017206d44e08eba8d0f013c00281b3088202e43438ecc8423110405c800508820844264809d00123b4c75d84090dd11e8605c8e60842311040d98005009e084405c812d0992129476981551d9a187c2458ae68e073b340008ece842306cc1084441809e180c04e82ff0f421f1409680bf0e060e2418c846908ba11048e8862301022b2a220c09d0992013c2208a370f421f140cb80bf0e0611a41c48caf25091f160d980051cc211a483e8caf08ba41d23d0c441000a3b3423489fc8883154c220812d000211dc0a88f9305a23cfa220c1b318e50006245819b025a50e4000812d0fb10b3676d8e9b05863ab20d9c1b3011e110400284c9013a0b3405c89791d990b360d982ff000a154c16680b91d76109409d82d11ce90b3605c8ebb13323b3a0d9c44105fe180c264809d132a28dc16681b310520c643f08a510e061e846579177199606748d247a189e24744311899105791c0e16687a1195e499438191ee8f4326543f0809d099228dc3d091ce8367260401e8995059a02742648a37009e27f43f081b313720e243e28caf22ba54748bb47c58f8a47423f0c45d13011e862a681cf2a0e1e3c98088250fc21e848ce42cd88d226020d9c09d0992265451b804f039e541c3c5878f0f0220940d982cd0f424552166d5070f1e20940e782cd0f4245ba0d9c9e322b245540d98f852165278e01c82d7012606143d090c9036647324dcc09d239e47948ad926500720b5c3c587810f8e024c63a818522ea06cc8674995932a26e423b8a32937311a44ca452f839e14bca8349b5811a51424cac00518f925e6a9c8168888300142208cbb0882001423a89790172187c17f8ecd1d7606ec5ae93190f96529c755497988ea1104047800512f225a605c8ecc88830014264844112d23b4c234845d149925a604e8479146d110623a8be683671f9c50280cb03660f041c480dc800b01a4027800508822654027800527561e2c3e389691ea6180c04e89b5285a06c44f18829221126d602780052aaa44124cac04f000a25a404e84c90532101e23a9126800b04cc4ca93ab14521e3c9808005149650b4175840714b241e40da906b144e40da203c133267212c4529906a800b4eac3c692d1286e00143c887d10f161f1c51482ff132a04cc4da8407137241fc30f8b5d20d526e617f89cd037652ec98c82c101be496c5228a2722d1101e4da93ab0f1a4b44a1b80050f1e4c043c887d10f161f1c51482ff132a04cc034804f0992154c99c84b1080e055483f861f15dd101e8d38a45080e06c44dc4a59909a06ec8d08a272199294e42690bc94974eac3c79301026628244b4897922b212c48a54a45a17a4edc86949cda3d24edc8d049b9a63245a24dac133141225a48af8979238126560348981809e0f1604e80be82f306c40658179078a28d24bcc4c9013a14140b4496980d2013c04e808f017d255e1678933939a39d2254c9570952281241ac08b09ee0af2304c5850c111baea3a91ee866f154c19b46878aa6132425281551cc204b468d460f89fe14045e085fc822b022c08a86a2866f06244da404f866e11dc375809d0c0619c430780bb009e1a1c41493ab1ede1e343f189c31f1a3df41628c4b08b63e52414c045175e21241148413063a09e4351866c8d0f0cdc0278545013a02ec2828603099251a4252868706320bfc64346878c1e1bac173809d017619c430188e3005e4a0c69d85fc809f02ec0278f928ce302ec05e8e368c1f07bc04e80bb0d0d0cde0f7809d09920a64047860f0dd6180c05e8671144220a419b8ecd24ce1e343f189c313010cde0f7809d011e183c37585850c06288422d93e3106a)) (q (ReplayFast.packedGroup 6 0x2841df84771f260684a3a84771c6e11744f143bf85a2022c15e84f7014247942a681cf1f22067405287b3265502969248767014a14c417c87070c31028603a84c9013a02840bc83be81bb28d444480dc877f563c1df40a1877e0b4405080012345028605082d10e050efe04582bd09ee4682105c28d124902861e2808b057a13dc16880b901ea19ac050800108ba11dc79440f5a3ca41e4597812d039e15343d089a480eb001403a80f5235e0f7a07ac0f500ea00141df820b11da109429d94bb05820e2404e831921aa31e4039458b813a0c642128e831d6e0bec039453b80ea0efc47680050a760664aa1453b80ea1a541df88ed084a0014027853b0b1641040e5935d28f1162e03a8695077e23b4002853b186a435229dc0051da9082e1df869501ea01d400284c9013a07940718863084a14ec0dd858b0266082c4ea90fa8b170014741894d1df914ee4318075077e162c00280e3013a079434a80f50992013c0aa86eb12f240f454043bf8d2a03d40438075000a132427b81b510f64cbc1df8911009e055447684250a762a340cc90808a771d5c0eb853a92230e2406f48ed800a46a243dc69501ea01d400284c9013a0394027815510c6109443d81992136082c735487b836a132454689a126c226b45038a931522213c2688a9690c7001403a91a88d2b02e407a420b826615340e7870d2892082a2c5c005234e44044a6922c80e300140388f348a7f00148d98f9887cb4a4443a43df800a47aa164c19b030643ca15ac4c9094a0814547418f831e06fc05f84c9094a282c102c48b23d5080e8508183220505460948203113d03d603a800523fa11e403a887480e3001403d812d1e9a01c47de40e38396073c87d407b832e060c7a64075899202740a880e300ea03d420184390e2a21eca5a894f261610cc1b6839d07521d7403d84b3182101ee9a8869500f60bdc46440f5906a1bd203ac151040a027426480e300d20ad403a82d10592021c259870107fe04cc1ef8557122603d429f43df82a2081404e84c901c601a415a807505a20b2404384b30e020ffc09991ab01ea154c8f640f599c22b6c5379363196a0f941ef80f516c914fe31491a6856b0ad405f420581c6132404e82d1040a100e21c89a114861c542a0853f0902544c30a420580ea02e4071815105a20ad41ff82c907ba08145b2809918b6244c76b83230c522f1c74042c9810e06ec1df42b5810e11ec2ba4075813a045404e80bf01c60544264809d007a0b2403a84390e2a020416881c3148614fc2a0811f0b1501d616480e302a2132420183ff00ea01ec17b886318be0ad46a8803d019611a460d86a9020d01d6264840305a2070c09b880f00ea11a41b0480f85a6203a03ac4c900ea047c04088a890c7020455d84dd18b5100e38a85752636020457889b08593038c264809d09e220d4234802b05a60bcc37a82c907fe100a37ac43914864bf2201c95306ad0b269ef92fd19a61bd4aba42b5838604dc59b42058aae154c77b411588ba02fa071c9232346109447682c9026601a40a884c9013a26dc8f8892b01c624444dc84030396061c406820481c7010406581b101c6026c015858b14de356c4318115056a28d2495c2c9124647c48d1842511da04cc0a884c9013a288c51489b908b601a44954a2988b62702511c04100d206c4071809b08b60b94495c29b02ba53544958a22936f248c8d1842511da0b24099806902a2132404e81bb297603940f289b723e224441728403039627560c38b0926862a02488d0cf22ea24448e749b7813a23b40a880e503ca06ec49191a3084a021c164813300d2132422d89b713aa0a6c0ae94d5144624ac8f84a2398064d0c55649b7a34626dc4e090d32666464a4e0d0cf23de45d4313911a92470b24099854d039e1c343c6878f25a21f8c98089c3041610949c1919d08b64692476c2c9076f01a41e242c9859202e476782c901723b4c0e7854d059202e40a8809d1d7611d44a58ecd01ca39d2164c2c9078a0bdc03d892308ba47c404e88ed23d220d40f283b69247482c17b807b013a20d40f29511076f15340e78b9e85930b2465d82c91da611741db91e923e223b605088ec876f11741db91a70b2e27044a691f0876f11748d382d305e60edc8f481a111da02844918fba876f054406f809d03ca469c21284c91382072c5cd808113422a6c5cf84c509a62e72164c151008a132404e83b701720b244dcc2e504524c6401581b104ad0b2607189b9059224ca4dcce711d623aa44a6c1cb129924ce4998eba81c7037c0d880e316d90ede1db83c48af311dc4f143b794461174905883508d215e48a9809d03ca189c23c8ca1147a26e42a691a31f3e10945d882f908bd01d6022802b0b1601d41db4a23a41620d4234809d03ca0a8417982c92452072c5d08b9f0c4e15347dc4403a166433c20190c8854f057458882a71da127f62b98b9093e355e47ad49e39f2602847c649d3a1da2e1c86d49c1a1f22e1c86f49b99f2a189c5dc4995897e046c72f499186920d0c5ab8108828300f40a08bfb2846267a4c0c10925622212147c4f1051d227e54f8bb303fa2c3a0fbc2c9188d05460a8907f2386227c23d81f6913f07dc0a88703a0f615340e780b91cc204cc386878f2602082c2f9c42520d507de0a894f720fd05460fb8553025a05442f9870305a2) (q (ReplayFast.packedGroup 6 0x70c03b804f08d2015a03bc0810872054202bc45d099200f44c88e1f00ee072c45e82bd29e2505c38887170a061aac23f92b102121a9c02b83910bf501de79f847713a5016e03a80010992027402d825106ae11a435a89dd0dea0ffc44e89e509ba27ca02dc46900ea027400081e508ba016c0e58077014210e41ff8901057901de03a8001009e01ec04e81e508ba016c01e84c90dee4f8c0b3867701024de403b8759264e10cc518836d0a2653e404bc02b04e901de04086f70bfe072c0c0803d1c3e1d944458301057a01dc289890b020e2b1c17680c1057e1da417c8d09239d01ee264804f007a000404e81e508ba265403d81cb012e2c3c58684d301022a0204bc187030a3df203dc00108ba016e8678b872191013e000805b012e013c00280712102001410287f311f23bd2038c00521a9013e02d800521020014000805b00f6025c0388075031e0e241a784c902aa013c15a809d0592122447c434f9d8e3adc162858a85930c6424a843907fe31e456442b5813a0c6485d90c505f6080e1628788831f000402d8097000a013c2648155013a07944bc8efd21f6426c61a91a2812f02e403dc001037a01c602d8001000a132403880b902aa01ec04b82c9210101ee002805b00ea01c400080b9009e13240aa809d01ba01ec0f280e31502080c2ab8a9e812f025c8404071899201d402d800100e201ec002809d210204b40c74097825a0ad203dc4f101ba18ea038c00100b601d4002809d03ca038c04b84c901ba00140718071240201ec2ab8b0e80f701ec3eb4097899228bc2528b0b040a420202dc05b010e0af4000809709e20704264807500b6021c15e809709e212942598001013a02e40aa834f099e15e484e8087143612cc15e84f10992027423186192af2185448a85ab08020c541bd935f15d115e626484cf01720554a168087143612cc15e8e1f0bf6160c82c941908060ffc1b488190d72368423184de899f1c544e584030bba1d8a1a7c4c907c20d3a1eec6832a050d3e05c942d053613240aa8087057a13c420183ff069e0f745bf8133051a2a9a1f0c0b90e2a100c236861502ce1d8c2d786f30d760da41f0409780ea016c00080970843070407ac0870e760af204bc4c900b601d42bc80b902aa021c15e809d012e129407a949b08b617742f78ae881eb132404e807500b615e405c8155012e129400081e5010e0af421080f52ae6140c240864315022c342678b0a8c87000404e88c481eb027403a805b0af2132405c8155012e03d4210c0012479025e04382bd099213cc06e949b08b612fc04b85110841025e05c80870bfe17ec04b86508af3000432181c10992190c252809d0002079403a805b010e0af4a1680b90d5e055414d85fb247a13242bc884f02a1190e03a805b010e0af4321873b8a2a02642ff4643899201d402d80b902aa021c06e86b50c8614ec23646438992037404382bd285a526c2fd85670c86163a1a7c29b099205545468b21025a0d3c49844638a662ba20a8c10f15020544584405b813a4b2402d43bf87a646aa041c43f0629016e04e80bf00ea0274264800100b6094435a83bf145e06fc231843901061cd434590ff244a1fcc84f44638992129422e80811a6a2ba429988c105790946964871502ce1bcc05f871508ba505c201865d0ec61aec1b789170fa5059e30a85fb0ec21d742ed83a90f61016e1df84c9094a000402d825108c611a40aa84391b0a059a381c2590579118e03a84c9077e027400081e5145e06fc35a846308ba020404186950af31cec3458d1c88c7027400081e5145e06fc264815508c5094603a85fb04a211a42bc425180ea17ec2ff84c9077e016c04e84a50d6a1db405f825d0496117404082511305016e04e805b017d118e231873a8dd716142fc941901b115e6264815500020efc51781bf01eb027400081e5099212942f188c50e75016e07a809d000207941df84c9094a28bc0df807500b615e438186a78dda53c4281848108ba505c9e886a68af3027400081e5145e06fc264815508c61cec5408b0b109e136444f44638396073c51e847721d9016e04e8001077e01d42ff85fb0eda097445185810496094402d80be84a3027400081e5145e06fc375405b857a117469a86770e22140c242802d04a2016c40a40f5877e118c2bc80f48edb027400081e5077e28bc0df86af0e070af4375c8c511791a5669a867727690efe1df83c48cd7387c15e89471ade526a328ce1f057a251c42a453b857a526c2888fa6894f2e0c44943bf80ea0004264809d077e11a41ab89dd037a1bd499780dd03ae1b041ff888d13ca07fc44e43bf80ea0004264809d03ca06f422e80dd08720ffc1df82bd08d2028626484f3097e13d435a80a10bf6144435340a1814234d206ed3e30dee03721dfc8d30ca2240206ec51d094e1482050c3c329360de4929400181ba01d4264809d02f2037405083bf00020f7e27e83948003001400083de877f022c1c9800501420efc06e8075009e00140da942d12c90efe05c80dd8142001441a83e4800347cc0009080814b022c15e850105a2032caa681b110ba0372050c3bf014201d404582bd09ee387c16884c9013a05e425280a5034202e40aa853b20f637cc096848b151e02643078abd05aa456a29dc1a128ea000473040a5a3ca15340e780a50f661db483c43bf85a2) (ReplayFast.packedGroup 6 0x46aa248ce1f09920af49fc949b09e614441bb8d3d0bba0cf21f2c09d03aa20d426480010cda0f8437884a7017a11b435a946b07ca46ac21e848f88fa11fc84190d7248647d223fc8d112f63efa23eceb91d0a0a4c77f443d9c3e132421e93ee87cb132435a846d07ca1f6c21ecd3d0a750f8628e85fb07c21482203d4270f390f9670f86b507ca1f6c48582bc87cb387c23686b528d61f6c9f743e189e625ba1e2c00103aa02f441a8e1f0992027406e93e30dee5044031821d0432059c17687650e221c5c2c2858904a61aec236836906da242c5e083152962514423e889705f645a40d38329064e24a202bd1a31d76015c8ce431fa1ae45f418f91aa83ab07541e0c0bb00010e461da83010fd619a219ac24f05790c7e36f83b518aa02645af430185f60fda147c71525ca27c498e4205851a53620eac1d50602313c03883011da637fc0ea8001063e1324278802b05a645e417d84bb22be0a3c1c8845b0afe474c5128ccb066a060483f820526ed0e4602591f728ee547a147c33725fa083c14743378e2a063a18fc1d5063e0cdc1a7c47923e10cde2f2847923a653a436e880b21a61e4c2cb93d322f10c7e0ea85e503aa000405e845b06023b4c8f891f7051a00c443580fb05f607448bc859721a50c0623c81d59f2e07541808f8d09920c7c7c894c50c623e6c31485510dae344c37d867b0d0a192c6888cfd09b613345778aa11a0d0c7e7cb81d506023e3404e944d09e200ac7b782d3298a3e6c3148a2d0b310c069058f931f1a53a44058793060211a471b89390f5e171c99b43018002132405e846c83ab3e5c9028f97000202f471b845b1f2a0a34313830103aa13c40158f6f05a65612180cf951f2e3d8c0ae82c98536111a0eac001017a38dc22d8f95051a3e4c1648f271f2e189c6b581d51e7e1ebc0e8878b0f2203ec3d587d100064ae443f8f7d19420f4419d42c9825e00cc7f4886b03a20bec79f85971edd091e1e09328840b126c43e932e82831f741924071817a0002027c6270ae652cc4228e108003013c0008247011a36cc6d89121040a00ac03882e9080217fc1ae8141224a0a0c22d90592246447427f85450e1e4e620a0c00102823a34123804f2242081403882c9220a00d4143840105d217fc34185c1142a007a164c02b26ae4c644dc83b102e2411c85288ab28523bb215ac4072241091e0008071010e442410282bd02823a341239125175a12ec88242479d1a0bec6d88db3051a12ec88282eb285a2e5c30781810ea242948919549000621aa102c001224e013c90a4141817201c6038800108810446045860f057901c602780012241013e00280012252013c23d807081430104050820508d901c60a0804f0002027489191250222039422d80712149044608880010282449489190472782116c88e4141809e0004264809d0b8204440348141037652ec07282c1048e028423642478096027414688c5224e189c07d8c3d006a0bec8829319221105060888001028205a604e88c52906411a0a0c597208e4424019828d0921044602780010d0d013e00280012252013c1e2407b92ba4e7a03ac1290912136444d40718dba447202bc12f2041013e234804f106a0004264809d00e20d5c12886b5224a015c89540718002429489180010dba210a02bc69f0c5629aa027c00102ca3d4c000c057000204440278071000a3b548f58133066d013e088807b009e000403a84c9013a13c40a0804103761c4c247870a8283000402b8111000a43547cc81691da9044605c8057000a0f940028057000201ec1c48f9912be45ec665845d23a901ee0008057000a46a486a894d23e5015e03a814100ae013c00084c9013a091c2fe85fb056a13c427c84fb00f610045cb8099252a100c164845b099e0ffc9e1904b0dfe041433d8a6f1ab61e8c550807f062a335421e81110aae2b3a088c327064a04446418c850a123202164c4c908060a6c1f083ff2786412c35a8c07177e515c2a981a115a50ad602b809d057a021c05f424780ea050402b8e1f009e0004264809d00f6021c02082bd0966286c201824708b623d482c4247810e12cc15e8357099211b412389150d6a17fc3f082eb01324dfc87188f2848f387c38a8615048e1d82126c53312fd091e23883dd08a601141c38750840f27dc30a418f8c2a113c56a414180ea01ec04382bd009e010402b8001099202740a0846d175a0814103818f0bf9081e04e807500ae01ec0278041028213242368205010e0af400085e70bb6178c30a86cd0a0611fc2408c0d10b62ba46ad934304ea0ba43b58181040e468c2128cd5065a316462b84cb18b5081e2a69475040e2e1c73b4205810e251c15e8e1f10aa17ec9f186f90cd5050603a807b010e0af4027804100ae0004264809d014205042fe8b97031f17ec04c86c90a061aac23f8980828302742648075009e015c03d80a108b6021c15e80410002079435782eb137205142ff82750d92114c28186ab049a091c23f810714de4d0c18a8111063e072c0e7855321d9028604382bd0082387c0dd84f31c461c4c4a482750b5e4fbc1e7852080f70f1402bc0b908d2015a02dc92913de0cb44a94057813a132403a800100ae094402d804f007a1ad409b81c308ba020420183ff0c6622a46ce811f028101de46b88db099a23aa02bc07500b6027400081e5026e)))) (q (q (ReplayFast.packedGroup 6 0x28c02b85e30d2217ea02bc1d50002028c22d80bd0992012428284a5031a015c2fe8119008e0bb404681750c2e11442f5417583aa015c2fe85fb00020464176802b0de6027426480490a0a1294051845b027202f470f83ea8233027400081d50992012428284a50146116c09c80570bf608cc2fe871105ce19cc08c947302364f140e282208233028c00081d5013a13240248505094a02f422d818d00ae17f417382750bc215fc2fd86f302721c4470f8ae91a7a51bc33185f507d6121a02bc4c90092141425281d5000202f4051845b031a027409c8e1f0b0a160c2be85db008e05d4119827500560f140e293790dd6046402b906a831b13241bf936b098a2ba209cc4c90ec6087c4498ae90bde00aa051c00103aa02f470f84c9013a11b405185fd0bf61bb437981390eaa0f9435d86190c2a0234173802b06d20ac42d78453008e1afc331413983aa028c2fd86f30dda000405e84c908da012428284a51c3e02740b881a505360f8401581390c2e50ec5bb82f9078a45742818481181a0a1c23b818c8273132423685af0271069626484a5017a11b40b885fb0de61bb42fe8e1f28d60b9c09c861704ea0db4113827100ca25241af82670902205a09cc233099211b425285b5089e04e457482191a7a4a243318635028105c630a8763089e087c57440a38002075405e84c908da012428284a5013a15bc09a871101461d5433e93670d7617fc1b4836d02e211dc7b18f950a0a51a426482891f26151441841719c3e51ac12582e704ba2f0413682750042006422788e48147027426481d5000202f409a846d0092141425283d90bfe1bcc23f804705360f741f0802b0146247c357945702e212140d481a505123d8a242cb2916dd11fe2ff8e1f007e19fca848111038a1f7423f861704ea0db4113941e88ff08cc2da844f02722ba4944832487b31c4426485f90eca085c10f821d15d22204227861714aa05dc3ee88b30ede0af209ace1f02ce18542fc83dd007e19fca8483e511261d8a07bc15915d1012609a804908b6000405e80f7239a014c5c987731f224564a59905a8093012407b813503aa132435a80710536479c5df91ed0d3e18ac61b416f838a022c15e816f0059012607b84c9026a12940ea8e1f000202f4023804908b605d437686f30d220f642fe82ed239a023401594c307d6185c2f5827108a30ac403f898287d708cc2f085a702720f140e2814087b3075470f809d0bf215f42ed86150c2e08cc17c83d900564bcc1e287e9038a4de424086eb10b63e0c41e8ec087b31324633827526d623220bac45b099217fc2fd85db0bc6185c3b2821f05da2ba404682b10dc9012607b800103aa02f402384c9026a129470f809d0536479c5df846d00921bb437983e10056028c2fe81750eaa1aec30c861506d20ac42d7844f08a6198c24288e482eb30342278b76814700ac04685f907ba163c357891f0c2a05d49e8950508a23032024c1350002075405e80f7099211b45df829b094a17fc2fd816705820bb4a0c802b0d5e13fc1ec867d0eb2163c35d85af06de185c26082f905660a1402491a101461e2c3c887810fa20ccc1f581811f22208c04943eb87a629f41f543d9899230343b28881089e14d410e892f02ed03de09a81d500e203dc22d85850bfa0b9c8e6917305f64f4c3c687e329d212747d8410da7a2186a07bc135013a00040ea810d00e213241ec86b523ce3994252846d129203dc2fe82e704ea113c23f8e6509221f7434588b725120cf2248c08b06ba412c42e8ae92512084c44740f79c3e027448a865b06ba03dc3639509038a1f744498a1923d911fe10c8ae888fb1c8c31c861887b308c42ff85fb114616142c4858104ba096c125825324fe0fa41ec443d92d60d140bb43d987b211b21f4c08b038a0fec3ee88ef11ce233c47588cb0abe1cfc9e543d9857a09b428086d10d9a07143ee889309be0efa086c4c9094a02f4086857f07d216142fe85fb05ce1bcc34883d9087a0af21ecce1f078a071470f84c9078a1f74281848115d24dac10f82750f6a1784192410d817a13242528e1f08da51ac086898f0de61bb405e84c907ca0f64a28843d811607143ee88c087b3387c1e281c507b10f9637987550d761864abc86c287b3387c1e287dd0a0612040328ae904ea087c94487b506490f16264896b09fe0ddc69e833c821b51ac26484a50bfe17ec45181670b12097412d824b28ba1c44136808b038a1f7447788cf1196235c1ec810d20dd09b670f82bd028a09d4229802d070e237a09ac1d50002027405e83c5026a011c136845b07ca1be4378866b011a0bb42fe85db103d0f962ff85fb05da0234328426d899202f423686b504da1be41f0808d005610f42d7949a87c30bb42fe83dd0b1e09d432e894884db132435a80bd08da17fc1f082ed043200aca4d85131f4d04d6264800103aa02f441a809d0cda0f9410c813508b616142fd86f10a2e1454248926d0022101c57484c506f60dfc1e18890826b075400083e5043202f4264846d0d6a04d43788517104e2ba209ac1d509921ad400080bd08da0f9410e8181106a19b41fd85ff0bf60b0412d848f04da46ac23e847f026a465c41c9082891f17fc2fd825d1c3e0af4485949b08a60e1a1f2c1d5106a1324000866d017a02741f086f1094e0f942c284910022008c20387db091e) (q (ReplayFast.packedGroup 6 0x52410994931fa601fc3578811010501fe15e949b08a617ec2b385b50bfe387c022858905ce4c8c351826d07f60e1438d807e831f1d94218821d043e524cac18105057a0636344849282eb17ec05e846d036e3d5c28e84a108e205d4a4d848f2a0505d60db851d09ea11c42fd85ff00c60bb40228581049609b2023c72b1c3e028c49b90e3170655e430a8567008d05be342849282b30bb4732808d04b200aa051c0450b12097c12d85ff122a2bc4a04835c8107387c30c86150b5e0f742c785ff0c9a158c176407f8bfe137c02bc25b235621dc1e9404789d6375c082402983aa0004264809d005202f402380490bba178c4e585fb24b219ec1b4836d04ea50ec21f40498d6a11b438a81670c2a1bcc1f285af0d760da421f404783aa000401482d1000a132404e8049008e015c0e2821d041e08642e085230bda07bc282835707124e443ed889500fe17ec28b889b0aba20bc428862d11621364506407f8b0a0eec17688c880af0274264800103aa00a4024804708b6015c3958217043e01fc2528ae9010616b4a7c85fb086a399498f408385a2185423182bd0fba22ca03fc1d72721015e04e84c9000207540148049008e0b4404187dd099200040ea8029013a01240238083094a015c05e82d10e6a028c38c815926d605bc2f0807f127a09d20b7ce270649028e04e84c9000207540148049008e116c04bd4c323ad020e16884c906ae075c3ed93912356084c466888c80af02f426485830afa176c30a86170fea015c25281591a7a4dac04140578bb618541ab80b7265e1f6c37591aa808f116c05e8e1f0e2a334c4e581671126169c379898f005610fc02388f4809300a41688097038a132404b84a5000200a405e846d00ae0b44024821f08c61f7445994508093028c2648097094a00a400080bd08da015c02482d102b2243c3ee87350d1647ea0acc4c9044249f457440a38992025c25280290002075405e846d00ae1c6404e80491c3e028c10c821d08c62ba4a2889b5097a113c3ed861704ea47ec1ba8271178224b4a6a94b88147132404b84a5005200040ea80bd08da015c38c809d00920b4470f80a3043e118c5749451136a12f422788b31136185c13a88bb206a0dd42a8892d17822efa051c4c9012e00a400080bd08da015c38c8049122a132404b84a50002075401480bd08da012416885ff26fe028c5918119117605062a888a482332ce41988ad08147025c0008029017a1324236804905a21f7439a91ec812f00a400081d5017a132423680570e32387c04e83570712008404b85fd0bf60bb437c946b0146083c28b9391120a113c331837504e9028e264800107120d5c02b871d013a012416881d72722019410b8213062a1f6c44688972356234417d898a812f132400081d500520e241ab80bd08da012404b8219041e08749c887db07762254a3285f91191025e01483570992000416881d72722084c25b888c80af132430a818f089e129457482130a81012626483370e2a12940b8402983aa132404e80490a0a015c01480a30232025c37385fa812f116c2c188b90d720db404b41198c3218542ec85fb24b219ec1b5863706ba1bfa07bc5dd0bc618543fa952f0bf5028e02b80a30e4600040ea80290992116c0248505094a027407b84c904322ba49e281c481ef132422d8505094a03dc5c1872b0cb201b425f808b0fba01da07bc0bd0992116c252818d012e53e42fd93b5108e05ba04bd49b012d028e0ea84c900ae012428284a5014617ec73280f70e56098207bc02900ae116c02494c30e6e2362051c0290bb61852014c057009214140ea84c90d6a00a405185fb01ee4ed41bc87f5064216ea07bc1d50092141402b84c90d6a00a405185fb0642505a051c79f1a6a19dc34a8231114601b42ff825b04a60fa2014c1d500ae132435a80490a0a129400080bd014600a42fd93b506f60dac0ac8e65067900a6051800103aa02f402b84c90d6a012428284a51c3e00a42ff86c7276a1a0c1bd837306d61fd494e81590b5e0f74331803f209606a2014c0a30002075405e805709921ad40248505094a4dfc08c8029038a022c15e806d09fe03da08cc5f917061caca95893700da08544da823107d100a639186b5023224dc17683c30056107420d80290d5d04662fc8e1f046251ac2c4825b05ce0fa415e806d06e6106c4b581408147012428281d50002186430a81750bfa097405180bd008e0bb415881188147028c02b80490a0a075473281750bfa55e430c8001017a132435a84a5013a089a12ec057014601242828e6503aa186426486b5094a09742068261886a0dbc1d3833c84bb015c05180490a0a39940ea81750bfa1854abc8619000202f426486b5094a027412e804705da0234158838d05361cdc60683d529aa1a2c781425d8992089e173831501ef0dec1b584c101ed05d605181d50c2a55e430c8001017a01242828e1f013a17e41ee803f0cfe0444a8481c5112605d20d4c26124da06962408ae882eb13247ad831502df0dec1b5903e8147075430a85af0c32000405e805709921ad40248505094a02742ff85fb0146011c1769419011a0c3415982b1071a04640b78435074e2ba20b7c4df07aa0efa08cc45302dd028e2fd85ff2af2186470f82310b12096c12982e707d215844498315057a137c1b9896b07aa23a48d5405783aa) (ReplayFast.packedGroup 6 0x373200bc00103aa00340148e1f0992027400b808d0046116c481801900b602143ed80670106523404584c900ea086408d887700ed020e0db86f90de24e144f0406786e6384c9da94c280b70754006801700af02342ff85fb0b0a0bb200cc1d50002003400b80231206006422d84710116004404680210052387c264809d00ae1bdc37686f307f602143b1871700b610b45ab808300ce086410780ff024e4ab42fc826b05d9016e23880110042132402d821900eb226c03a8a1109ba228203ac07509ae22d202dd32300b6198a042c2331125020e16085fd0b0a4e4a033c08b011a019c4f48545215a23ac26888da80cf022c46e89c5143a279485684af07a2467202dc10302364ff202bc5ff0bf61d9446a818e808f1cdc04b40178002075400680bd057a132422d804700ae016c0b785ef15d20864014835d0d56084ca4d85db0bfa027409f85ad00ce005c041817702b1020e1cc87230c31016e0ea800109920af4006845b0bde011c02b816f15d2087c0148149027e08641ae86ab1c3e027409c86f30e2e016c2818661265216b49388617010a158c138804501f23034176811d234627a42a2874d117d016e10982191c3e044421e92711205015e0ea84c9057a116c2f78e1f00021bdc288949b15d2169c10f93ef06e64ed439b94c31c25011e26481d5057a003401480010bfe17ec2c285db29361e940c7400d8052075400084c9013a003405e846d008e11c410387190e2a015c02d93c3036e019623882070032126c0329583068623f443e82210a720a12032c471040e12ac38a80230022023410f821301fa1f6c9c891ab089e036430b82750bf20bb4138826680b7015c26480bd08da11c410387150e320044010925500b60864825810680b711c492a817280af132405e84710bfe17ec02b868900b606dc107899f0a79016e2fd8689017a11b41038715265e438c4cf8b310145015e2388011011a008492a80570432527c176405780220084081821f0319011e26480bd08da387c15e8357008e05bc02d8219049a076c032932925124c8c02281db00ad011e50d84c9017a11b41ab82bd0bf6011c10c8da900b7118c4bf8ae8808f13242ff83570bf6063c15e8e1f008e438c05e937f00b60514082872b0429016e26480bd08da387c09f814901061c7494d805780ca303469c9328808f01149918750801b00a400084c9008e015c02d8171001a05d410c948d021105d6006817100ae011c0008029099252340b9c08b00220084081821f0fb621dc460400d80b6011c0b8808d00ae132400080bd08da00a404e800d043208743b18717021221e40328315112e05b417d84771edd05b604e89428213022c008808d004207542fe82c10992000405e846d15d2226c083844f073e185c5bb82f9021215148f74109a1de46348df816d243d00360ea84c9000202f4236805b0bfa05c4046804705da51ac37986ed001a022c011801100ae00a470f809d2646198c084887900ca05ccac1888d073e42b461981750a8a27aa0bac5cf147505ce944866e8213022c01180110032008408488e5073e113c5bb8c33118105c60ea805b0bfa015c02384c9000202f42368029013a0af40b8949b089e05bc574821909920754014804700ae016c2fe835d057a1aac04e800102e202f4236949b08a6005c22785b51c3e2ba410986ff02b20bb4326824702ed005e0228017291a04220b8c35d057a132405e846d0de601fc1f0849302e206ac10c81a50e0505c6379835d057a1aac70f84c902e21c5c3ab8145027e05244428fd302e61c0c9bc86610b2105ce27f89490221051626489ed15d1044610993290cbe10f203fc2bd1c3e0114a3582e704da0d1c12492732111016e02b804703aa132400080bd08da00a404e85f90d06016c03f808d028a04441f04145811a132410c821d291a23243ed88948223022c26480a3043e1f6c732948d10ee48c403b407f86ba245202dc0470d0607542fc80570992000405e846d0052387c04e81350e2e01fc046801101160f8433f805b10f2019418a9329112e0bec7b7847713d5016e023868303aa02742648001017a11b4014805700fe02341f085810dda387c2fc80110cfe198c23881350eae4ff4227861704ea09c4496805b06620cac4b3407f899202f409a87570e2e1bb434185f908da387c15e807f0d5e0f741f081ab0c2e0c24979891f265205cc110407f857a1a0c2fc80bd1c3e13240228581028a19fc088866326524e340d24057808e07542648001017a11b40148e1f013a06dc37b86f90de2015c2fe807f011a278425382ed09361f6ca358e090cc501fe37886f90dee02f470f84c9057a14ec2798511293605244a492310b5e0a743318c0d262634e202bc6f10df21bdc05e846d1c3e17e402b802b057a49541f08011093619fc5e0405789e6526c2b383dd0cc6011433f404783aa132400080bd08da00a404e85ff0bf605d40c780470356086410e8057011a1f6c17683fb23da46ac12d85d10a8a47d202bc4c9057a526c35794f1089e01142c4824b05ce2ba4578826c808f13242ff85fb02ea063c02b821f008d015e26485ff0bf605d40c780bd00fe023404587db031a2bc4871847d00ad0636008802126fe24b4084825b177e23fc08c407f899205d42fd82bd031a17fc2fd84c902ea0af405e846d031e526c2278ae9027e))) (q (ReplayFast.packedGroup 6 0x11940108019239e082c8f740678032432410590d0804300647938f8d1f2a00cc04b400d80320274006808f0062008483d90470e1a073c23b878d20f24b443f1883508ca11640f2905d20fa41d40de925d10a6172c5894021801a020c6a9801927da00c4a65400d80320034010907b208e3c9c38681cf0f1a1e3c968930100ce41e42a48bc320d5019e232845901ea41f483a942d051a26cc92e40218032003470f808300ce021c15e80fd2246448401080d788b24472010cdb1009601a4a0e90a509fe14040109105050e035c88482e908021fa4a0c911113ae0a6c6de40fd8032003404382bd1c3e03f443080ff08b2473a07fcdf3025600cc0258587219e00848ad828701ae01ac8ba91a30eea10041a682d50f7654a207ec03329964792041c019006620d4232845901fa020a00cc00101fe0064168845908ce3b247308e7517261dfc0818e8d017638dc01b935b1d75040e00c846708b23b241688e750b0e398200cc001003203fe76580bd000202e47c7862f0002447c83b88352196161c22e91ca803300642338e608033006407f846720b503fe41a845908ce39d40c58ec90b423b3a00cc6710032119c038c4591d91006600c805308ce530c7678e8d1d9a1c1ca2081cf0a922f8200cc00d106a01c42338e751d9e006474640dd800202740068835060607940348155076e03d406e843901fe04ac1ff8a9c81ff000434c90a481fb532c5be947b0d4a4372038c459106a119c73b8e391db23a3c061818301ea342400a92a680430bac307400d8002003401091df00e2028c7cb800123be2e4c3b9846526f647da051c45923a501c6010907f0002477c00680bb224e11648e986a516f9008603894f700e2008423d91c280e311e40008071014603e605d8f8e814701c405d800d0042482c278846500563e5416f8f6f00ff189c3a34071801a00cc010804b00d20004038911f02aa25b403f91dd051a01ac3b99249288a0b44865407f8002447c03f91e30c5226ea03fc00108b653148e54071801a008403f846508b211ec90a8033009604ac03880a301ee43248e6828d03964eec923806a81ef04ac5be947b298a1de486690d72602066c79e40a3a3ce0fcc8e84071aada13f4038407f804200347a9920b00eb13c422c8f8d00e32d843b98b7c804301c4a7b80bb00e241ec03a907d001a012c034809d208e073c146862703ee41848e1883503ca01fc021802080ff41f482a829b02ba27f2038c07100fe02eca88407f88f201c405d807f2415025e352935280ff01c400680bb106a3cfc11a8f7c80e30034019800100e2003403a8033009601fc89191ef02560a34035877308b22e4c8e7407f801a025c019807e812f003403a8033106a532c041c169224901fea65921480eb000403a846520ed01d6000807508ca01de05d918280eb0034019800108ca01c688f94cb23b5019e7c98f5310c23e42014c12b039e1c34a248f38801b00a476991bb00523b4c8e480291cc2003476488351cea161c02dc0bb1d1900a6000802908ce477a02bc0bd2ae100a623c800108ce5722010c2e526224d5c64d855b279100660618183052d0036006845d2545005e00094a4801b003400084591d95003600084592b910016765800180420064006800500ae00048f59161050e005c8ea92eb0ee620047d589c323e5005e00c8001001a00148f5916108b620d48fc90d503b212ec3b9917b24920e243d791f28003015c00b800d0002001404e8e071c0a47ac5108067105206dc18c917b00b625f486a802908b6475438291a880534804264802923f1019e00c8031001a001484091a905b6068c41c809323f21dfc22d9249249a475202dc1b709ee032c9344057801a0004002804781763e62014c3610c561a7c6484021800202ec23b800d10e90066006800500e23b5200bc3c10a7e003600080bb03aa132404e800d002e023400c867b00421774348827506da1ae2010c3e50d69006600b8011011a0084006802903aa0004264809d0bf619f405e85e30fbe1ad402486bb0b2604d4ac1810706da0dac1d484ab036e138418a889702da0bec8b491750a8a174200bc00d0052075400084c9013a005c05e801906ae0434024401983aa13240008029001a0af404e801706ba02f433d8e1f01ee1ad435d85930eaa0f9437b83690c32542424986ab05f2562c017801908ee3d8c7ca8e37051221aa00ccbbf10d63b3200bc2bd0bfe17ec33e8017092602f42f187df0d6a012409a859308da0414388807f03561aba00bc5fb0cfa17fc15e84f11eae13d405e80f708da1aa403f87a4801b00a40ea8e1f0002132404e800d002e116c00c808d004611c41478903008e015ca468075043205ca02bc471036e41cc041849b06860ddc9af8b312b05011e00c81d500ae003200cc1d50002005c006845b0052132415e83570032016c0b7806704320874231804680cf13240ea82bd002e0d5c02d816f000200a400c84b300ce087c825810480cf13240ea82bd002e0d5c02d816f000200a400c8a1b0966003422d8e1f028a04fc0a48aa103b61bfc48a864d070a16b430b82710bd5016e264800103aa00a400b8019143612cc1ab82bd001a0b4470f85fb0b06176c2f39059092618542998463181a086410f8def0232050443b401986ae0af470f871519a6059cabc8431085e087410f816f09d6) (q (ReplayFast.packedGroup 6 0x9c168847b010e17b400084030aea55f400091d92196467c1f791e281970f8c93a409f804e027c00a8001223e032c00a800d000202748ef91db23b205e40e785492196252c8cf40cb802a0034000809d017202848ef40a580023e3a04fc027009f005400091c5002a0034000809d0376039405c81e50606447c8ed90cb1d96013c8b89319233e455c2128187050e2c24aab8afe809f0004149919e804f00047c7801588b200542328467004e37e46f0820b1a7d009e0138e1f08ca005400680a5013e013ca8688e0809f027402788e0814b119c2328015001a027c5c987730196543405240cb804e0054233809f17261dcc0068e1f08ca027402780a5a0b600c423b935323cd013e0a581b7264a127c7b08cf920ca4d5442b93ef0a3e13cc277822b008a0492013c09d001a027c00a8027009d027e00a8083811e03f2013c49f2a1a009c9fa850c804f5434013407f833e0ab2027cc4f08f2005622c801508ca02ec05e882d009e38dc7ca8f631f1a1a94937404f88b2013c00a8465001a543431f80bd017620b403f81af01063e547c68f7d1ede0a34a6282c5145a50f2041ce351c7238bc71d8e33032a2e4ca6282c5076a1fac5ee8e4080ff119400a804f017a02ec71b8f951f1a2e4c14687cb298a3e6c0d68f7c809f005405e80bb009e11943568e371ec600d422c8dd50d4a3e32027c07f002a02f400680bb029602747cb8d6b1ad23e4c22c8f7d2a123dbc4cb80450116251c70f80450356032c3fb804f20a6508c1aa860f06b2524c4b58121049215b42d881d31a9d01fe00a80bd017617b47be8e3705ba01fc17b8f63050e11940ae829b07162f4203fc00d002a02ec04e85ed240a009e022814b036e4c9424f88351ec237741ad89e107ae1bf40138063010a07b4110404f9c3e033c846945d2af10056006809d009e387c00a84b908ca116423392c1017e12cc15e804111ea037403f9125223a3a3488286a517e501fe96084b3001a12e470f8467013a02fc02082d108b20af447a80dd06ae48f4232807f0096535404181cb2166432435294b281070b444b990b301f6455203fc29b013a02fc168923d1d9a03bc76494c501ed0056027800d013a00548918f53003202e488890a51d1a1ebc3c582930f76442417484010cda553c2b7910513ae088c01a93ae802b013c006809d01fa006400a806788ca020a00ac09d001a00640f2801508ca019a027c00d00fe03f404380b905a25264232809f224e3a3489091250096444405289b9009e4412052d12722220b7491e90a5013a029488483912255027e03f80fd01721194006949905a2027c8698ed323d247dc22c81cb03120a348e980fb8ed2029e00180fa813f01fc07e80b908ca0034a4c809f137203fa04fc00d29320274168923d010e25c405283350e0210e41ff92f10986192418f407f813a03f405388c500fe449c8919111214a539c15a9111001a010424f81bb08ca015c29091251d1a0a4c313828d00961ebc8848c3d0f1626e417c87ab0dc6260203fc09d014e2314006804100fe47c486991a70172061c4068281084a3b4c6d191e92a9204a424f81bb25d101fe053800d00fe02e4081809d08ea27aa03fc0a7013a0794462800d037652ec23280b9058201fc4dc815d0536027c08494d515fe061c859844721a1042615381871ce9027e14d9457229627f48d2407f80fe27048d1407f80fe3aac8b491770e1a1094313828d29521e4203fc933013e01fca7d40a7801a027407282b5013a003405c80e5014e47c476991e9234e073c2a484050e19029e006809d0172039405381039372119407fc475053605748ac844723cd029e00680b9008206c404d82c108ea003404e80e50082021c8f289431d9a45cc0e7804b013e0ec40538a35044622242d240fd813a4afa07bc02108720ffc04c8b6516421554a5c40ef9db639fca6281cb101a082478140dd97822e5a052c715112615d204bc2fb055d020e04382bd0082387ca788083172e0baca9185ff0e06033424c8481029e1164a0b86772a5e050c2774083810e0af402086af0bfa17ec38180cd093202644c0406780d2127c0dd942d19f210e414d83ff29aa2c840778b8c8033010442682eb0149005605c849f106a11940dd942d002a33e421c80191d263a2c85282931d11006614d809d03ca00641ff81cb16122e340c39456804317f448a85fe803302740f28e7d1d0a1c3c2a7842b176500360008019001a0b4401090772196019c0c5862f00020e248b882a5012e467a033c00d05a2000401090cb20ee00647c780bb28f6447a010c01908ca11640108103001a008422c846505a2062c07e8021001a116423282d100ce023c00c8389010656fc8b7919d012f4e7c180877e81070d5c0478fab298a24943bf827f273e07a444a407588ee41e2010c00d08b20b4400c80690042020c03a847b208e41d481b9079298a2e4c0c481cb21061ecc104402188b2119405d802080eb0064019845908ca01d406e9125012e447206ec00d08b20b4400c947b01ee4322041c7c51ea501d6006801908f601d47a9400d80320004006907723b6020c92190cb106a18ba041c001001a476c83b80191f1e02ec88f80dd10c24762006c019001a02ec22c84650042020c07f8103a0ea082c83e40ff8032490c033883501fb31fc470820b0031020e00680bb08b2) (ReplayFast.packedGroup 6 0x3ea005c083002e541c3c587c70f561e0417f81ef0106148c0778001013a043423b811d22ae41dc8ec8091055212a40058f0b2195024600080832a0e1e2c3c081cf021a047417f809101ee188c9f5411d800200e40ce919e821b020c16d80f78002467a048d15723ba0a548b8403980720f9a041c0bd010501d607b811d026a04340ac8075281e4eac3c58781006211dc048809305b64682048c47701ee047409a810d02b201d4a0780911896048203ac0f7023a04d40868145029e05649d5879110961e2c3c082ff01de01d427b906b05b64e7c0c0883b126a420a03ac0ef00e9056685e82db18961194868414f88f2434c23c814f08f203bc83f414fa81e313a0a4c8490452376401682790639051608e810d029211dc0a2414981de41ea0a2d0cf281e4792086c135006203dc08691a32756492c9ad410d826a00c43d7878b0f0211e4086935b234d043607b811d026a1ebc3c58781006211dc0af80ef028a4d6c0a4906b021a0b044c98baf291622bc3b8410d80624d6c0864149826a1ebc3c58781006203bc08e8477028a4d6c0af808f013a4e4c835939f0a1a06144ae414580624d6c8d04143a47e050622c91cc82730b840c8939e826b04d4038811c826b3b3c09a878d0fc61e44425811d01ee119417f8053088a180c768859b0c4611343088525121904d693280f6823b001400b80f7023a04640008de70062012c9d582ff0f161e0409a915705ae0a1c0498c3d08ee060431291d90a4e478a09ad3ab0f161f1c000860922e20b1c23b923923b20ec45028125a33e19e4865411d81ee00048ee8125189504660778109800241da07bc001001a4784006847723d603dc00681090232503c8f990d50f5e1e2c3c091a908f206448fe939f05820b842ff948b22c1046607b800d08ee04248f591f322f6503c86a87af03a21e2c3d5897723510426077908081ef003476a40ef823a03dc01b8109299603bc002410981de0004765800d0002032c8f091db141e03dc182811881df117407740f781de03dc0008459223d03be0778109028103be08480f7027244940778135247e202c3c9926705f221a4145810901ee059450b91048273042407b84650271050607b813f801a44a209cc001223d03be09a810901ee003489480f7006e4994a9f878b0f02024c0d180ee826b042407b911c824311948f341098242238409a8121027211dc766810924c904e623b8197006e023c23c91e924ca332c657878b22e6479c3c082952726024a09ac477001a47ac090c00d0242000408e91cb032e00dc00092650f161e04049812585b6467a090c197024a47542918ccb0241049604e8a0323e61b6416d91a8824347cc1c4917a823b03dc041411b8d2616e208cc12b107904462cd914e821b312c23291a482131e2c3c08109234103fe00091de81ef03dc07f800108f247dc23291de81ef03fc07b847913be040e00691fc81ff040c07f846501ee277c07b93c7234a04260d1893a8207003494880ff08ca116400680f7006e47548fc93530ee63eac8f99243106a435207fc00101fe00348f040ff81ee000407f810301ee1824000955522ad040e081845b000245c48e58ccb0346467a081c0f7000203fe4ef91dc81ef02f407b40fb8002478207cc00d1d8d03de06a8001001a3b2c76a84590a8503be88880bd1d75027e3118c2080ef0ed419a8a8a80cb0b6c47d404f85d20704370825680934b443cc9484804f0a1c01a92d10f7a1904a59401585ba2542006c001013a003400a8027009e01dc05e80bb1f1e027c22d804900ca18ba04fc001002a01dc05d8f8f0c5e0054000802700ee116c8ee91db01763e3c05e8ecb006220d410290ca80ef013c00a8001004e027403b82d1013e023c128862f08b61ad48f1835708721f6a04fc0150002009c027807708b6477416890cb223e37ac6f3809d1f1e027c043847b1d9651442598a1b233e100c146802110ba037421291710536219a03bc077004e027408a4077802a00048ed911f009e003404e80b902f20284865919f05024762027c0150002477c03b8001002a477c8c1804f002a00048ef847b2389013e00a800123be013c8c14065836e41cc997806506ad033e0008ee51cf23afc1408ee2813f11740134097a9aa3b9c1448e9c804f00540008027013e025c8e590cb017a3b2c0188b930efe4d6c8cf409f8002005441a862f012f009c000801501f1009e00a8001004e025c07791cb002a000488f8053002a000486581cb08ee51148ec878b07121eac8cf897722e1025e00a8001223e025c013801501de027c0678001002a027418192750f1e4c048ef91db219606143ad82c12822467c21491e281df009c41a80cf802a032e000862e813f00048e5409788f2009e07780cf013e00540008027010e11ec2598097226e44b46db8db9214a0af450d911300420374885910727a60bec1da82c5044a20ca04bc09f004e021c259801508f603bc0678001013a100c04b802b01ee0084065920680434b6c1748e1f0041032e00090e7234e15d40e580cb243903de9088e151c2e0ba4010d3a70041025e00a800101ee480c86c917f235a072c0c4809681ef005400080f701f6072c0c48239101a082407f83b5298a462a07fd4c5235503ee00a8001219503de00090e1230215c48d840ef85a2027a067c0150002447c04e8015013e))))) (q (q (q (ReplayFast.packedGroup 6 0x456c0f78029013a41540728041037642cc3b5914b05264512014ce992a0e00a43c591630f561bdc3678a072165011e04b84650146029c17f80d7021a0034023809d00e249943c8878d0fa2212c3f18053018a02e40638623247e1b6c6a58eb1011a468c64f8ea0818f014c08691ee818b014c05380d700e249943c7930105fe043402380c524561554215862502762ec487b82c1109a02e484c8ef903362a92062c0a7195e01c2029c0a701ae01c4932878d0fc61e44425805305fe00340f78047010e027405c80c5018e188c91f859b089a184425687070726150413789171ed6042c76b40c7818a031c05382ff01ae07bc8fd801721a2155409d40c787be011a062c0470172029c0388caf1da20b4403880d7014e028c657955522ba00340f7809d0886023486880a3008e01c406b80a7195e55548ae942d030249943c680530fc653bc2d1844902361e2c3d5810d0002246c19f8239267203140638131096a206c3f283b3077245b2038c09700e211648e84071812e01c422c810d239d033e05c8ed880e301c404b8459233901c602380970172029c06787cb24924eac03840cf81ae109402380970172029c31180a305fe00340f7809d1a62327c19c828d023a10e4067831902163ae2067c0470172028c04381af07263a9c0678e6e823b116474d8d43011a3ab2051c09708ea1194053811d27561e343f180a3247e47da051c0a3012d047665d8046821b035c0e780a7292226643c788250ff246ac06b8549014e073ca48878f104a14c417f8097001a02740868319023a322c20f87070662181422c876317ae3224358829e823b035c0f78523013a073c05382ff0a920034086831917524d84642410d814e035c0e7899905fe152429181ef008e02740868ba926c211d464291a705d2322c1978c44821b035c2a480a7039e52443c788250a621c1c29784ad1332148c00681ef008e02740868475234e0ba42958b9f065e0cb45d98dcb171d043620c94970639029e053810d01ae00348f98549039e1c343c79301178646a2053c10d001a047414680a705a2435208ec097001a046623291f8814f012c06b81cb014e246a088c29b15fd0436006810d1da9033e06b855515c5025e048811901ae072c0c4815f0222011c00094910f161eac60a811d026a0a0451390ab0252025c6e28dc320ae451c8b282e92a9e10041418568812f035c09a84250002011c08881190396524408e87910fa20bfc086815f0c06141404e82d5079a01cc04b8287063235146a38283019d04d60008111021a3afcaaa914c823b043423a80011dd204d48d341198232044408e81350002469ca9a914c826b4eac3c887d105fe035c088800108ea459c092c2870799047608c80010239046602380010232049406b8047010e000405c8ebf072626647724125817239e208cc119024a0bfc06b804700024eac50482870f2204ac3e883cd217e0004836954d22d5049608880d7008e021c00090b5228e553405c905707263a74430916482330444000811927561e2c3e38c7522ad047608695808233011c00080b91d9504460008111219611d400091df023a035c08c81cb29221e2c3d58909076200045d79170823b035c08c81cb29221e2c3d589090002355a08cc047001a044406b80870002027487491b90502485c08c82eb096606bc1e4831923120b1417d89e68233000400684752435044623a80470086035c0f78001013a00348cf809123be0bfca16817911c602e483b917106320554765812b0405035e06b804700020bba06bc047017604347468465224a04fc9d5878d0fc648fc06b410d8172011a065cf990b363e52023c00d0016032c7c980a5008e03f2085c55508563212065c0cb01a3029405e80fb001611647c68e3727561e343f1923f01dd032e07d80cb001626647be408d811a21245d782e7114637642fe86ed26c600fc068814881f7002c7cc40f7801a3eb2077c4651f29032e0058f52814b002c0524083821648fa03ac2fb249a1e343f18053058a1094a1e86811761011e005804701763c9c00580bd1c6e00347cc846513be3e52023c00b001a011c05e800b00ea02ec71b84751f2e06bcaaa8f6280eb002c03a863f017638dc79f93ab0f161f1c524407581763dba005c47701f6032c07780f7001601d4232808308b2043427891170ee20d5c53b917d23ae21a48fd410d8196116407d8465010645cc8f38869239903ee005807501ee032c07d803108ca020c0d7863c81df03ec0658465010603bc22c90752a4241f207dc0ef00163984005905b0196002c03a83892a1a503c7558ebb12ae3a32065c0cb001601d40418001071203ec7578835060a3afc73c899b059e0ed41fb82ab0efe1f243c894b7012503ee00580750712000401880fb0f161e04086883522d64d6c85b410d81f61e2c3e3800b00ea0e2404180010232037c09240fba756020a07bc00108f2477c2f280ef001601d4041847920fe03dc893846508b21994a7e811123a503dea86907e8107003423c809101de002c03a8477210247f48f5849f09e2445ca32920114ee0af2005c4670015005e892842b23f5002e04880bd0016000400b91db223e020c23491dc8107000417f86230106455c0d7847723b220d450f408380020b0c23b917107124762005c00b0106000405e911e8017020c0058091801a) (ReplayFast.packedGroup 6 0x2401491a30c3e4eac3c887d116ba231c05d8001005211948a04005805200348f940018002011c00291b1000a0314004800d008e000490982ff0c3e02945ae87cb2492499c0534005814a02e40528091013a011c0058299028e014408482ff0012187c04380290bda0004002804b00664eac095878b0f221e343bb87d125a22d7403591a304fe084402990bf01860f1a029c09d008e002c048829905fe002430f8001143d01460528091013a011c005829905fe002430f8147000206ec98c80df143d00a600680010052478402d8053012e52ec16080bb013a138c01480470016000414c8051233d00a60068047005247ac03993ab0f221f4400482ff0052014c05d85ed008e2734890402980b6014c05d807301aa148c004800d008e000404e81bb2976127ca0784e3058226bc0f285210f161b5496580750c3e0bfca9a80e1189617dc2b2802906322e9c1b186752502204a014c05b00a602ec039940f135e1e2c965849f0376148436a800929760b0403a861f0bee15bc07085952a6a01040769319287600a46e0827c80eb016c02980bb00e6503c4d7878d25a2012c00680752966458203ac05300b606eca079319001a43548d4829322f501ce03980a501720014039c00b00e638dc006800b1f3202f422e846b019501ce05d80730e1e011c4b4805b00ea02eca5d80b905823a340288eba80eb003405c8ed480e7016c023940f12d1016e004800100a602e403a80731d963aec22c8ec90812016a039c07500e600cc02980bb299600242f680470016027414c845908ca1ba203ac053017201cc0068ed52352031c212819900e900a68b180292209025e0298097008e028a062c00d008e002c000809d0532484a04bc0c50012187ca8382ff0f221f445ae8047234101d60e7812b26ba1c32028c42500a1014e052846500ea025c02980cb85fe002400580cb1eaa18347ae40cb8012187c17f800b2a0e1e443e8884b16ba1fec7c3859b1efd025e00680d0811b3e3423280ca80eb1164052407380163c9c03980bb208d01ce2f9800b1e4e02ec004800d210241ac82382dd039e014600482ff277d00fe0cc834d169a0264624400981ae038c067800d00e602e404b81ef007e0234004823108ca116414d80511e023b7c07c842505aa01d475b82e9179a17fc37b8438819f038c06b8073017200fc04680090462119422c829b01ee033c37b80e5195e3acc17485fe81cb08c476d82cd1d7a188c14482e908dd033e07b80730172025c01f8009046203946578ee1059a00a41c480ce81ef01cc05c800904620a8421182cc81cb01cc05c8097007e3acc781838900523be2071c00901ca555407140e589760022071c009050e00d4025800d012e00fc03994b317761dd43d580e308f64652071c00d012e00fc046807307120ba4a5d88352136038c60a90fa81af003403980b9012e00fc0048231008e002c000809d028e3bac143803509762eec8c48389242d025e04b800901ae0b0c03980bb012e0024892845b0846447204bc073007e002406b8097011a02ec17f8e8d22124eac17487910fa25044895868d2221035e039800d018f02ec894403f812e00fc0238ecc814f02e4771403f801a00fc05340a38176448204bc0b900e5023607f8459011a32ec039408d801a0024046920d050e0bfc9d587910fa2025c89783cd234d025e05d8072811b028c0818009006a3d048fb4073808e002c000809d00e6023203cc04700163e42039c0fd017a003400580fb1c6e00feaaa80088053025ca834009805200fc0048073010e0baca9180c701ca00340218465285a02e403c8dd301ae03dc28a82bc81ef125c0854079818e0bac072804305d602e400680c708ca02eca1694bb193602744719523282210e403c80d7092e03dc085c2a30a3103de063942d0a2a0e5203cc69d07060dc41be86450c9e1a5c1af8153079613bc28b807881cb1bc42ff40d791ee08ac2c092990b6609a413240c78172011c76680c5008e4eac3c687e30286011c09040c5801a029e02391ea80e701cc023800123b101ce07a942c801300fc0238001013a029c0399211240e02ec89b800d2436116c0044073801a031401f8043013a469c03982e5018e326c232822901ae0d04a9d82b881af195c4b040c7808e029c22c920880e70034062804700e63bcc8c79227058a312c232922080e701cc05380c708b2437a063c03f014e02ec063800d018a06d414884f7140e2d4ca6084890182116476e9085241a2fd459293aa818f1164897407382be00fc0238073231e271c05d82c5227e42bc12a4073801a27e4062803f0176057c04e800d0632449c21280c71a4601ca063c15f013a109403982c51d6a30d483440c5817200fa053c0a7001a32bc8fe40a7a3ee028e23280fe807f002c01f8f96812f1e44425862505fe4e5201fc0470016000404e803f011b28dc07b403f808e002c7c88467007e002c71b4053801a03ea01fc00d00163e64006800b013a00fc69d805308ca4f8c025800b1ef23f047c38625084e0b142cc405385ce4a7c5d782290c0d00fe006809d00a60b9c94f8baf08260c743af836d04c608a4aa788a3281e00fc47140538016014c7b7407188b23e32029c00b08b221a47c6402980163d8c014804708f64562014c02900163d8a014d15f008e45640069161005202ec88240298172)) (q (ReplayFast.packedGroup 6 0x8405d80d5010e0d5c0e082bd009e50b401f8199069a01ac0a480df0186109416a83b500e901ae00c80b9004202ec06a808706ae070415e804f285a00fc1a6803b00d6053c143810080d700640cc80b90086008405d80d5010e0d5c0e082bd009e50b401f89a30f2a1e6492287b727460ed40a08287096201ac06b403f81aa021c08e8147024204c40958183084a01dc9b6818e804302e400c80d5038a07bc01f8021285a15bca0c8085023a051c0538121025611ca042c1ef03ca03540428199069a2c1404c8ab512b102660f7936d169a07ec5a7408583de079409d815923460a1c0958183039a199c4c6832f162500fe00c80d50841008604382bd0802093c2fe8b97038a07bc0f280b900320264010811d028e029c09081830249008604380430bf617f42008085057a093c00c80d5004207140f781e501fe0d340cc82c1013200fc58281fb15a5008617591bd283217ea00cc0b901ea010c04382bd1c3e00641ab84b305a2286c05d80fd014605a409f80dd0196051401082d5050e10940c3814107f60ed405084032659028616883fb08ca116414d80a117d9006600c804a81eb006402581c501ea010c05d82d1010e12cc28282bd02a6011c2a9802101fe0fec2018143084a4d9207ac0b901ee010c04384b31436019c23294d501fe01ae05c8465010e12cc50d806705360b4405d84590a0a0af421281a100420fec03582d5014221bc5e640a18872224c3ab821b0bf501ae0a38131058a0ed442f40679c3e548c06e4043808603e200cc04301f2148c0e281ef021200640c480b901ee01ac033850501ea52ea035c52303de006405c80f7118a054c07f815f010e0af470f8047014215340358b85028600a4a84840108b61aba07ac0690a4607bc00c81e505d605b40a2812102b203d40508287039a1194088416d813210940f7801905d20fec17580690a4607940928169028e02841438465093e0a6c290808516410496212806903de07345848b072aae0ed457f82870261040e94e938681cb021c044810a8137302c3978c08808702e407b81030c06021c02180bb109a026c18c8c790286014407f8153058a295c1da804b188212cc1e4409b8206010c020809b0302213405d805101fe109407280d1142617f42ff954f026a15bc36a8223006a0a1c16a823f0f7e1ef43f787cf07f20aec19940e58086040c42685c10c460a340728029051619b409a40e581fe040c42680b9136a095c1148135053611ba021c043020602ec02885fd0ade000609a8287021203fc00082d501ce08f2021c1030172180c02180bb11c60c6407281cb02aa01444b68c7902862adc16280fe81cb010c30188e301ca073c021860311c6188c05d80b902aa0492072cbf11e8200cc0724125863201444b68c791595040e05d80b902060ba4160860301ee31e407f8051028604949d84103813201bc0c6410181ce067a037c47500120404232806f037606e40d5810101a20144084947f039d01be08181ab020201bc09a80d12632050c5f881ce82071194080c0b901ee023c14c800900de04d40f780b903a2040430f82dd036605540c5810303322a540da816d1a4e035c1728ac2836704040f781bb03664c640b68d2701ad07460f780b9026603fc30f82dd03a206ec0d9931902a6349c0a141d183de05540848ac30332026454a41cf88b200a20e5c46501a1071605d80508363109407f406f846201ba070c54d0aae03820d6c02902a61874025406f826a01bc2e085ed02ba02e4164406f835a034422d8465005204d4047828700dd06b607b846901a101be08584d501fe0b6430f81ab006a0134212933f00dd06ae05c80f68353086c9f141a58d821aa4a32419f8596340a0cdc477000906560448356824b49e43e5812481cf04ac3df87c10f361dec07380070485063e19a8d0c80030004120418d800226a20c5c00109190626000895a82f300043d3417780020d9a0bac0011f8905ce0008d8e82e300046c5416d80023f720b5c0011fc505a60008fde82cf00047f9415f800236020acc0011fb1054e0008fda829f00047eb4149800239120a3c0011fa90516000900a8287000480041418002401209fc0011ca104ee0008e4c826b00047fc413180023fd2090c0011fed04760008e48823700047f0410d8002409a085c0011e1d04260008fca820700047e641018002402207fc001200d03f60008fee81f7000480e40f98002406a07bc0011c9d03b60008fe681cb00047e440e3800240a2070c0012055037e0008e4a81af000480140d18002405a067c0011fc9032e0008ffa818f000481640c58002395a053c0011ff902960008d32814700046c4409d8002363204bc0011b2502460008d90811b00046be407985b601e2041c2890c460cea03cc54d08a901d61fa816a80e7513c367406b8a9a1ea202dc0270f05015e00d800f0201014e0008479203101460008fea8097000480a404780024042014c001201d00360009018801712bc296940a80130004809400580023b340599012800300042328009000a011c7668005001a011c8f5800b008e00148f3400b85fe0014000804701060502004c0b900f20016002800100120034005809d1f3200a40f780bf08c23e3452080ee8053002c0028001001200347cc80571c6e038422c808c800b11ec002802901723b3a002c00505fe) (q (ReplayFast.packedGroup 6 0x6d4549406b83de07944628a9e800f01fc029800700fe023c03e801106ae4afc16881090022011c128812d01f6155c56b88a6800f01ac234806b08ce034403e807f021203e4035804708ba00a40968037032e13c404080930efe1e0c3c288010f324c04a1093a1095a001c29e80e903923db2040c2c70712050a03fc47b021501f629180d680b301440d680fe8073016413b807d1012054c23480d109920db405c80bd021601440c28039010201fc35e80fb0aae0272040c05904ee20240a980d101022614029408181f2188c63c8143149e03fa03fc27b0b6a00a498e8821009500e60c280d104f604d4065803905121e1c3bf87d10ece28ac07d807f01f216d4014931d1f0a012a03fc0390f0e1f440d8808280fb0334045808100fe11a4264809508ba132402c8ae9023e01f204ac45d00b20db41bf80950a32425c03ec07d0be1033605c80870215022e26480cc810f11dc004408180fe132404080cd01ca022c04380bd10ca06fc46e888709b2235a040c07f0101033605e8156812b19ec35d408188e2146c0458087017a06f203fc37906da0dfc05e808100fa014403f80950116078c06e4095899212941bf8095212e0af203fc469017a117405c810b00a201f4040836d09924ecc139827700b20de41ba838106fe20240f180df012a03c4079807f079e195c2d88567057a053428884f10bf625d40bb843b01c2043c5db407f89920de41bf81e301be025407880cd06da4ecc13d8af119b2128c2db868501ce10ec3f0815100fe0432073d31d0d560af206fc37906da0376219888a81af0144008804a80df0b3c47d406b80d601bc006406b802201aa037c06f01f1033e232804681970b5c09a40c5851a4e0c99e801481870bcc4c440bf845e0c1c15f40b782fe006c44140a783ba424ca2e899c813f10e40e18b64813b18ac8c3402388ee02740118133014d008e01f8023013a02c405980111f1e0a342e085531f32188c04f8aef116e4b7a053c023007e02c47c740a58a0a154c3ec946915c9027601f80b1013902860088f52813b0044220402388b21ff4058803e802302d4008803f016a003423a8011816a028400880b500a5004604e801109e220ec0db86f7092a0874107876518c214f2008c0b5001202d405080a5016a050c1ab80b501fe02d4053817b017a0b3c008816b018a4b541da8191043a273c9cf89bf0efe0ca41fb4011816a029c0bd82cf084e004496a81528023008c008808f041e08749c887db12a613940d285e3080e0bb2053c0b706aa105497d40a587120272051c479014302ec085409d816a0022037c06f0085026e330806726bd0266283852506ca20ac2ac409781361d2439e8c3e810b0c3c22f4073839a01ca03bc6b51a21001607b80b11c6e4a8c03b8ecd01ee02c471b8ebb05b602d474680851d9e001476a8d411a7e0e3c0be8e75039a08b473080911d561ea42a78ed728221bbc1764091871e022418793f3268e167c44c9379083a079c9f182bf022e15a2046d34709fa14dc2cf400581ee02340cd80f7000a02360588e36800b4a8c07b80051d5600ac27b8e75016a023474640059d7603dc05a82fd1d1a20d473a8005149d02360c283891d9e3aec4e88e9900721dfc3c2924510024c049838955000e3b2c22c84651d924e8476840058c463b44746845b08ca03dc7648ecb016238dc03b8005010a3b3c2a684af28e220d473a408580ee00140ca80f680ef03dc0588c7c80eb286c9f4406b800202fa033c06702be02240588d6908ee0d5c6f7406780ea01ac04792bf068a0d1c033940308ca119c22c807500d636c46fc8d3f1b92378414682c72b36374203ac0b502bd01ae03580b11ad101ae232837506e60da41bb8171013a042c00080bb017205cc04681eb014a0a74313828d172a27d42a48c2080cf1194702837506d2019c059829d0cc20ddc22c84c701620dcc32d8727068a01d418b809100ee021460c8d39175e01aca8b408586ea0dcc1b48377068a187c3118d771c1e35347148baf016a376c69c8d7f2b36021203bc37306ea01d418b836900ce02cc14e86550cb61c9c1a28077012e187c3118d39175e38a203bc3730cb61c9c03a866106ee019c22c84c701620244055852a80eb195403383730cb61c9c1ba836901660a7403b809700ea0c9c64786051911025e6108c1f0c0a309a03bc067016211640598077012335d47128d492a423832042cd5f1b7634dca908db480ef019c059866106ee116426383730cb61c9c6fc837506d20a743118c1900d70a3469f406786e6196c393837506ee05c4048831d00d602340f58067013a195403b86230a9227d45d58bbd0c162f12033c06b00ce025c1b9865b0e4e0da421992fe80ef0dcc1ba831d0122027432a862300eb343c68a860b191501ae1b98375063a024432d872706d202f40528465013a195414e8623051a30ec618860b17b1019e1b98375063a02440b8865b0e4e0d1c1a287090c4a324c15f8d64809f11d4006404388f2042a01fc00108ee042a01dc41b00d9008631c83cb082a02b200cd111039a42f2000c0ff0086021c15e802109fe14040338135038a02e400c80d500760d3407b8001050e15bc0738401033e050a010c043010e0af400c80d500420d5c25980bb0382013c42e942d01fe05d401f80fd214a03b40bc80cf04762d6a01fc0190172) (ReplayFast.packedGroup 6 0x185c2b3856b0b76017c03b412d801604cc7c8812f1f2a4e0c3bc9301025904be7c98f91001604bc3d981279002270c093412f801604b62588f7c824f116c7c640a185a20282092c9a10239028600980a11f2104761d3812281430284008813703863e3c2a9800b02663df4212801115262d944d09070812b025408e406980d211b2091c06902b504860348154823f01a414e403d80d20a6a002c03d0009015602a8004813f04dc04f40bf80d602fa041c2890105029e00880a6810b02cc042411d8022267208dc28d2689013e0278a46822b14440b7411180ba049a087c06105090436030845681d700247c740a581624c7410d8715014a03aca0b40878c46021a085c1c7038601142ce40cd819a150204bc097106d026e1bb809a817f52c437b90ea800f001c44c4001817e000201dc0070075008601080008213299400040a7814e0002046c08d000101d60038074810b0214000409181220002081c00709650406003833481ff27fc00040fd924e000207dc9bd000103e6003891c81ef001c1e740f592c60002079c313000103c62e9800081d703ac00040ed82fa0002074c6ef0001039e2cf800081cb0fc4000406d800e01b2071d093000103866f8800081bf3cac00040dd800e4fba06bc00726290346003839a819f2d4400040cd83be0002065c9c90001031e4d58000817b4b9c00040bb9106000205cc007070d02de003835c816b001c9f840b3a7e60002058d36f000102be9a38000815b21cc00040ab815a000202fc05f0001017602e80008153001c15e40a586220002051c30f00010276003824481330c2c000405580aa0002016c007005902560ee800081270784000408b81520002044c0ab000101860308000810f0a342eb923e810715cc16c8bd081032ffc5fe8099181501fe5598aab09a22aa203ec2ed0bf901e600093a5015901de00094ed015901ae05a800080c704bc88f4059815e0002029c36f28c1014600385bf0e4d013e00084fd03ba105c05b831a809722943a5804b0e921d04675404b8e9633b43a78d28808f064c3984043a24e47c48e993d91f2d00fe01f8afb1562173457b403f807e2abc2e48ab2807f172c2ea8af8806f151c2a89132805300dc2648009005100de0088d5308ee00dc00889a6806f0004008808f006e02cc0028133038e000400884c90166055401c8bdf152a047c22d803f20f100de00080b300221324432808f037e41e40968037000a055454a8a93094a2a3c26b8a97007e116c2f491cd1506216419686ca807f479c0028839051a0cbc1918a83151a30bc5434039a4a20002014c001094a02cc0088f9102aa3d4c0528f8e80270654000400d93b20002005c00101660012004c0b10001001e0448001800e11a400480050002042c0438009000e004c023800d000220d40a9800b1386012c00892c880170024000810b0062200c3c0935b01fd001e03580130016034407c8047008601ac00580f901a201440038389106a03fc0a181530c46349a003c06b001603440068013008e03e42cd8445001200040858007009612bc9ec854d28e200140a980290fce51cc682400b801201ac00684450026011c005846d017a01442ab854d01f606a4025400b81a200340098047001201ac41a8153088a0004085800700161bdc35a80fb01fe1a7c0c8803900b206dc5ba400b801a0024035883502a611142fd8d350e0e002c025801106ae0e2499780ff0dea0fec1cb85d08017004c023800d0012000408584af001651c40268051017a001201cc009106a0004009801106ae09440d28a3e8053003422280390b790036006802908b60342006c04f01f2003403580090002001c70f803f03de06dc0af80d700a6018c4be82ed2821014e2e08009002603ec34f854b0c5601da027c06b007e004c0238043800e06dc00886030b820024009804b008633e441d86f7094213d427b89750d76188c1d481a701fd010e07d86210b820fb201fc0090002045401440098012003600980468013002400680d100a6042c05d80b900a2001423d883508b6012c46280290a9a2e12004c04f0011003601f8043001900fe027800d03de189c23c810b001220d423d804b118a07942a68bb88027004c01f84750027004c0518078802711940098009000e01e499281b7093e215c67c800c802700240038079036e4d54279814b0022127c27784590026131c6ee8123008a33da03cc00900f2023c95f4079800e503c08580010376526405c81e500f2038c0b3811b039a1194000811b02ce0014063828d234e061c2128b0902062bfa03cc10b000e1194a07949903ca06ec0c4804b01a2230c3138b1280e70544087889f03fe080454e406b80d6002201fc03f0019001e0358007001101ae01f804e800f01ac003810900a201cc02580bd08b600a400293c1019d01ce0358051017a0344084806b038a042c0398037000a01e49cf88390f06011c968845926a600a203cc2db01fd01ce0d180fe80870714021406b83de01ac0068001257e01ac00680010216001c0848079000a065c025804727b201cc014906302a501e6006804b08ce00040858197008e01e407f406b88f2042c035807d0172001203ec0070096042441a81530d9e1eb4968803302561164566802880d711e40858109000e012c0f780470a9a04b405c815500d6066407f406b80d6)))) (q (q (ReplayFast.packedGroup 6 0x42940319443208d0066004800105e6006201dc03d17a5007e035800900423d4a00cc001001201ac00c803b185a007c23c8f52803f0404000813500d6002c00f8051008204942198093007d007e035800b03fa08040f98abf003e2e7a028c101000204d4035800b008204944d08d83007d010662d81f503fe2e6c00f8aba807701ac00081350032040459a8601000204d40808b35167a1f0c0008135001201ac0058133150a049400f880f03f62c0200cc00506e20064278932f26ee02dc06b401986da0dc41b78101000204d4004800500d6002c0298019007610e41ce83a90e52015c08280ab279e03dc2bb810f015201a428885c1008225741ed9110808300fc54283db02562cf201fc03f15722a6cabf8abe807f07c40ff8b9e807700ec00c837106da0dbc1b58c9d00d6014c0008135001201ac456807312b900ee00c806b00a60dbc0808001026a002408280d9279e468c039895d16750066035805306d60dbc08080d5000204d4005887118ca0e841d780d9234e468c00c803b0c5200fc143833118920bd462f403f97aa31a45e44019851a00645c4403b826a31745a08ba118a607cc0b040218002059200fc117024500467ca8f8d1e823e62006cf951f1a493c7cc40018026007c02a800100ce56bc005804103de000421c80550012007c025803f001a1164010400d80aa002c034800d0002002400f804103de10e40258e0b23ea019c1ff8005007602ac00380590c3204342c6801100b500ee01d805080b329ec29a851880a3022402c805080cf0dc40048005003e016c005800106d601b41b7804107fe07bc21c8055003e228c2fd8835007a079c033927f259a132427294d5012e30040408c0880cf00f426f91f529aa01466008c0b0a522e32000c009000a01040f7801f00021d7449f94bd00a210cc41a85ff01d2014c07382ec8003002c00f8c2900aa0024002804103de01bc2fd80670cfa00ac2c784f30ace01ec35d84e909ca13b467c80bf012201fc00092ed01920224088407fa7aa53243b0407b86de1acc260810d00d101be6148005121602a2033c5fb05da3cb202ac01f0d1e0152020c01f000a01ac004800b1ea644446d9804100b702a42ff890b05d90106a9f88a30bf620d4882856f214a016c09c401f803e01ac2328067224a01ac020835100160a34020862b00de01ac033953f00120cec3e68781106a01ea033c06f0082007c005806b0dee10e4009846500121b541ff807f0136153c033409b809a468c16d819d00ca566c9178787051a535484c87f113a2503c1fc9191076a43da03fc6f707fe010400f845900d610e40098465239e153c66e862b23a101be004806b1ea6010400980090dee0ffc037854f1f2501be020801f0dee01ac21c84650012019e66e862b015220d428a8d1f16c90106035801f0016116423280090dee00867cd91ab167e00fc01091d6807f0a348fd4021ab3644aa00fc6f90dee01ac21c801f0042015439b800d01a202ac009884680431bdc00480050d2e1b042ee806701b9007e00480050df21bdc054801f0bf2008434b86b50bba00fc9c54021803e17e437b80a909e247d428a851109ee13cc8d5800b00d610e400480050df20154006806901964e2c01f85b3089e16bc5008021007a047c04e836f06d60eac27580d28043010468f828d181a2bac7c7401f8152145427b84f309e21bdc8d5800b00d610e400286f90de217f403f805500de0034034801f01560084065805301b22f044a0407f8bc61ad2037c6f90dee034439b80090dee1be4068807f00de478a03fc6f90dee1bc459f88951af200ac11784f712c101be37b91f5015202242798511174648d4464405984e2047a02ac00500fe015437b893f0eba004c028405580d610e422d800b08ca001402a800900ce016402591ab1c1628e47cd803123c6475c8be912b10b24e04037405980aa0014004806700fe026c02c837101b9026e02a80050012019c1be80dc80ff387c07640678afa00fc2fe405980d610e437887210e6e002c23280050026037405483830ca6388428881230679015634d85db00aa001405a40558bb6178432e86570b52169c00985fb27c61c7c009806b08ca02a441a8439097e1454004873723ea46ac8958041033a061c7a7404196320224192403fa8763564176402f875e048a008c2b901fa0afa002c06b1b620044067800500ce0da403583770016048c0048041007e116c04d93910112022c05c802f068e0d146b48de11b4a21640c287750f024e7c16082c7056e372201fc1330c9a0dd41b4866106ee047c35d8df9051a00fca89807e8083019c6f3401180ce0da4035800b0012193400886bb08b636c46f38df31ad24f646f0401180d60da41b9843300ce01ac005801106d20ddc09186610eca010419e8de68083019c08a80a88023196c1b983c306d20ddc09183730876193435c8de71b623824099842b15c22b743998ade800b0014033836900160ddc035812316ae379c6d8801102662b92008cdef0a8a154c6f980111b610016033813f0082015400280b88083019c09f8b5706d20ddc1a1834900b2048c08380411b59016602c8dac827f37bc6f3848b1b2d04ee6fa80f720f5018e0319046826b0024169413188ca3e3a095c1f902562c146348b14825b04b47c7412f8bbe09cc1d6811e80ef30143a48c3880bf) (q (ReplayFast.packedGroup 6 0x540478729000602dc82593c3003a08c437f867b0872002c00f854f041a04a4085801b169900960358021004a009e0009120804b000400a8523018e000c39480b70dfe19ec0358439011e0b440e18734804311dc00a401f8002170400187290642002c035828d087202dc31589150dfe19ec00b873719ca30142e2923720ce044c0548061008d005e0008729002a01ac1ff842722290056394800b00d600247a9843907fe005c00a85c10c560a3401e8c04802b000400f806b00123d4c00a85550aae04c47d9401f8002005c00187290e0202dc48a8009015217f4176808d007d0056000872900d600247a983ff00060054027809e802b0004394806b0872000c05b80150dfd005e00080091f22000403580090e52000c3808f5307fe155400b81af014e027a00ec001030204dc5978045269d006e2418b68802f000400b862b001201ac7a980ef0259005e394806b00123d4c21c86d2802b19ec39b400380d600e4001401186f20dac08f40038002000c0358009038604dc1a88b6516d61d145b340038002000c07187290012036c04a40038076000c394800b009617a41d692bb023e191c1bc83c2800701ac01c80030095003e0008f90800f0004004920a80071ca40358003000e003c1d4801f18e2102c95a80aa801f1ca40018011001e001c01d8723015a536a003c06b001e1ca400a8007007500561d48f6a801f0044001806b0e520054007803b01261ca4012802a801f1ca4035800300220024005800f002e00b416893790159005e394806b0006004400a803a801f00541b5809901fe4cd4055801b001e00a200acd73075210dc00f8f6b0d72150407f83bc802301ac394801500220ea421b8f6b09ca1502008c0210006005c06f801d01ca0174051800b002a116400480050d2e1ca430b80f3117203841d180112b11008600a80030e5200ec20b82e3005a51b495a80ba802f005404980170e52010a00bc0150112022c0018079005500560018729002a00840578002802b1ca40358015003e1c9401d401588ca000c39480150e46107405686b6802b000c057803b000602641b5806b0e523dac01b80aa8007000c020802700920054005828d00d61ca42f18016802b002c1468cdd0bc600ca001c0a9002a17ec09a80410006009c00487290092014402982f318b9014e2fd81350c06002439480530e9231b46858ca905e208dc1a989450faa011c420861310da343a029c0010bf604d406140518e86215a024c0771841011e07880250155000e02080270005010603580398e5210e2013c001002a0024035800b000a1a5c394862b007217fc2fd80a9058215bc02088b92936185c08182d10ea20be403a89fb22ba535401387830f9e4e7c199842b1ea5010622d84590d6900e6314802f80122f9c00091e8802b011c1bc802f0e5201ac4908411081e02f40558037001e006c005836b06f6001434b883f08ca0474a1386b9020e192c9af80cd002a010401c8af2808301ac020800a80732bbc3968af4806f002c394952d10ae19f44a294d5006e30ec61c872f184100de315862523f100be023836b001201ac0058729005e00dc07c841d083602ec41f80bd0036003c014862b0c4a0462017c001008e0dac004806b00161ca400180f9083a106c05d883f017a006c007802908ca13b42728857020e00e40df8a2f064900a6000836b06f6509c01786b9020e192c014935f1f1e00e481c81bf0649011e0358729003e010e016803b800600de39c80468067000403591250aaa479a016c06d02061c8200fc3a9087500662bd9145058e3d8a00ac001241e00dc000920f2276152c89840139aa63d4a008c061025e22e44a240038006011c3a4873d1a59000e0238cef0e5e33b2000c01f0032119400480010006454c0058019051a11e479380331efa109400a87cf25a24d4c03840038002004c01d800922a60064022940f00160a3423c8f7d1f263cfc2128015030e07343e6900d0f563dbc983808504520304001802d00c20042000c03b0012002c0f7801900023e5c8fb803108b20a348e992eb1e821dd48fe878101f64e7c0218f74807700240058001007a00ec0ae91a505ee469c041914a8077002c01e800102ba535400c8ca105ee2f4401d845900923e5cacd91d2809353541c586272b36474201dc00b29aa00ea021c0190002503c6164019808603ac00f800b0266010c00c81810002012400480a11efa3e4c212930f018a1ecc0938f94809300247cb4043803e002c00c81810002023c018847923be32849cf878325a2216408d8afc807f02bc010c0070e4602b200cc0090032028400c80091f26008441a8f3e8043002400c8f8f00d6002c7a9854d039a2e147c6845b00120064035800b1ea63e3c0998f95051a261c3dc401980d600840218001003213c41a74019906a0064005806b0012417428d8489000232849cf87830f0a4c04009803e8087002c035801900820484000804315261534a524043832e0674835401980320024035800b00020e2423c91df23e2010c22d91f702361de4980804921a606143cb4049800a00641c480d5001613dc3ff93f501ee04ec6f593d901e9006641a8001026a0024035800b00320bcc09084b7150a01064b68062807f1e64005803100d600fc4b6804120ee1b1486540418016010481b879720f50106024800a807f) (ReplayFast.packedGroup 4 0x1ac00485fb131e00b401f803d0d16276c0194005804e006c017800308ca116400a80230972001200ac02700d6002400b8f53005e006c001802100fa3e4c058846508b201ac1688715263a029400a95790112241c02180728043007c0108022804f007400d84650d360dc41c08697023e2dda011c01700123e4a00fc017003d008600e8017001200bc0118f6f17e23e6200ec009002e03bc00d40058bf6042400288f12875005e018801b08b2119403584770052009c01093530eea1e04032801680370074004801b001201ac7a940018002042a002c0050279011600080a680870014a2a404180021aba01fc001165d00ee0028bc08027004c1fc403980260ff201bc01319b500ce0098b20805b00040e3402b80263372014c00123cd0096009820c804300048e6401f800200247c8401d8002007c23b91d9239a01ac890845b23ce007408d401f80d611dc000912100024764000803110b200763ba878100ca468200dc001014204b200ac0010385004e0048013084a00547be40178002468200ac001002610949c44003800600540048f9a802b00040018d60802701ac00080090025000e00b80210002009400187290e0202dc48a806b0016005404786d5224246848f280650f0e1e1440293010ea6006c8f585fd007e0bb200dc00100d6))) (q (ReplayFast.packedGroup 3 0x188c7cc400d803a0a3400d846500d600ac61083a5002210ca001c56f000a148c00e806b0012005c7a9802f0036000c22c84651ad6003c7c680871f3202a469a8711001a3dbc00a803b09fe3df43508f3e802b005c0048f6f000a006c22c8f8d009a01ac7a9800f0a9200741468465007a3d8c00c8c21006a142ca59400d815202cc051805f0081001600e80170036000c22c8465001200142b78f8d1f26021c10d8f98800b0014004806b000600bc00a800d0bfa0b0400b8f53003611647c68f931ede3df4793804d008a4c74a1984e71e7d00360358009002e3d4c00d846508b2003200ac027003a0a3400d802f08ca) (q (ReplayFast.packedGroup 2 0x15240068013009a000422540138b2a170c30a8233006d00060358009002e3d4c01780030bf63df40d0804d000a152436a85fd058200744018807101620743f693010efa143c01c801312322a8c5e1802524de12241a583b11e4e3cfc0e481291ec600040b14011800a00740358009002e3d4c00f8549001a) (ReplayFast.packedGroup 1 0x16001c0048017001e002400b801b08b23e34017801d000a148c00180110bf601ac00480171ea6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37802 : (runProg 6 (evenMask 217) (s37802,get4 s37802 0) p37802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h24 h34 h38 h72 h88 h94 h98 h103 h104 h112 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112) u120 120)
  have u57 := Z2912
  have u121 := Z2913
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s37802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R (R Z7097 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z793,(R Z4594 u112 112),(R (R Z7768 u34 34) u98 98),Z793⟩,⟨(R u27 Z1559 27),(R Z5366 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z6560 u34 34) u98 98),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3883,(R (R Z7255 u34 34) u98 98),(R u100 (R u72 Z185 72) 100)⟩,⟨(R u24 Z990 24),Z4904,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u121 Z2102 121),Z5533,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2976 121),Z6776,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z506,Z4210,Z7395,Z506⟩,⟨Z1160,Z5058,Z1160,Z1160⟩,⟨(R u101 Z2322 101),Z5806,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3208 u94 94),Z6879,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z671,Z4388,Z7612,Z671⟩,⟨(R u91 Z1391 91),(R Z5187 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2574,(R (R Z6130 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3373,(R Z6985 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,Z7152,(R u65 Z28 65)⟩,⟨(R Z826 u112 112),Z4626,Z7837,(R Z826 u112 112)⟩,⟨(R u24 Z1608 24),(R (R Z5399 u112 112) u120 120),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2864,Z6652,Z2864,Z2864⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4086,Z7292,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1042,(R Z4933 u120 120),Z1042,Z1042⟩,⟨Z2162,Z5600,Z2162,Z2162⟩,⟨Z3073,Z6801,Z3073,Z3073⟩⟩,⟨⟨(R u91 Z555 91),Z4260,(R (R Z7447 u34 34) u98 98),(R u91 Z555 91)⟩,⟨(R u24 Z1203 24),Z5077,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z5857 u120 120),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3259,Z6903,Z3259,Z3259⟩⟩,⟨⟨Z687,Z4428,(R (R (R Z7691 u34 34) u94 94) u98 98),Z687⟩,⟨(R u91 Z1423 91),(R Z5218 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2606,Z6230,Z2606,Z2606⟩,⟨Z3434,Z7005,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z7186,(R u65 Z66 65)⟩,⟨Z908,(R Z4664 u112 112),Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5419,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2928 57),Z6730,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z406,Z4126,(R Z7347 u94 94),Z406⟩,⟨Z1095,Z4960,Z1095,Z1095⟩,⟨Z2219,(R (R Z5689 u112 112) u120 120),Z2219,Z2219⟩,⟨(R u57 Z3106 57),(R Z6833 u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z593,Z4302,Z7479,Z593⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5098 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z5992 u34 34) u98 98),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3276,Z6923,Z3276,Z3276⟩⟩,⟨⟨(R Z720 u94 94),Z4472,(R Z7722 u94 94),(R Z720 u94 94)⟩,⟨Z1487,(R Z5307 u120 120),Z1487,Z1487⟩,⟨Z2647,(R (R Z6364 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3495,Z7033,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R (R Z7217 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z930,(R Z4696 u120 120),Z930,Z930⟩,⟨(R u100 Z1853 100),Z5462,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2944 121),(R (R Z6754 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z475,Z4166,Z7377,Z475⟩,⟨Z1112,Z5011,Z1112,Z1112⟩,⟨Z2252,(R Z5736 u112 112),Z2252,Z2252⟩,⟨Z3179,Z6855,Z3179,Z3179⟩⟩,⟨⟨Z621,Z4346,(R (R Z7529 u34 34) u98 98),Z621⟩,⟨(R Z1358 u94 94),Z5139,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2461 u40 40),Z6050,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z6948 u94 94),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z770,Z4522,(R (R Z7752 u34 34) u98 98),Z770⟩,⟨Z1511,(R Z5345 u112 112),Z1511,Z1511⟩,⟨(R u100 Z2683 100),(R (R Z6534 u34 34) u98 98),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3574,Z7065,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R Z7121 u94 94),(R u1 Z10 1)⟩,⟨(R Z801 u8 8),Z4602,Z7784,(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),Z5371,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2815,(R (R Z6566 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4052,Z7273,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1002 24),Z4908,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2117,(R Z5567 u112 112),Z2117,Z2117⟩,⟨(R u121 Z2980 121),Z6780,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z510,(R Z4226 u112 112),(R (R Z7413 u34 34) u98 98),Z510⟩,⟨Z1187,Z5062,Z1187,Z1187⟩,⟨Z2342,(R Z5820 u112 112),Z2342,Z2342⟩,⟨Z3219,Z6886,Z3219,Z3219⟩⟩,⟨⟨Z675,(R Z4396 u112 112),Z7616,Z675⟩,⟨(R u27 Z1395 27),Z5193,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2585,Z6146,Z2585,Z2585⟩,⟨Z3382,(R Z6989 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,Z7164,(R u65 Z32 65)⟩,⟨(R u65 Z862 65),(R Z4636 u120 120),Z7843,(R u65 Z862 65)⟩,⟨Z1622,Z5403,Z1622,Z1622⟩,⟨(R u24 Z2874 24),Z6690,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4096 u112 112),Z7301,(R u72 Z331 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4944,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z2168 u98 98),(R (R Z5634 u112 112) u120 120),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3077,(R Z6807 u94 94),Z3077,Z3077⟩⟩,⟨⟨Z565,Z4270,(R (R Z7451 u34 34) u98 98),Z565⟩,⟨(R u24 Z1210 24),Z5083,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2392,(R Z5869 u120 120),Z2392,Z2392⟩,⟨Z3264,Z6908,Z3264,Z3264⟩⟩,⟨⟨Z691,(R Z4444 u112 112),(R (R (R Z7695 u34 34) u94 94) u98 98),Z691⟩,⟨(R u91 Z1427 91),(R Z5228 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2623,Z6267,Z2623,Z2623⟩,⟨Z3441,Z7018,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7195,Z88⟩,⟨Z914,(R Z4672 u112 112),Z914,Z914⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z5432,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2932 121),Z6734,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4136,(R (R Z7353 u34 34) u98 98),(R u65 Z434 65)⟩,⟨(R u24 Z1099 24),Z4968,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2223,Z5699,Z2223,Z2223⟩,⟨(R u121 Z3137 121),(R (R Z6839 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z603,Z4312,Z7495,Z603⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5111 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2439,Z6010,Z2439,Z2439⟩,⟨Z3280,Z6928,Z3280,Z3280⟩⟩,⟨⟨Z724,Z4490,(R Z7731 u94 94),Z724⟩,⟨(R Z1498 u94 94),Z5314,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2652,(R (R Z6410 u34 34) u98 98),Z2652,Z2652⟩,⟨Z3524,Z7040,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7224,Z141⟩,⟨Z934,Z4708,Z934,Z934⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5481 u112 112),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u57 Z2948 57),Z6761,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z481,(R Z4176 u120 120),Z7381,Z481⟩,⟨Z1131,Z5026,Z1131,Z1131⟩,⟨(R u100 Z2263 100),(R Z5743 u120 120),(R u100 Z2263 100),(R u100 Z2263 100)⟩,⟨Z3183,Z6866,Z3183,Z3183⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4356 u120 120),(R (R (R Z7578 u34 34) u94 94) u98 98),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1378 91),Z5145,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2523 121),(R (R Z6062 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3326,Z6954,Z3326,Z3326⟩⟩,⟨⟨Z774,Z4530,(R (R Z7756 u34 34) u98 98),Z774⟩,⟨Z1515,Z5350,Z1515,Z1515⟩,⟨(R u100 Z2693 100),(R (R Z6543 u34 34) u98 98),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3591,(R Z7071 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R (R Z7130 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z806,Z4610,Z7820,Z806⟩,⟨(R u91 Z1586 91),Z5387,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2831 u39 39),Z6590,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u38 Z267 38),Z4060,Z7278,(R u38 Z267 38)⟩,⟨Z1019,Z4913,Z1019,Z1019⟩,⟨Z2140,(R Z5581 u120 120),Z2140,Z2140⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6787,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4238 u120 120),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u27 Z522 27)⟩,⟨Z1193,Z5067,Z1193,Z1193⟩,⟨Z2361,(R (R Z5847 u112 112) u120 120),Z2361,Z2361⟩,⟨Z3239,Z6892,Z3239,Z3239⟩⟩,⟨⟨Z679,(R Z4406 u120 120),Z7623,Z679⟩,⟨(R u27 Z1399 27),Z5202,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2592 u98 98),Z6162,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3388,(R (R Z6995 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z7174,(R u1 Z36 1)⟩,⟨Z883,Z4644,Z883,Z883⟩,⟨Z1651,(R Z5408 u120 120),Z1651,Z1651⟩,⟨(R u57 Z2915 57),Z6717,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4106 u120 120),(R Z7309 u94 94),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1069,(R Z4948 u120 120),Z1069,Z1069⟩,⟨Z2181,(R Z5648 u120 120),Z2181,Z2181⟩,⟨Z3095,Z6813,Z3095,Z3095⟩⟩,⟨⟨Z582,Z4284,Z7468,Z582⟩,⟨(R u24 Z1219 24),Z5087,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2406 u39 39) u45 45),Z5954,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3268,Z6913,Z3268,Z3268⟩⟩,⟨⟨Z702,(R Z4454 u120 120),(R Z7712 u94 94),Z702⟩,⟨Z1447,(R Z5254 u120 120),Z1447,Z1447⟩,⟨Z2633,(R (R Z6310 u34 34) u98 98),Z2633,Z2633⟩,⟨Z3447,Z7022,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,Z7200,(R u1 Z100 1)⟩,⟨Z921,(R Z4680 u120 120),Z921,Z921⟩,⟨(R u100 Z1800 100),Z5443,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u121 Z2936 121),Z6742,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4144,(R (R Z7358 u34 34) u98 98),(R u65 Z450 65)⟩,⟨Z1104,Z4989,Z1104,Z1104⟩,⟨Z2229,Z5705,Z2229,Z2229⟩,⟨(R u121 Z3150 121),(R (R Z6844 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z610,Z4324,(R Z7518 u94 94),Z610⟩,⟨Z1328,(R Z5123 u120 120),Z1328,Z1328⟩,⟨Z2447,Z6018,Z2447,Z2447⟩,⟨Z3284,(R Z6935 u94 94),Z3284,Z3284⟩⟩,⟨⟨Z739,(R Z4500 u120 120),(R (R Z7737 u34 34) u98 98),Z739⟩,⟨Z1503,Z5321,Z1503,Z1503⟩,⟨Z2660,(R (R (R Z6494 u34 34) u94 94) u98 98),Z2660,Z2660⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3873,(R Z7244 u94 94),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z967 91),(R Z4716 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),(R Z5492 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2952 57),Z6766,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z492,Z4184,Z7385,Z492⟩,⟨(R Z1144 u88 88),(R Z5039 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u101 Z2304 101),Z5750,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,Z6870,Z3192,Z3192⟩⟩,⟨⟨Z654,Z4364,(R (R Z7590 u34 34) u98 98),Z654⟩,⟨(R u91 Z1382 91),Z5171,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2552,Z6076,Z2552,Z2552⟩,⟨Z3341,Z6962,Z3341,Z3341⟩⟩,⟨⟨Z778,(R Z4540 u120 120),(R (R Z7760 u34 34) u98 98),Z778⟩,⟨Z1519,(R Z5356 u112 112),Z1519,Z1519⟩,⟨Z2766,(R (R Z6548 u34 34) u98 98),Z2766,Z2766⟩,⟨Z3603,Z7078,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R (R Z7134 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R u72 Z814 72),Z4618,Z7827,(R u72 Z814 72)⟩,⟨(R u91 Z1596 91),(R Z5393 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),Z6634,(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u72 Z287 72),Z4068,Z7283,(R u72 Z287 72)⟩,⟨(R Z1037 u88 88),Z4921,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2147,(R Z5594 u120 120),Z2147,Z2147⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6796 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4252,(R Z7440 u94 94),(R u91 Z546 91)⟩,⟨(R Z1197 u88 88),Z5072,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z5851 u112 112),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3251,Z6898,Z3251,Z3251⟩⟩,⟨⟨Z683,Z4420,Z7630,Z683⟩,⟨(R u27 Z1403 27),Z5208,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2597,(R (R Z6196 u34 34) u98 98),Z2597,Z2597⟩,⟨Z3415,(R (R Z6999 u34 34) u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,Z7181,(R u1 Z41 1)⟩,⟨Z901,(R Z4656 u112 112),Z901,Z901⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5413 u120 120),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u57 Z2921 57),Z6722,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4114,Z7326,(R u104 (R u72 Z392 72) 104)⟩,⟨(R Z1091 u117 117),Z4954,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨Z2197,Z5661,Z2197,Z2197⟩,⟨Z3101,Z6817,Z3101,Z3101⟩⟩,⟨⟨Z589,Z4292,Z7472,Z589⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5093,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2427,Z5974,Z2427,Z2427⟩,⟨Z3272,Z6917,Z3272,Z3272⟩⟩,⟨⟨Z712,Z4462,(R Z7716 u94 94),Z712⟩,⟨Z1461,(R (R Z5294 u112 112) u120 120),Z1461,Z1461⟩,⟨Z2642,Z6324,Z2642,Z2642⟩,⟨Z3472,Z7027,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,Z7209,(R u65 Z117 65)⟩,⟨Z926,Z4688,Z926,Z926⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5456,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u121 Z2940 121),Z6748,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z463,Z4156,Z7363,Z463⟩,⟨(R u24 Z1108 24),Z5004,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2236,(R Z5728 u120 120),Z2236,Z2236⟩,⟨Z3173,Z6851,Z3173,Z3173⟩⟩,⟨⟨Z615,Z4336,(R (R Z7525 u34 34) u98 98),Z615⟩,⟨Z1347,(R Z5131 u112 112),Z1347,Z1347⟩,⟨(R Z2456 u40 40),Z6035,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3297,Z6940,Z3297,Z3297⟩⟩,⟨⟨Z757,Z4510,(R (R Z7748 u34 34) u98 98),Z757⟩,⟨Z1507,(R Z5336 u120 120),Z1507,Z1507⟩,⟨Z2675,(R Z6508 u94 94),Z2675,Z2675⟩,⟨Z3566,(R Z7057 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z175,Z3879,(R (R Z7251 u34 34) u98 98),Z175⟩,⟨(R u91 Z979 91),Z4724,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z5503 u120 120),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u57 Z2956 57),Z6772,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z499,Z4194,Z7389,Z499⟩,⟨Z1148,Z5048,Z1148,Z1148⟩,⟨(R u101 Z2313 101),Z5793,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3201,Z6874,Z3201,Z3201⟩⟩,⟨⟨Z666,Z4376,(R (R Z7594 u34 34) u98 98),Z666⟩,⟨(R u91 Z1387 91),(R Z5179 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2565 u34 34),Z6100,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3355,Z6967,Z3355,Z3355⟩⟩,⟨⟨Z784,Z4548,(R (R Z7764 u34 34) u98 98),Z784⟩,⟨Z1524,Z5361,Z1524,Z1524⟩,⟨Z2797,(R (R Z6554 u34 34) u98 98),Z2797,Z2797⟩,⟨Z3616,(R (R Z7085 u34 34) u98 98),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7100,(R u1 Z5 1)⟩,⟨Z796,(R Z4596 u112 112),Z7776,Z796⟩,⟨(R u27 Z1560 27),Z5367,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2806,(R (R Z6561 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3886,(R (R Z7256 u34 34) u98 98),(R u100 (R u72 Z186 72) 100)⟩,⟨Z993,Z4905,Z993,Z993⟩,⟨(R u121 Z2106 121),Z5534,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2977 121),Z6777,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z507,Z4212,Z7397,Z507⟩,⟨Z1162,Z5059,Z1162,Z1162⟩,⟨Z2325,(R Z5813 u120 120),Z2325,Z2325⟩,⟨(R Z3209 u94 94),Z6880,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z672,Z4390,Z7613,Z672⟩,⟨(R u91 Z1392 91),(R Z5188 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2578,Z6134,Z2578,Z2578⟩,⟨Z3375,(R Z6986 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7153,(R u65 Z29 65)⟩,⟨Z830,Z4628,Z7838,Z830⟩,⟨(R u24 Z1617 24),(R Z5400 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u24 Z2866 24),Z6654,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4088,(R Z7296 u94 94),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1044,Z4934,Z1044,Z1044⟩,⟨(R Z2164 u98 98),(R Z5601 u112 112),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z3074,Z6803,Z3074,Z3074⟩⟩,⟨⟨(R u91 Z557 91),Z4264,(R (R Z7448 u34 34) u98 98),(R u91 Z557 91)⟩,⟨(R u24 Z1205 24),Z5079,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2382,(R Z5859 u120 120),Z2382,Z2382⟩,⟨Z3260,Z6904,Z3260,Z3260⟩⟩,⟨⟨Z688,Z4436,(R (R (R Z7692 u34 34) u94 94) u98 98),Z688⟩,⟨(R u91 Z1424 91),Z5221,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2613,(R Z6251 u94 94),Z2613,Z2613⟩,⟨Z3436,Z7006,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,Z7187,(R u65 Z67 65)⟩,⟨Z909,(R Z4666 u112 112),Z909,Z909⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5420,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2929 57),Z6731,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4128,(R Z7349 u94 94),(R u1 Z411 1)⟩,⟨(R u24 Z1096 24),(R Z4962 u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2220,(R Z5691 u112 112),Z2220,Z2220⟩,⟨(R u57 Z3112 57),(R Z6835 u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z595,Z4304,(R Z7490 u94 94),Z595⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5100,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2434 u103 103),Z5996,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3277,Z6925,Z3277,Z3277⟩⟩,⟨⟨(R Z721 u94 94),Z4478,(R Z7726 u94 94),(R Z721 u94 94)⟩,⟨(R Z1494 u94 94),(R Z5308 u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2648,Z6374,Z2648,Z2648⟩,⟨Z3512,Z7035,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,Z7220,(R u65 Z129 65)⟩,⟨Z931,Z4700,Z931,Z931⟩,⟨(R u100 Z1854 100),(R Z5474 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2945 121),Z6757,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z478,Z4168,Z7378,Z478⟩,⟨Z1115,Z5021,Z1115,Z1115⟩,⟨Z2253,(R Z5737 u112 112),Z2253,Z2253⟩,⟨Z3180,Z6863,Z3180,Z3180⟩⟩,⟨⟨Z630,Z4348,(R (R Z7530 u34 34) u98 98),Z630⟩,⟨(R u27 Z1365 27),Z5140,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2488,Z6052,Z2488,Z2488⟩,⟨(R (R Z3315 u112 112) u120 120),(R (R Z6949 u34 34) u98 98),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨Z771,Z4524,(R (R Z7753 u34 34) u98 98),Z771⟩,⟨Z1512,Z5347,Z1512,Z1512⟩,⟨(R u100 Z2687 100),(R (R Z6536 u34 34) u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3577,Z7067,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R Z7122 u94 94),(R u1 Z15 1)⟩,⟨(R Z802 u8 8),Z4604,Z7788,(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),Z5372,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2824,(R (R Z6568 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4054,Z7274,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1005,Z4909,Z1005,Z1005⟩,⟨Z2130,(R (R Z5568 u112 112) u120 120),Z2130,Z2130⟩,⟨(R u121 Z2981 121),(R Z6782 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z511,(R Z4228 u112 112),Z7416,Z511⟩,⟨Z1188,Z5064,Z1188,Z1188⟩,⟨Z2345,(R (R Z5839 u112 112) u120 120),Z2345,Z2345⟩,⟨Z3233,Z6887,Z3233,Z3233⟩⟩,⟨⟨Z676,Z4398,Z7617,Z676⟩,⟨(R u27 Z1396 27),Z5194,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2588 u98 98),Z6150,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3384,(R Z6991 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,Z7166,(R u65 Z33 65)⟩,⟨(R u65 Z866 65),Z4638,Z7845,(R u65 Z866 65)⟩,⟨(R u24 Z1626 24),(R Z5404 u120 120),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u24 Z2877 24),Z6713,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u72 Z334 72),Z4098,Z7302,(R u72 Z334 72)⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4945 u112 112),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z2169 u98 98),(R Z5636 u112 112),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z3089,(R (R Z6808 u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨Z576,Z4272,(R (R Z7452 u34 34) u98 98),Z576⟩,⟨(R u24 Z1212 24),(R Z5084 u120 120),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2401,(R Z5870 u120 120),Z2401,Z2401⟩,⟨Z3265,Z6910,Z3265,Z3265⟩⟩,⟨⟨Z698,Z4446,(R (R (R Z7696 u34 34) u94 94) u98 98),Z698⟩,⟨(R u91 Z1428 91),(R Z5231 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2626,Z6268,Z2626,Z2626⟩,⟨Z3443,Z7019,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,Z7196,(R u1 Z89 1)⟩,⟨Z916,Z4674,Z916,Z916⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z5437,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2933 121),Z6735,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4138,(R (R Z7355 u34 34) u98 98),(R u65 Z437 65)⟩,⟨Z1100,(R Z4975 u120 120),Z1100,Z1100⟩,⟨Z2224,(R Z5702 u120 120),Z2224,Z2224⟩,⟨(R u121 Z3138 121),(R (R Z6841 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z604,Z4316,(R (R (R Z7512 u34 34) u94 94) u98 98),Z604⟩,⟨Z1307,Z5115,Z1307,Z1307⟩,⟨Z2441,Z6012,Z2441,Z2441⟩,⟨Z3281,Z6929,Z3281,Z3281⟩⟩,⟨⟨Z726,Z4492,(R (R Z7734 u34 34) u98 98),Z726⟩,⟨Z1499,Z5315,Z1499,Z1499⟩,⟨Z2654,Z6421,Z2654,Z2654⟩,⟨Z3545,(R (R Z7043 u34 34) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3864,(R (R (R Z7238 u34 34) u94 94) u98 98),(R Z162 u8 8)⟩,⟨Z935,(R Z4710 u120 120),Z935,Z935⟩,⟨(R u100 Z1864 100),Z5487,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2949 57),Z6762,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z488,Z4178,Z7382,Z488⟩,⟨Z1140,(R Z5029 u112 112),Z1140,Z1140⟩,⟨(R u100 Z2264 100),(R Z5747 u120 120),(R u100 Z2264 100),(R u100 Z2264 100)⟩,⟨Z3184,Z6867,Z3184,Z3184⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4358,(R Z7581 u94 94),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1379 91),Z5146,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2529 121),(R (R Z6064 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3331,Z6955,Z3331,Z3331⟩⟩,⟨⟨Z775,Z4532,(R (R Z7757 u34 34) u98 98),Z775⟩,⟨Z1516,Z5351,Z1516,Z1516⟩,⟨(R Z2695 u120 120),(R (R Z6544 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3598,(R (R Z7072 u34 34) u98 98),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R (R Z7131 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u72 Z808 72),Z4612,Z7821,(R u72 Z808 72)⟩,⟨(R u91 Z1590 91),Z5388,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2850,Z6598,Z2850,Z2850⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4062,Z7279,(R (R Z268 u5 5) u8 8)⟩,⟨Z1030,(R Z4914 u112 112),Z1030,Z1030⟩,⟨(R Z2141 u34 34),(R Z5583 u120 120),(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6788,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4240 u120 120),(R Z7437 u94 94),(R u27 Z531 27)⟩,⟨Z1194,(R Z5069 u120 120),Z1194,Z1194⟩,⟨Z2362,(R (R Z5848 u112 112) u120 120),Z2362,Z2362⟩,⟨Z3240,Z6894,Z3240,Z3240⟩⟩,⟨⟨Z680,(R Z4408 u120 120),Z7624,Z680⟩,⟨(R u27 Z1400 27),Z5203,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2593 u98 98),Z6166,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3390,(R (R Z6996 u34 34) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7175,(R u1 Z37 1)⟩,⟨Z894,Z4648,Z894,Z894⟩,⟨(R (R Z1653 u88 88) u94 94),Z5409,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u57 Z2916 57),Z6718,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4108 u120 120),(R (R Z7310 u34 34) u98 98),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1070,Z4949,Z1070,Z1070⟩,⟨Z2188,(R Z5649 u120 120),Z2188,Z2188⟩,⟨Z3097,Z6814,Z3097,Z3097⟩⟩,⟨⟨Z583,(R Z4286 u112 112),Z7469,Z583⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5089,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2420,Z5958,Z2420,Z2420⟩,⟨Z3269,Z6914,Z3269,Z3269⟩⟩,⟨⟨Z704,(R Z4456 u120 120),(R Z7713 u94 94),Z704⟩,⟨Z1450,(R Z5261 u112 112),Z1450,Z1450⟩,⟨Z2636,(R (R Z6312 u34 34) u98 98),Z2636,Z2636⟩,⟨Z3469,Z7023,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R Z7204 u94 94),(R u1 Z101 1)⟩,⟨Z922,Z4682,Z922,Z922⟩,⟨(R u100 Z1801 100),(R Z5450 u120 120),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u121 Z2937 121),Z6743,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z455,Z4146,(R (R Z7359 u34 34) u98 98),Z455⟩,⟨Z1105,(R Z4998 u120 120),Z1105,Z1105⟩,⟨Z2230,(R Z5718 u112 112),Z2230,Z2230⟩,⟨(R Z3155 u117 117),(R (R Z6845 u34 34) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z612,Z4326,(R Z7519 u94 94),Z612⟩,⟨Z1329,Z5124,Z1329,Z1329⟩,⟨Z2448,Z6026,Z2448,Z2448⟩,⟨Z3288,(R (R Z6936 u34 34) u98 98),Z3288,Z3288⟩⟩,⟨⟨Z751,Z4502,(R (R Z7738 u34 34) u98 98),Z751⟩,⟨Z1504,(R Z5323 u120 120),Z1504,Z1504⟩,⟨Z2662,(R (R (R Z6496 u34 34) u94 94) u98 98),Z2662,Z2662⟩,⟨Z3551,Z7053,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3874,(R Z7247 u94 94),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z971 91),(R Z4718 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117),(R Z5493 u112 112),(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117),(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z2953 57),(R Z6768 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z495,Z4188,Z7386,Z495⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5040 u112 112),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u101 Z2307 101),Z5751,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3195,Z6871,Z3195,Z3195⟩⟩,⟨⟨Z660,Z4368,(R (R Z7591 u34 34) u98 98),Z660⟩,⟨(R u91 Z1383 91),(R (R Z5174 u112 112) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2554,Z6080,Z2554,Z2554⟩,⟨Z3351,Z6964,Z3351,Z3351⟩⟩,⟨⟨Z780,Z4542,(R (R Z7761 u34 34) u98 98),Z780⟩,⟨Z1520,Z5358,Z1520,Z1520⟩,⟨Z2768,(R (R Z6550 u34 34) u98 98),Z2768,Z2768⟩,⟨Z3613,Z7079,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R (R Z7135 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z815,Z4620,Z7830,Z815⟩,⟨(R u91 Z1597 91),Z5394,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2858 u103 103) u117 117),Z6636,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R Z298 u102 102),Z4072,Z7285,(R Z298 u102 102)⟩,⟨(R Z1038 u88 88),Z4922,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2150,Z5595,Z2150,Z2150⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6797,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4254,(R Z7443 u94 94),(R u91 Z548 91)⟩,⟨(R Z1198 u88 88),Z5073,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z5852 u112 112),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3252,Z6900,Z3252,Z3252⟩⟩,⟨⟨Z684,Z4422,Z7631,Z684⟩,⟨(R u27 Z1404 27),Z5211,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2600,Z6206,Z2600,Z2600⟩,⟨Z3417,(R (R Z7000 u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,Z7182,(R u1 Z43 1)⟩,⟨Z904,(R (R Z4658 u112 112) u120 120),Z904,Z904⟩,⟨(R Z1657 u88 88),(R Z5414 u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u57 Z2923 57),Z6725,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4116,Z7330,(R u104 (R u72 Z394 72) 104)⟩,⟨(R Z1092 u117 117),Z4955,(R Z1092 u117 117),(R Z1092 u117 117)⟩,⟨Z2201,Z5672,Z2201,Z2201⟩,⟨Z3102,(R (R (R Z6829 u34 34) u94 94) u98 98),Z3102,Z3102⟩⟩,⟨⟨Z590,Z4296,Z7474,Z590⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5094,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R (R Z2429 u103 103) u112 112),Z5978,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3273,Z6918,Z3273,Z3273⟩⟩,⟨⟨Z715,Z4464,(R Z7717 u94 94),Z715⟩,⟨Z1467,(R Z5299 u120 120),Z1467,Z1467⟩,⟨Z2644,Z6334,Z2644,Z2644⟩,⟨Z3489,Z7028,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,Z7210,(R u65 Z118 65)⟩,⟨Z927,Z4690,Z927,Z927⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5457 u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u121 Z2941 121),Z6750,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z469,Z4158,Z7364,Z469⟩,⟨(R u24 Z1109 24),(R Z5005 u112 112),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2239,(R Z5732 u112 112),Z2239,Z2239⟩,⟨Z3174,Z6852,Z3174,Z3174⟩⟩,⟨⟨Z616,Z4340,(R (R Z7526 u34 34) u98 98),Z616⟩,⟨Z1353,(R Z5134 u120 120),Z1353,Z1353⟩,⟨Z2458,Z6036,Z2458,Z2458⟩,⟨Z3303,Z6941,Z3303,Z3303⟩⟩,⟨⟨Z760,Z4512,(R (R Z7749 u34 34) u98 98),Z760⟩,⟨Z1508,Z5340,Z1508,Z1508⟩,⟨(R u100 Z2676 100),(R Z6518 u94 94),(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3569,(R (R Z7058 u34 34) u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3880,(R (R Z7252 u34 34) u98 98),(R u72 Z179 72)⟩,⟨(R u91 Z980 91),Z4726,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2067 57),(R Z5504 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2973 121),Z6773,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z500,Z4198,Z7390,Z500⟩,⟨(R u24 Z1151 24),(R Z5051 u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u101 Z2316 101),(R Z5796 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3205,Z6875,Z3205,Z3205⟩⟩,⟨⟨Z668,Z4378,(R (R Z7595 u34 34) u98 98),Z668⟩,⟨(R u91 Z1388 91),Z5180,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2567 u34 34),Z6106,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3357,Z6970,Z3357,Z3357⟩⟩,⟨⟨Z787,Z4550,(R (R Z7765 u34 34) u98 98),Z787⟩,⟨Z1525,Z5362,Z1525,Z1525⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z6555 u34 34) u98 98),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨Z3618,Z7089,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z7101,(R u1 Z6 1)⟩,⟨(R Z798 u8 8),Z4598,Z7777,(R Z798 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5369 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2811,(R (R Z6562 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨(R u100 Z187 100),Z3891,Z7262,(R u100 Z187 100)⟩,⟨Z999,Z4906,Z999,Z999⟩,⟨(R u121 Z2109 121),(R Z5535 u112 112),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2978 121),Z6778,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z508,Z4218,(R (R Z7401 u34 34) u98 98),Z508⟩,⟨Z1164,Z5060,Z1164,Z1164⟩,⟨Z2329,(R Z5818 u112 112),Z2329,Z2329⟩,⟨(R Z3210 u94 94),Z6884,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z673,Z4392,Z7614,Z673⟩,⟨(R u91 Z1393 91),(R Z5189 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2580,Z6142,Z2580,Z2580⟩,⟨Z3376,(R Z6987 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7157,(R u65 Z30 65)⟩,⟨(R u1 Z836 1),Z4632,Z7839,(R u1 Z836 1)⟩,⟨(R u24 Z1620 24),(R Z5401 u112 112),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u24 Z2868 24),Z6674,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4092,(R (R Z7297 u34 34) u98 98),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1053,Z4939,Z1053,Z1053⟩,⟨(R Z2165 u98 98),(R Z5604 u120 120),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z3075,Z6804,Z3075,Z3075⟩⟩,⟨⟨(R u91 Z558 91),Z4266,(R (R Z7449 u34 34) u98 98),(R u91 Z558 91)⟩,⟨(R u24 Z1206 24),(R Z5081 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2388,(R Z5863 u120 120),Z2388,Z2388⟩,⟨Z3262,(R Z6906 u94 94),Z3262,Z3262⟩⟩,⟨⟨Z689,Z4440,(R (R (R Z7693 u34 34) u94 94) u98 98),Z689⟩,⟨(R u91 Z1425 91),Z5224,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2616,(R (R Z6254 u34 34) u98 98),Z2616,Z2616⟩,⟨Z3437,Z7008,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R Z7191 u94 94),(R u65 Z69 65)⟩,⟨Z910,(R Z4668 u112 112),Z910,Z910⟩,⟨Z1765,(R Z5424 u112 112),Z1765,Z1765⟩,⟨(R u121 Z2930 121),Z6732,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4130,(R Z7351 u94 94),(R u1 Z417 1)⟩,⟨(R u24 Z1097 24),Z4963,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2221,(R Z5694 u120 120),Z2221,Z2221⟩,⟨(R u57 Z3118 57),(R Z6836 u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z598,Z4306,(R (R Z7491 u34 34) u98 98),Z598⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5102,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2436,Z6002,Z2436,Z2436⟩,⟨Z3278,Z6926,Z3278,Z3278⟩⟩,⟨⟨(R Z722 u94 94),(R Z4486 u112 112),(R Z7727 u94 94),(R Z722 u94 94)⟩,⟨(R Z1495 u94 94),(R Z5309 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2649,Z6376,Z2649,Z2649⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,Z7221,(R u65 Z130 65)⟩,⟨Z932,Z4702,Z932,Z932⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5478,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2946,Z6758,Z2946,Z2946⟩⟩,⟨⟨Z479,Z4172,Z7379,Z479⟩,⟨Z1127,(R Z5022 u112 112),Z1127,Z1127⟩,⟨(R u100 Z2257 100),(R Z5739 u120 120),(R u100 Z2257 100),(R u100 Z2257 100)⟩,⟨Z3181,Z6864,Z3181,Z3181⟩⟩,⟨⟨(R Z639 u5 5),Z4352,Z7547,(R Z639 u5 5)⟩,⟨(R u27 Z1372 27),(R Z5141 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u57 Z2490 57),(R Z6058 u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6952,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z772,(R Z4526 u112 112),(R (R Z7754 u34 34) u98 98),Z772⟩,⟨Z1513,(R Z5348 u120 120),Z1513,Z1513⟩,⟨Z2688,(R (R Z6541 u34 34) u98 98),Z2688,Z2688⟩,⟨Z3579,Z7068,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3707,(R Z7127 u94 94),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z803 u8 8),(R Z4606 u120 120),Z7794,(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z5382,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2829 u39 39) u53 53),Z6582,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z4056,Z7275,(R u101 (R u65 Z239 65) 101)⟩,⟨(R u24 Z1008 24),Z4910,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2138 u34 34),(R Z5569 u112 112),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u121 Z2982 121),(R (R Z6783 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z512,Z4230,Z7418,Z512⟩,⟨Z1189,Z5065,Z1189,Z1189⟩,⟨Z2348,(R Z5842 u112 112),Z2348,Z2348⟩,⟨Z3234,(R Z6890 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z677,Z4400,Z7619,Z677⟩,⟨(R u27 Z1397 27),Z5197,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2590 u98 98),Z6154,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3385,(R (R Z6992 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7167,(R u65 Z34 65)⟩,⟨(R u65 Z868 65),Z4640,Z7846,(R u65 Z868 65)⟩,⟨Z1629,Z5405,Z1629,Z1629⟩,⟨(R Z2880 u40 40),Z6714,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z352 u103 103),Z4100,Z7303,(R Z352 u103 103)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4946,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2170,Z5644,Z2170,Z2170⟩,⟨Z3090,Z6809,Z3090,Z3090⟩⟩,⟨⟨Z578,Z4278,Z7454,Z578⟩,⟨(R u24 Z1214 24),Z5085,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z5871 u120 120),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3266,Z6911,Z3266,Z3266⟩⟩,⟨⟨Z699,Z4448,(R Z7698 u94 94),Z699⟩,⟨(R u91 Z1429 91),(R Z5243 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2627,Z6274,Z2627,Z2627⟩,⟨Z3445,Z7020,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,Z7197,(R u1 Z92 1)⟩,⟨Z918,Z4676,Z918,Z918⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z5439 u120 120),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u121 Z2934 121),(R Z6737 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R (R Z7356 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1101,Z4980,Z1101,Z1101⟩,⟨Z2226,(R Z5703 u120 120),Z2226,Z2226⟩,⟨(R u121 Z3143 121),(R (R Z6842 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z605,Z4320,(R Z7515 u94 94),Z605⟩,⟨Z1324,Z5116,Z1324,Z1324⟩,⟨Z2442,Z6014,Z2442,Z2442⟩,⟨Z3282,Z6930,Z3282,Z3282⟩⟩,⟨⟨Z728,Z4496,(R (R Z7735 u34 34) u98 98),Z728⟩,⟨Z1501,Z5316,Z1501,Z1501⟩,⟨Z2656,Z6423,Z2656,Z2656⟩,⟨Z3546,Z7046,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3866,(R Z7241 u94 94),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z941 27),(R Z4712 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u100 (R Z1868 u98 98) 100),(R (R Z5490 u112 112) u120 120),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u57 Z2950 57),Z6763,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z489,Z4180,Z7383,Z489⟩,⟨(R (R Z1142 u88 88) u94 94),Z5033,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u100 Z2269 100),(R Z5748 u120 120),(R u100 Z2269 100),(R u100 Z2269 100)⟩,⟨Z3186,Z6868,Z3186,Z3186⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4360,(R Z7584 u94 94),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1380 91),(R Z5161 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2537 u117 117),Z6066,(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3337,Z6956,Z3337,Z3337⟩⟩,⟨⟨Z776,Z4536,(R (R Z7758 u34 34) u98 98),Z776⟩,⟨Z1517,Z5352,Z1517,Z1517⟩,⟨Z2753,(R (R Z6545 u34 34) u98 98),Z2753,Z2753⟩,⟨Z3599,Z7075,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R (R Z7132 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z809,Z4614,Z7823,Z809⟩,⟨(R u91 Z1591 91),Z5389,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),Z6630,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4064,Z7281,(R u72 Z284 72)⟩,⟨Z1031,(R Z4917 u120 120),Z1031,Z1031⟩,⟨(R Z2143 u34 34),Z5587,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6789,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4242,(R Z7438 u94 94),(R u91 Z541 91)⟩,⟨(R Z1195 u88 88),Z5070,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2365,(R (R Z5849 u112 112) u120 120),Z2365,Z2365⟩,⟨Z3245,Z6896,Z3245,Z3245⟩⟩,⟨⟨Z681,Z4410,Z7625,Z681⟩,⟨(R u27 Z1401 27),(R Z5204 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2594,(R Z6191 u94 94),Z2594,Z2594⟩,⟨Z3412,(R (R Z6997 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R Z7177 u94 94),(R u1 Z38 1)⟩,⟨Z896,(R Z4650 u112 112),Z896,Z896⟩,⟨(R (R Z1654 u88 88) u94 94),Z5410,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u57 Z2917 57),(R Z6720 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4110,Z7313,(R u104 (R u72 Z388 72) 104)⟩,⟨Z1073,Z4951,Z1073,Z1073⟩,⟨Z2193,(R Z5656 u112 112),Z2193,Z2193⟩,⟨Z3099,Z6815,Z3099,Z3099⟩⟩,⟨⟨Z587,(R Z4288 u112 112),Z7470,Z587⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5090,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2421,Z5966,Z2421,Z2421⟩,⟨Z3270,Z6915,Z3270,Z3270⟩⟩,⟨⟨Z706,Z4458,(R Z7714 u94 94),Z706⟩,⟨Z1455,(R Z5264 u120 120),Z1455,Z1455⟩,⟨Z2639,Z6314,Z2639,Z2639⟩,⟨Z3470,Z7025,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R (R Z7205 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z924,Z4684,Z924,Z924⟩,⟨Z1811,Z5452,Z1811,Z1811⟩,⟨(R u121 Z2938 121),Z6745,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z459,Z4148,(R (R Z7360 u34 34) u98 98),Z459⟩,⟨(R u24 Z1106 24),Z4999,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2233,(R Z5721 u120 120),Z2233,Z2233⟩,⟨Z3158,(R (R Z6846 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z613,Z4328,(R (R Z7522 u34 34) u98 98),Z613⟩,⟨Z1330,Z5125,Z1330,Z1330⟩,⟨Z2451,Z6030,Z2451,Z2451⟩,⟨Z3291,Z6937,Z3291,Z3291⟩⟩,⟨⟨Z753,Z4506,(R (R Z7739 u34 34) u98 98),Z753⟩,⟨Z1505,Z5324,Z1505,Z1505⟩,⟨Z2665,(R Z6506 u94 94),Z2665,Z2665⟩,⟨Z3563,Z7054,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3875,(R (R Z7248 u34 34) u98 98),(R u72 Z172 72)⟩,⟨(R u91 Z973 91),(R Z4720 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z5495 u120 120),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u57 Z2954 57),(R (R Z6769 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z497,Z4190,Z7387,Z497⟩,⟨(R Z1146 u94 94),(R Z5041 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u101 Z2310 101),Z5752,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3196,Z6872,Z3196,Z3196⟩⟩,⟨⟨Z663,Z4372,(R (R Z7592 u34 34) u98 98),Z663⟩,⟨(R u91 Z1384 91),(R Z5175 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2562 u34 34),Z6082,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨Z781,Z4544,(R (R Z7762 u34 34) u98 98),Z781⟩,⟨Z1521,(R Z5359 u120 120),Z1521,Z1521⟩,⟨Z2771,(R (R Z6552 u34 34) u98 98),Z2771,Z2771⟩,⟨Z3614,Z7082,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3743,(R (R Z7136 u34 34) u98 98),(R u65 Z26 65)⟩,⟨(R u72 Z817 72),(R Z4622 u112 112),Z7831,(R u72 Z817 72)⟩,⟨(R u91 Z1598 91),(R Z5397 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2860,Z6638,Z2860,Z2860⟩⟩,⟨⟨Z300,Z4078,Z7287,Z300⟩,⟨(R Z1040 u88 88),Z4926,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2155,Z5596,Z2155,Z2155⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6799,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4256,(R (R Z7444 u34 34) u98 98),(R u91 Z550 91)⟩,⟨(R Z1199 u88 88),Z5074,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z5853 u120 120),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3257,Z6901,Z3257,Z3257⟩⟩,⟨⟨Z685,Z4424,(R (R (R Z7688 u34 34) u94 94) u98 98),Z685⟩,⟨(R u91 Z1421 91),Z5214,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2601,Z6208,Z2601,Z2601⟩,⟨Z3432,Z7002,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,Z7183,(R u65 Z63 65)⟩,⟨Z905,(R (R Z4660 u112 112) u120 120),Z905,Z905⟩,⟨(R (R Z1658 u88 88) u94 94),Z5415,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R u57 Z2924 57),Z6726,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4122,(R (R (R Z7343 u34 34) u94 94) u98 98),(R u104 (R u72 Z397 72) 104)⟩,⟨(R Z1093 u117 117),Z4957,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨Z2207,(R Z5676 u120 120),Z2207,Z2207⟩,⟨Z3103,(R Z6830 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z591,(R Z4298 u120 120),Z7475,Z591⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5095 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2430 u103 103) u112 112),(R Z5986 u94 94),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3274,(R Z6921 u94 94),Z3274,Z3274⟩⟩,⟨⟨(R Z718 u94 94),Z4468,(R Z7718 u94 94),(R Z718 u94 94)⟩,⟨Z1470,(R Z5303 u120 120),Z1470,Z1470⟩,⟨Z2645,Z6350,Z2645,Z2645⟩,⟨Z3491,Z7029,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,Z7211,(R u65 Z125 65)⟩,⟨Z928,Z4692,Z928,Z928⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5460 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 Z2942 121),Z6751,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z471,(R Z4162 u112 112),Z7365,Z471⟩,⟨(R u24 Z1110 24),(R Z5008 u120 120),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2242,(R (R Z5734 u112 112) u120 120),Z2242,Z2242⟩,⟨Z3176,Z6853,Z3176,Z3176⟩⟩,⟨⟨Z617,(R Z4342 u112 112),(R (R Z7527 u34 34) u98 98),Z617⟩,⟨(R Z1355 u94 94),Z5135,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2459 u40 40),Z6038,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6942,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z765,Z4518,(R (R Z7750 u34 34) u98 98),Z765⟩,⟨Z1509,Z5341,Z1509,Z1509⟩,⟨(R u100 Z2681 100),(R Z6522 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3570,Z7061,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),Z3881,(R (R Z7253 u34 34) u98 98),(R u100 (R u72 Z180 72) 100)⟩,⟨(R u91 Z982 91),Z4728,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2093 121),(R Z5505 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2974 121),Z6774,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z501,Z4200,Z7392,Z501⟩,⟨(R u24 Z1152 24),Z5054,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u101 Z2317 101),(R (R Z5798 u112 112) u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3206 u94 94),Z6876,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z669,Z4380,(R (R Z7596 u34 34) u98 98),Z669⟩,⟨(R u91 Z1389 91),(R Z5183 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2568,Z6110,Z2568,Z2568⟩,⟨Z3359,(R (R (R Z6982 u34 34) u94 94) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z789,Z4552,(R (R Z7766 u34 34) u98 98),Z789⟩,⟨Z1526,Z5364,Z1526,Z1526⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z6556 u34 34) u98 98),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨Z3619,Z7090,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R (R (R Z7118 u34 34) u94 94) u98 98),(R u1 Z9 1)⟩,⟨(R Z799 u8 8),Z4600,Z7779,(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),Z5370,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2813,(R (R Z6564 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4050,Z7272,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1001 24),Z4907,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2112,(R Z5552 u112 112),Z2112,Z2112⟩,⟨(R u121 Z2979 121),Z6779,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z509,Z4224,Z7404,Z509⟩,⟨Z1186,Z5061,Z1186,Z1186⟩,⟨Z2341,(R (R Z5819 u112 112) u120 120),Z2341,Z2341⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩,⟨⟨Z674,(R Z4394 u112 112),Z7615,Z674⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨Z2582,Z6144,Z2582,Z2582⟩,⟨Z3378,(R Z6988 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7162,(R u65 Z31 65)⟩,⟨(R u65 Z859 65),(R Z4634 u120 120),Z7840,(R u65 Z859 65)⟩,⟨(R u24 Z1621 24),(R Z5402 u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u24 Z2872 24),Z6678,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z4094 u112 112),Z7300,(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1063 u5 5),Z4941,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R Z2167 u98 98),Z5606,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z3076,Z6805,Z3076,Z3076⟩⟩,⟨⟨Z560,Z4268,(R (R Z7450 u34 34) u98 98),Z560⟩,⟨(R u24 Z1208 24),Z5082,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2389,Z5866,Z2389,Z2389⟩,⟨Z3263,(R (R Z6907 u34 34) u98 98),Z3263,Z3263⟩⟩,⟨⟨Z690,(R Z4442 u112 112),(R (R (R Z7694 u34 34) u94 94) u98 98),Z690⟩,⟨(R u91 Z1426 91),Z5226,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2621,Z6266,Z2621,Z2621⟩,⟨Z3439,Z7016,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3817,(R (R Z7192 u34 34) u98 98),(R Z87 u98 98)⟩,⟨Z913,(R Z4670 u112 112),Z913,Z913⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z5431,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2931 121),Z6733,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4134,(R Z7352 u94 94),(R u1 Z424 1)⟩,⟨(R u24 Z1098 24),Z4964,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2222,(R Z5698 u120 120),Z2222,Z2222⟩,⟨(R u121 Z3132 121),(R Z6837 u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z602,Z4308,Z7494,Z602⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5104,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2438,Z6004,Z2438,Z2438⟩,⟨Z3279,Z6927,Z3279,Z3279⟩⟩,⟨⟨(R Z723 u94 94),(R Z4488 u112 112),(R Z7728 u94 94),(R Z723 u94 94)⟩,⟨(R Z1496 u94 94),Z5310,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2651,(R Z6406 u94 94),Z2651,Z2651⟩,⟨Z3519,Z7038,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3862,Z7223,Z139⟩,⟨Z933,Z4704,Z933,Z933⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5479,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u57 Z2947 57),Z6760,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z480,(R Z4174 u120 120),Z7380,Z480⟩,⟨Z1128,(R Z5025 u120 120),Z1128,Z1128⟩,⟨(R u100 Z2258 100),Z5742,(R u100 Z2258 100),(R u100 Z2258 100)⟩,⟨Z3182,Z6865,Z3182,Z3182⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4354 u120 120),Z7549,(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1377 27),(R Z5144 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2516 121),(R Z6060 u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩,⟨⟨Z773,(R Z4528 u112 112),(R (R Z7755 u34 34) u98 98),Z773⟩,⟨Z1514,Z5349,Z1514,Z1514⟩,⟨(R u100 Z2689 100),(R (R Z6542 u34 34) u98 98),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3589,Z7069,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R (R Z7128 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u72 Z805 72),(R Z4608 u120 120),Z7818,(R u72 Z805 72)⟩,⟨(R u91 Z1585 91),(R Z5383 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2830 u39 39) u53 53),Z6586,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z247,Z4058,Z7276,Z247⟩,⟨Z1013,Z4912,Z1013,Z1013⟩,⟨(R Z2139 u34 34),(R Z5571 u112 112),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6784,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4236,Z7419,(R u27 Z518 27)⟩,⟨Z1190,(R Z5066 u112 112),Z1190,Z1190⟩,⟨(R Z2352 u45 45),(R (R Z5843 u112 112) u120 120),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3236,(R (R Z6891 u34 34) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z678,Z4404,Z7620,Z678⟩,⟨(R u27 Z1398 27),(R Z5201 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2591 u98 98),Z6158,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3386,(R (R Z6994 u34 34) u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z7173,Z35⟩,⟨(R u65 Z875 65),Z4642,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1642,Z5407,Z1642,Z1642⟩,⟨(R u57 Z2914 57),Z6715,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u72 Z381 72),Z4104,Z7304,(R u72 Z381 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4947,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2175,(R Z5647 u120 120),Z2175,Z2175⟩,⟨Z3094,Z6811,Z3094,Z3094⟩⟩,⟨⟨Z580,Z4280,Z7458,Z580⟩,⟨(R u24 Z1216 24),Z5086,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5872,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3267,Z6912,Z3267,Z3267⟩⟩,⟨⟨Z701,Z4452,(R Z7704 u94 94),Z701⟩,⟨(R u91 Z1430 91),Z5244,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2632,Z6282,Z2632,Z2632⟩,⟨Z3446,Z7021,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3828,Z7198,(R u1 Z99 1)⟩,⟨Z920,(R Z4678 u120 120),Z920,Z920⟩,⟨(R u100 Z1799 100),Z5441,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2935 121),(R (R Z6738 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4142,(R (R Z7357 u34 34) u98 98),(R u65 Z443 65)⟩,⟨Z1103,Z4988,Z1103,Z1103⟩,⟨Z2227,(R Z5704 u120 120),Z2227,Z2227⟩,⟨(R u121 Z3144 121),(R (R Z6843 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z607,Z4322,(R Z7516 u94 94),Z607⟩,⟨Z1325,(R Z5120 u112 112),Z1325,Z1325⟩,⟨Z2445,Z6016,Z2445,Z2445⟩,⟨Z3283,Z6931,Z3283,Z3283⟩⟩,⟨⟨Z733,(R Z4498 u120 120),(R (R Z7736 u34 34) u98 98),Z733⟩,⟨Z1502,(R Z5320 u112 112),Z1502,Z1502⟩,⟨Z2658,Z6442,Z2658,Z2658⟩,⟨Z3547,Z7047,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3868,(R Z7242 u94 94),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z945 27),(R Z4714 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),(R Z5491 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2951 57),Z6765,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z491,Z4182,Z7384,Z491⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5038 u112 112) u120 120),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z2272 u112 112),(R Z5749 u120 120),(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨Z3187,Z6869,Z3187,Z3187⟩⟩,⟨⟨Z651,Z4362,(R (R Z7588 u34 34) u98 98),Z651⟩,⟨(R u91 Z1381 91),(R Z5165 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2541,Z6074,Z2541,Z2541⟩,⟨Z3339,(R (R Z6961 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z777,(R Z4538 u120 120),(R (R Z7759 u34 34) u98 98),Z777⟩,⟨Z1518,Z5355,Z1518,Z1518⟩,⟨Z2764,(R (R Z6546 u34 34) u98 98),Z2764,Z2764⟩,⟨Z3602,Z7076,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R (R Z7133 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u72 Z811 72),Z4616,Z7825,(R u72 Z811 72)⟩,⟨(R u91 Z1592 91),(R Z5390 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),Z6632,(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4066,Z7282,(R u72 Z285 72)⟩,⟨(R Z1036 u88 88),Z4918,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2144,(R Z5591 u112 112),Z2144,Z2144⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6795 u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4250,(R Z7439 u94 94),(R u91 Z544 91)⟩,⟨(R Z1196 u88 88),Z5071,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2374,(R Z5850 u112 112),Z2374,Z2374⟩,⟨Z3246,Z6897,Z3246,Z3246⟩⟩,⟨⟨Z682,Z4416,Z7629,Z682⟩,⟨(R u27 Z1402 27),Z5205,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2595,(R (R Z6194 u34 34) u98 98),Z2595,Z2595⟩,⟨Z3413,(R (R Z6998 u34 34) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R (R Z7178 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z898,(R Z4652 u112 112),Z898,Z898⟩,⟨(R Z1655 u94 94),(R Z5412 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2918 57),(R (R Z6721 u34 34) u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u72 Z390 72),Z4112,Z7325,(R u72 Z390 72)⟩,⟨Z1089,Z4952,Z1089,Z1089⟩,⟨Z2194,(R Z5659 u120 120),Z2194,Z2194⟩,⟨Z3100,Z6816,Z3100,Z3100⟩⟩,⟨⟨Z588,Z4290,Z7471,Z588⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5091,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2424,Z5970,Z2424,Z2424⟩,⟨Z3271,Z6916,Z3271,Z3271⟩⟩,⟨⟨Z710,Z4460,(R Z7715 u94 94),Z710⟩,⟨Z1457,(R Z5292 u112 112),Z1457,Z1457⟩,⟨Z2641,Z6322,Z2641,Z2641⟩,⟨Z3471,Z7026,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,Z7208,(R u65 Z116 65)⟩,⟨Z925,Z4686,Z925,Z925⟩,⟨(R Z1817 u103 103),Z5455,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2939 121),Z6747,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z462,Z4154,(R (R Z7361 u34 34) u98 98),Z462⟩,⟨(R u24 Z1107 24),Z5003,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2235,(R Z5725 u112 112),Z2235,Z2235⟩,⟨Z3172,(R (R Z6847 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z614,Z4334,(R (R Z7524 u34 34) u98 98),Z614⟩,⟨Z1331,Z5127,Z1331,Z1331⟩,⟨Z2454,Z6034,Z2454,Z2454⟩,⟨Z3294,Z6939,Z3294,Z3294⟩⟩,⟨⟨Z754,Z4508,(R (R Z7740 u34 34) u98 98),Z754⟩,⟨Z1506,(R Z5333 u112 112),Z1506,Z1506⟩,⟨(R Z2670 u36 36),(R Z6507 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3564,Z7055,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z3876,(R (R Z7250 u34 34) u98 98),(R u100 (R u72 Z174 72) 100)⟩,⟨(R u91 Z977 91),Z4722,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z5499 u120 120),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u57 Z2955 57),Z6770,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z498,Z4192,Z7388,Z498⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5047 u120 120),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u101 Z2311 101),(R Z5789 u112 112),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3198,Z6873,Z3198,Z3198⟩⟩,⟨⟨Z665,Z4374,(R (R Z7593 u34 34) u98 98),Z665⟩,⟨(R u91 Z1385 91),(R Z5177 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2564 u34 34),Z6086,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3353,Z6966,Z3353,Z3353⟩⟩,⟨⟨Z783,Z4546,(R (R Z7763 u34 34) u98 98),Z783⟩,⟨Z1522,Z5360,Z1522,Z1522⟩,⟨(R Z2775 u53 53),(R (R Z6553 u34 34) u98 98),(R Z2775 u53 53),(R Z2775 u53 53)⟩,⟨Z3615,(R Z7084 u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3750,Z7142,(R u65 Z27 65)⟩,⟨(R u72 Z820 72),(R Z4624 u112 112),Z7833,(R u72 Z820 72)⟩,⟨Z1606,(R Z5398 u112 112),Z1606,Z1606⟩,⟨(R u24 Z2863 24),Z6642,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4080,Z7289,(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1041 u88 88),(R Z4930 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2156,Z5599,Z2156,Z2156⟩,⟨Z3069,Z6800,Z3069,Z3069⟩⟩,⟨⟨(R u91 Z554 91),Z4258,(R (R Z7446 u34 34) u98 98),(R u91 Z554 91)⟩,⟨(R u24 Z1202 24),Z5076,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2380 u102 102),Z5854,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3258,Z6902,Z3258,Z3258⟩⟩,⟨⟨Z686,Z4426,(R (R (R Z7690 u34 34) u94 94) u98 98),Z686⟩,⟨(R u91 Z1422 91),(R Z5215 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2604,Z6222,Z2604,Z2604⟩,⟨Z3433,Z7004,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,Z7184,(R u65 Z64 65)⟩,⟨Z906,(R Z4662 u112 112),Z906,Z906⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5417,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2926 57),Z6727,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4124,(R Z7346 u94 94),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1094 u117 117),(R Z4959 u112 112),(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z2217,(R Z5683 u120 120),Z2217,Z2217⟩,⟨Z3105,(R Z6832 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z592,(R Z4300 u120 120),Z7476,Z592⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5096,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z5990 u34 34) u98 98),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3275,(R (R Z6922 u34 34) u98 98),Z3275,Z3275⟩⟩,⟨⟨Z719,Z4470,(R Z7719 u94 94),Z719⟩,⟨Z1472,Z5304,Z1472,Z1472⟩,⟨Z2646,(R (R Z6362 u34 34) u98 98),Z2646,Z2646⟩,⟨Z3493,Z7030,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R Z7216 u94 94),(R u65 Z126 65)⟩,⟨Z929,(R Z4694 u120 120),Z929,Z929⟩,⟨(R u100 Z1852 100),Z5461,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2943 121),(R Z6753 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z472,(R Z4164 u112 112),Z7367,Z472⟩,⟨(R u24 Z1111 24),Z5009,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u100 Z2251 100),(R Z5735 u112 112),(R u100 Z2251 100),(R u100 Z2251 100)⟩,⟨Z3178,Z6854,Z3178,Z3178⟩⟩,⟨⟨Z618,(R Z4344 u112 112),(R (R Z7528 u34 34) u98 98),Z618⟩,⟨(R Z1356 u94 94),Z5136,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2460 u40 40),Z6042,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨(R Z3312 u120 120),Z6943,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z768,Z4520,(R (R Z7751 u34 34) u98 98),Z768⟩,⟨Z1510,Z5343,Z1510,Z1510⟩,⟨Z2682,(R (R Z6533 u34 34) u98 98),Z2682,Z2682⟩,⟨Z3572,Z7062,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3882,(R (R Z7254 u34 34) u98 98),(R u72 Z184 72)⟩,⟨Z989,Z4730,Z989,Z989⟩,⟨(R u121 Z2096 121),Z5507,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2975 121),Z6775,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z504,Z4206,Z7394,Z504⟩,⟨(R u24 Z1158 24),Z5057,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2320 101),(R Z5799 u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3207 u94 94),Z6877,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z670,Z4386,Z7598,Z670⟩,⟨(R u91 Z1390 91),Z5184,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2571,Z6118,Z2571,Z2571⟩,⟨Z3372,(R Z6983 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z790,Z4592,(R (R Z7767 u34 34) u98 98),Z790⟩,⟨(R u27 Z1554 27),Z5365,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z6558 u34 34) u98 98),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,⟨Z3620,(R Z7096 u94 94),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37802 ok37802)
