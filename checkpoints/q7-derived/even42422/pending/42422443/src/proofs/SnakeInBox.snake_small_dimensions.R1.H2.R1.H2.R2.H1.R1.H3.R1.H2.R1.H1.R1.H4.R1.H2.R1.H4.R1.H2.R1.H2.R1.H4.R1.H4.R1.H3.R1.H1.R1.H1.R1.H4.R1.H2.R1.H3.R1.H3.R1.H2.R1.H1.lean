import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s38420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 1071946878650204196) (lf 57349)) (node (lf 35736342749209) (lf 102266661453876) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 990866692798906376) (lf 12953575599) (lf 12953575599)) (node (lf 6778593321) (lf 9445471630853560107016) (lf 6778593321) (lf 6778593321))) (node (node (lf 106507) (lf 3162463) (lf 106507) (lf 106507)) (node (lf 3825541129) (lf 9150611967044938924060) (lf 3825541129) (lf 3825541129)) (node (lf 6375989263) (lf 693635709898276884) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762365821102) (lf 8781388846397831544844) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893331) (lf 1144021517937393688) (lf 10268893331) (lf 10268893331)) (node (lf 16174817449) (lf 9150449846254446313516) (lf 16174817449) (lf 16174817449)) (node (lf 1117015867253227672) (lf 1071955128343183392) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523849851) (lf 999877188910628878) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384602653) (lf 963886881576763476) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711688377) (lf 9298276015816687157320) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 1071986461069115443) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590849) (lf 8707583863400931000346) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1153024867290366012) (lf 1335443)) (node (lf 1008894837821505688) (lf 123158724870216) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575613) (lf 1112467182681440268) (lf 12953575613) (lf 12953575613)) (node (lf 1941739) (lf 8707863076682223829000) (lf 1941739) (lf 1941739))) (node (node (lf 9961593105863866925062) (lf 3260783) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59927477723173) (lf 8855446048566051340318) (lf 59927477723173) (lf 59927477723173)) (node (lf 16107962568) (lf 1112511163684077588) (lf 16107962568) (lf 16107962568)) (node (lf 1974509) (lf 9445723834631716569100) (lf 1974509) (lf 1974509))) (node (node (lf 84122774184073) (lf 1080971123556745246) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 9371981911925203976236) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 1153019921904435236) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 6936669407425293664276) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914654638229) (lf 1117015865977405536) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026805) (lf 9298276029010826690656) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345474209) (lf 8190984947447971807240) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751841) (lf 1062934181703106586) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 1071978764487606342) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 138553766936676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 178127595274312) (lf 1062947927746248716) (lf 178127595274312) (lf 178127595274312)) (node (lf 13429788191944845590572) (lf 9445372553860781031436) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992653) (lf 9297996775047603634216) (lf 12684992653) (lf 12684992653)) (node (lf 14295916693) (lf 1112492472388780058) (lf 14295916693) (lf 14295916693)) (node (lf 1859763) (lf 9445399576558056931342) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1080971124630487086) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 9371972909123995729972) (lf 516153) (lf 516153)) (node (lf 139103322218715) (lf 1153024870713393212) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 738671707447132180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18144022454287) (lf 1144050657881211000) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919687708) (lf 9372081028500401651824) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7315693605) (lf 5903624711100845686792) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 8707601881097975398432) (lf 3350935) (lf 3350935)))) (node (node (node (lf 747680011046158471) (lf 3195211) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3154436131) (lf 8855193845887406506012) (lf 3154436131) (lf 3154436131)) (node (lf 876623) (lf 846754799298174990) (lf 876623) (lf 876623)) (node (lf 62129856897071) (lf 8191048000041778364428) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283283) (lf 14362894422) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 9150611973642008690728) (lf 16040583343) (lf 16040583343)) (node (lf 15101255881) (lf 1153019921233346586) (lf 15101255881) (lf 15101255881)) (node (lf 16443547829) (lf 8781370833098833657870) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286173) (lf 1026927930309902400) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 9298276011418640646208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 140754065293382) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099733975230) (lf 1153002877057810452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606352326799) (lf 105563719991326) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971885) (lf 693629112828510216) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108016365720846502) (lf 8781343808202534502408) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244303) (lf 8781641058972081029152) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155655) (lf 3211553) (lf 8781641061171104284708) (lf 155655)) (node (lf 53330676293661) (lf 125356405981236) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 999873892053663752) (lf 12819325087) (lf 12819325087)) (node (lf 8120770601) (lf 8707709954294892953608) (lf 8120770601) (lf 8120770601))) (node (node (lf 1206980094170578948) (lf 3342687) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11342749833) (lf 9371981903129110954012) (lf 11342749833) (lf 11342749833)) (node (lf 1695887) (lf 720657312225951764) (lf 1695887) (lf 1695887)) (node (lf 7584211053) (lf 8191201122429109239820) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429642899) (lf 900827138327379996) (lf 14429642899) (lf 14429642899)) (node (lf 131954281660588) (lf 8486403088396713525292) (lf 131954281660588) (lf 131954281660588)) (node (lf 1794139) (lf 846775147242684452) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 8191345238716696985614) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 1080980471888609364) (lf 51131384569869) (lf 51131384569869)) (node (lf 9150449853405299277976) (lf 8486529211176512684116) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212065) (lf 1153051258992459884) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926621089889) (lf 8191093043734633545754) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1089541) (lf 3424567) (lf 9445723861019995635772) (lf 1089541)) (node (lf 1008911880453062808) (lf 136352864600136) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953559225) (lf 1112473779751305228) (lf 12953559225) (lf 12953559225)) (node (lf 1925347) (lf 9445795890026731372552) (lf 1925347) (lf 1925347))) (node (node (lf 113260302033030) (lf 3391859) (lf 113260302033030) (lf 113260302033030)) (node (lf 1548461) (lf 8264916056523206393896) (lf 1548461) (lf 1548461)) (node (lf 14698586323) (lf 1112518860265586708) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 8781713105571002810380) (lf 2056437) (lf 2056437))) (node (node (lf 10268893321) (lf 1008913530189774888) (lf 10268893321) (lf 10268893321)) (node (lf 93091568007182266614972436) (lf 9372062976718496792620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718605909) (lf 990895284127760444) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224768221) (lf 8707556838504631844884) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719763613) (lf 1080989267981631588) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064438813) (lf 9150621013826612281444) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821409) (lf 5460875831733246869512) (lf 17248821409) (lf 17248821409)) (node (lf 141304224555201) (lf 8707854079378573721626) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 1153052355081388102) (lf 11074183301)) (node (lf 125905692598437) (lf 139653412798566) (lf 125905692598437) (lf 125905692598437)) (node (lf 178127595274244) (lf 1112519959240359948) (lf 178127595274244) (lf 178127595274244)) (node (lf 139104127639725) (lf 6936642381429482881036) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004497941) (lf 116561319460875) (lf 29139004497941) (lf 29139004497941)) (node (lf 130303739076749) (lf 9371810772940340330536) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416725) (lf 990890334647713818) (lf 16443416725) (lf 16443416725)) (node (lf 8389566565) (lf 693632412638461966) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590831888008332066826) (lf 1008913530995081268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 9298185936127558189114) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 135804450734150) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513899808129212) (lf 8781388850795878055956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52229017165839) (lf 98966247473176) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187757) (lf 16576462899) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008066820260004) (lf 8117233999950018412552) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211529) (lf 8117414157129253093408) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503532199) (lf 9297933718055750565916) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 990869989521514510) (lf 1695939) (lf 1695939)) (node (lf 110621361578709332567834702) (lf 6051252709085342334988) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117110136316053) (lf 16107724912) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226767) (lf 9298194933431208296488) (lf 12819226767) (lf 12819226767)) (node (lf 15101239497) (lf 1112492472791433248) (lf 15101239497) (lf 15101239497)) (node (lf 974951) (lf 8117306060842591354894) (lf 974951) (lf 974951))) (node (node (lf 51129505521691) (lf 1135014321366990912) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 8486511190180933402696) (lf 8120639541) (lf 8120639541)) (node (lf 123710025097375) (lf 1071977664975962163) (lf 123710025097375) (lf 123710025097375)) (node (lf 70927023841401) (lf 9445723839029763080212) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606218076303) (lf 139648580960286) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697964) (lf 720650710592782344) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040425) (lf 720650711867850760) (lf 6913040425) (lf 6913040425)) (node (lf 3490067) (lf 9445732852826087604256) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 9518673074317735018500) (lf 3178789) (lf 9445732855025110859812) (lf 9518673074317735018500)) (node (lf 88521357631641) (lf 105565599039546) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 1071931485487259656) (lf 17114325151) (lf 17114325151)) (node (lf 13282196226605524254760) (lf 999873890375745544) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 94568470126724) (lf 3178861) (lf 94568470126724) (lf 94568470126724)) (node (lf 15772115117) (lf 9298275991627431346204) (lf 15772115117) (lf 15772115117)) (node (lf 15101190345) (lf 1112479277846396948) (lf 15101190345) (lf 15101190345)) (node (lf 141303419363565) (lf 990868890010042380) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7895918115861830975622) (lf 1080971123422527516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 8855446056262632734764) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 990882084149420068) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 8707863079980758712334) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506840682651) (lf 1008923977362178134) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819341499) (lf 8855464099248444571744) (lf 12819341499) (lf 12819341499)) (node (lf 17248821471) (lf 5239505895649074839560) (lf 17248821471) (lf 17248821471)) (node (lf 116061638510497148659695712) (lf 846761397039104026) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 73733) (lf 3391803) (lf 8781713131959281877052) (lf 73733)) (node (lf 15235063971) (lf 125359358771296) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728417) (lf 1112479277309526028) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129722712109) (lf 5903597691702104670220) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 11611185293) (lf 9371720700947792756776) (lf 11611185293) (lf 11611185293)) (node (lf 14698569875) (lf 1112519959777230868) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 5903624714399380570126) (lf 2056439) (lf 2056439))) (node (node (lf 101715094446217) (lf 1116999921246863400) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702591025301) (lf 9298023803242437673012) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555767837) (lf 999902479355985980) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 6936696429023057936404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730829) (lf 1080990367493259366) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 9298276031209849946212) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 6936615357632695353352) (lf 15772475619) (lf 15772475619)) (node (lf 9482770504547611443392) (lf 9445732849527552720922) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 8781713149551467921500) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 138555109113976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736546106405347334) (lf 806225706689396750) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 139104127590573) (lf 8707529812508821061644) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83417800140907063963435012) (lf 13087604776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1360147564766552102) (lf 9150485872852442087464) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 12618104422856248672278) (lf 999883787658313754) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 8781343811501069385742) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 1144021519816441908) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 9150593972437638709312) (lf 1466535) (lf 1466535)) (node (lf 1008927827197329564) (lf 135804584968262) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70927023726687) (lf 8191201126827155750932) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52231030431759) (lf 98966515908636) (lf 52231030431759) (lf 52231030431759)) (node (lf 103916399599773) (lf 806221308240166920) (lf 103916399599773) (lf 103916399599773)) (node (lf 134156258156708) (lf 9445399573259522048008) (lf 134156258156708) (lf 134156258156708)) (node (lf 3178765) (lf 9445579730438756728864) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152083657170948) (lf 3490135) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503581351) (lf 9150485866255372320796) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 999897533097164814) (lf 1925315) (lf 1925315)) (node (lf 140203907735787) (lf 8191075021639542636556) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957885309074) (lf 878287699444989976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11745468585) (lf 9298275998224501112872) (lf 11745468585) (lf 11745468585)) (node (lf 14295834777) (lf 135800424022048) (lf 14295834777) (lf 14295834777)) (node (lf 2023655) (lf 9445471634152094990350) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 1008916280780783688) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 8855464086054305038408) (lf 3825541145) (lf 3825541145)) (node (lf 8265145767599913156766) (lf 1062971569863491678) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808625) (lf 8781713109969049321492) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 7010483411371519295630) (lf 126455112319016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 806234502379896840) (lf 4362592315) (lf 4362592315)) (node (lf 8121016393) (lf 8781370829800298774536) (lf 8121016393) (lf 8121016393)) (node (lf 3277077) (lf 8117414159328276348964) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 990895278289109052) (lf 1597573)) (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806492703664705601592) (lf 1153057303420731400) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255283307) (lf 8191345235418162102280) (lf 8255283307) (lf 8255283307))) (node (node (lf 94568470126724) (lf 3309933) (lf 94568470126724) (lf 94568470126724)) (node (lf 128655344107682) (lf 8412580075608140677150) (lf 128655344107682) (lf 128655344107682)) (node (lf 131956429406408) (lf 81371846983700) (lf 131956429406408) (lf 131956429406408)) (node (lf 17248952559) (lf 1152998479011299340) (lf 17248952559) (lf 17248952559))) (node (node (lf 10330428900450345598996) (lf 900827138461597726) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482931) (lf 9150611975841031946284) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 1112518861339328548) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 9445795893325266255886) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186381) (lf 1144031966183538774) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325083) (lf 9371981940512506298464) (lf 12819325083) (lf 12819325083)) (node (lf 17248821469) (lf 6051162634893771505672) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 8781496940485470027802) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483200005) (lf 3309885) (lf 1062970465587003462) (lf 2483200005)) (node (lf 29139809902627) (lf 139653010145376) (lf 29139809902627) (lf 29139809902627)) (node (lf 9445602264933595545760) (lf 990890333708189708) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68726792429613) (lf 8117206980551277395980) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 15906218125) (lf 8412526037910170271784) (lf 15906218125) (lf 15906218125)) (node (lf 7852499029) (lf 1112477079225761818) (lf 7852499029) (lf 7852499029)) (node (lf 2056419) (lf 8117234003248553295886) (lf 2056419) (lf 2056419))) (node (node (lf 10805780617) (lf 1080971124496269356) (lf 10805780617) (lf 10805780617)) (node (lf 6936804533563976614036) (lf 9371954894725486215220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12839366271999406669852) (lf 1071960072789655603) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224522429) (lf 8707583860102396117012) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414157133615939724) (lf 1117024662070427760) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33538661785629) (lf 9298240003512342544486) (lf 33538661785629) (lf 33538661785629)) (node (lf 827491) (lf 8707502788712033533960) (lf 827491) (lf 827491)) (node (lf 3227907) (lf 6936714450018637217824) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 9445795937305731367006) (lf 10134560903)) (node (lf 8412526040113757855876) (lf 8486213928416270598172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528713) (lf 720654009127665678) (lf 4899528713) (lf 4899528713)) (node (lf 1135037413930598572) (lf 6051225687487578062860) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980840616371454885892) (lf 13087752250) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1958063) (lf 9298167911833444024360) (lf 1958063) (lf 1958063)) (node (lf 14430134423) (lf 1071941381091909658) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 720654010402734094) (lf 16980549861) (lf 16980549861))) (node (node (lf 981871590655615122) (lf 1080971125435793466) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023615) (lf 9371972915721065496640) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 130849266253875) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 990873288056553492) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014166282395) (lf 116558702215196) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 806222407751811080) (lf 139101174472885) (lf 139101174472885)) (node (lf 135255904018658) (lf 693629114103578632) (lf 135255904018658) (lf 135255904018658)) (node (lf 3293453) (lf 1071944679626948640) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812293645844612) (lf 3244381) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2751782921) (lf 9150593952646429409308) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 1071934784022142990) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 738667309400621068) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 16174669993) (lf 8412526040109193527340) (lf 16174669993) (lf 16174669993)) (node (lf 16711950489) (lf 999887086193197088) (lf 16711950489) (lf 16711950489)) (node (lf 16712114361) (lf 8707709957593427836942) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537319477269) (lf 1080973874818842696) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 9298194951023394340936) (lf 12416622745) (lf 12416622745)) (node (lf 9371950412022486253726) (lf 1071978765091717214) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023743041) (lf 6936696432321592819738) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8191210140627843072142) (lf 109962706092076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 74771488727048) (lf 8523341883) (lf 8523341883)) (node (lf 7584129097) (lf 8117306057544056471560) (lf 7584129097) (lf 7584129097)) (node (lf 3522841) (lf 9445579732637779984420) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 1153011673150832676) (lf 155653)) (node (lf 53328528793625) (lf 105565196386356) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 1112510063367127048) (lf 12953575583) (lf 12953575583)) (node (lf 8121098313) (lf 846751501434454024) (lf 8121098313) (lf 8121098313))) (node (node (lf 122891) (lf 3211615) (lf 122891) (lf 122891)) (node (lf 11342766245) (lf 9298185919634883772444) (lf 11342766245) (lf 11342766245)) (node (lf 7449731087) (lf 806229005626982420) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762097385646) (lf 9445471633052583362572) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671562903) (lf 878288799225069596) (lf 10671562903) (lf 10671562903)) (node (lf 105564794618024) (lf 9298023798844391161900) (lf 105564794618024) (lf 105564794618024)) (node (lf 1117010369560772760) (lf 1071944680231256096) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389615675) (lf 1062927584633339918) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 1008922877850550356) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416524441) (lf 9372062992111659581512) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313249) (lf 1071986465699643500) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889525345) (lf 8781370839695903424538) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597587) (lf 3522869) (lf 8191345264005464424508) (lf 1597587)) (node (lf 8265006124671624773784) (lf 125357748158536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691421857) (lf 806225706555179020) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040943843) (lf 8781650052977196253192) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105864873598986) (lf 3285391) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 59926403915789) (lf 9371954882630858309662) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 1062930883168067604) (lf 5839167571) (lf 5839167571)) (node (lf 2105585) (lf 8707863078881247084556) (lf 2105585) (lf 2105585))) (node (node (lf 10268893333) (lf 878307491728326696) (lf 10268893333) (lf 10268893333)) (node (lf 33538661720085) (lf 9150666019036560490540) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 103358791122995) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 693635711173345300) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121506840682645) (lf 1135030264486920288) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 9372063005305799114848) (lf 68723839311931) (lf 68723839311931)) (node (lf 2105569) (lf 8707493781512778776584) (lf 2105569) (lf 2105569)) (node (lf 141304224751809) (lf 1071941381092065306) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 1153043558988234822) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 139653278580836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 178126521434116) (lf 1112518859728715788) (lf 178126521434116) (lf 178126521434116)) (node (lf 13429788193594314358828) (lf 5682263784414951669772) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 8265006128515753967656) (lf 15906349229) (lf 15906349229)) (node (lf 121510330785941) (lf 84667093377050) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056518695862450) (lf 5903651735997144842254) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673631771) (lf 1135014320159031342) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 9371981916323250487348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890977949) (lf 1153024867290767420) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 8117306064141126238228) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52229017165851) (lf 1144052856904466556) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714816837451367415836) (lf 9372081032898448162936) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307497681061) (lf 6051198663690790535176) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 8781388857392947822624) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 3154436103) (lf 9150341751067296202780) (lf 3154436103) (lf 3154436103)) (node (lf 647179) (lf 1112492471583473678) (lf 647179) (lf 647179)) (node (lf 69826572574767) (lf 8707556834106585333772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452239) (lf 9371972902526925963304) (lf 16040452239) (lf 16040452239)) (node (lf 16711950551) (lf 1153057304628690970) (lf 16711950551) (lf 16711950551)) (node (lf 16443416757) (lf 9445453619753585475598) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236565) (lf 1035935129564659776) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543157) (lf 9372062987713613070400) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 1112511168515915868) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881518900173848766) (lf 8191345242015231868948) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 87421577519247) (lf 109961766567966) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 806229004821676040) (lf 139100905971869) (lf 139100905971869)) (node (lf 7584145509) (lf 9445426594857286320136) (lf 7584145509) (lf 7584145509)) (node (lf 3260687) (lf 9445723845626832846880) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286727) (lf 3277089) (lf 9445723847825856102436) (lf 286727)) (node (lf 53330676293657) (lf 131953475846196) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 1112511162878771208) (lf 17114325179) (lf 17114325179)) (node (lf 13282196226605658701896) (lf 8781496930589865377800) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1206988890263601156) (lf 3514795) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716168319113) (lf 9150666010240467468316) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845519) (lf 1112477078823108628) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202605) (lf 8707709956493916209164) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671546503) (lf 954870333855924252) (lf 10671546503) (lf 10671546503)) (node (lf 131954281660584) (lf 9371846803936382615596) (lf 131954281660584) (lf 131954281660584)) (node (lf 6376104027) (lf 1112492473059868708) (lf 6376104027) (lf 6376104027)) (node (lf 16980599003) (lf 8707854072781503954958) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397525) (lf 1117009268907638868) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 8855464092651374805076) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1153057310131617900) (lf 1843423) (lf 1843423)) (node (lf 70926621089857) (lf 8707601877799440515098) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 872488965) (lf 3473719) (lf 8707863105269526151228) (lf 872488965)) (node (lf 1335331) (lf 138551887888456) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 806232303625043980) (lf 106115557171361) (lf 106115557171361)) (node (lf 2056427) (lf 9445804897225986129928) (lf 2056427) (lf 2056427))) (node (node (lf 113261375774854) (lf 3506547) (lf 113261375774854) (lf 113261375774854)) (node (lf 1417357) (lf 8412490009113151242280) (lf 1417357) (lf 1417357)) (node (lf 14295916691) (lf 1071938082557026324) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 9445795892225754628108) (lf 2007267) (lf 2007267))) (node (node (lf 88520954912905) (lf 1026927928699289640) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447589) (lf 9372080991117006307372) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133398294557) (lf 1112510066856788028) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 8781343814799604269076) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386137229) (lf 1117018065000661092) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 9150666049822886068324) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 5682236760618164142088) (lf 6913040483) (lf 6913040483)) (node (lf 141303956250817) (lf 8781641055673546145818) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1105927) (lf 3227973) (lf 8707863122861712195676) (lf 1105927)) (node (lf 125905424130181) (lf 136355548954736) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687899719) (lf 1153019920293822476) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091621) (lf 666609715362562060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (node (lf 130304812884109) (lf 8412616109902717845544) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007206549) (lf 1112510064575086618) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 8117261024846317568014) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957989897477251082) (lf 1026927929504596020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 8265042170506912530496) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 122052099489843) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 9445471637450629873684) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 34636696870927) (lf 125354526933016) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472891) (lf 135804584968243) (lf 139101174472891) (lf 139101174472891)) (node (lf 129757741858980) (lf 8191020976244990836744) (lf 129757741858980) (lf 129757741858980)) (node (lf 3227913) (lf 8191201133424225517600) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745419427) (lf 7379508363183486566428) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 990890333842407438) (lf 1794255) (lf 1794255)) (node (lf 110620845065368920025317422) (lf 6936696424625011425292) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 16644595832) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 9371981909726180720680) (lf 16040583343) (lf 16040583343)) (node (lf 16711950549) (lf 87965628260384) (lf 16711950549) (lf 16711950549)) (node (lf 974935) (lf 8191093037137563779086) (lf 974935) (lf 974935))) (node (node (lf 15944730714125) (lf 1144021520621748288) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543145) (lf 9150593976835685220424) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 1071977669606621276) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841393) (lf 8707863083279293595668) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 122608365592731) (lf 98967321215016) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401632412) (lf 806232303356608520) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121098343) (lf 8117288043145546956808) (lf 8121098343) (lf 8121098343)) (node (lf 3178773) (lf 8781713116566119088160) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 8781713118765142343716) (lf 1106053)) (node (lf 106113677910173) (lf 138550948364346) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1071955126732570632) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 1062924286098456584) (lf 1925227) (lf 1925227))) (node (node (lf 10470137988) (lf 3195245) (lf 10470137988) (lf 10470137988)) (node (lf 102266259734690) (lf 9372062967922403770396) (lf 102266259734690) (lf 102266259734690)) (node (lf 16174932169) (lf 846758097833058324) (lf 16174932169) (lf 16174932169)) (node (lf 16175194349) (lf 999876089399001100) (lf 16175194349) (lf 16175194349))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 9150593961442522431532) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 999897534573559844) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 8781650056275731136526) (lf 17114816699) (lf 17114816699))) (node (node (lf 86322065875085) (lf 1026938375871692886) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559963) (lf 9150612004428334268512) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321377) (lf 5460866824533992112136) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002361) (lf 8117414153830718210074) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 9445795918614033694780) (lf 1409392645)) (node (lf 1368227) (lf 126458870415456) (lf 1368227) (lf 1368227)) (node (lf 12953526433) (lf 846775145632071692) (lf 12953526433) (lf 12953526433)) (node (lf 68726792478821) (lf 6051171644292049518604) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 8412499016312405999656) (lf 15906218149) (lf 15906218149)) (node (lf 8043744303020015894674) (lf 1153057304226037780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 6051198666989325418510) (lf 2023651) (lf 2023651))) (node (node (lf 10268876937) (lf 1135014319756378152) (lf 10268876937) (lf 10268876937)) (node (lf 103915996881045) (lf 8412616116499787612212) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057693) (lf 1112511166368432188) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 720657308937617428) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6936696433977169445004) (lf 1117019164512288870) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221912093) (lf 9372063007504822370404) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 639585918575034376) (lf 15504007331) (lf 15504007331)) (node (lf 9482761497348356702400) (lf 8781713113267584204826) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 9445795936206219739228) (lf 4764917767)) (node (lf 8412490009117514285188) (lf 139654620758136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1112470481350590478) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 8781316788803793485836) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83418980732527781374738436) (lf 13087637548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433767) (lf 9298059825442386935848) (lf 1433767) (lf 1433767)) (node (lf 12618104419007622332438) (lf 1112511164086730778) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 9445426598155821203470) (lf 16712114405) (lf 16712114405))) (node (node (lf 120407194837147) (lf 900827140340645946) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466519) (lf 9298167925027583557696) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520860) (lf 129754385449030) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138711704186634747966) (lf 8707709960891962720276) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550798358) (lf 102265050841116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021037) (lf 630578722608611336) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 5903651732698609958920) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 990879885126320160) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (node (lf 15503515783) (lf 9298059818845317169180) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 1112511163281424398) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 8707583855704349605900) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230218758660702340) (lf 878300893584719896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953444525) (lf 9372080988917983051816) (lf 12953444525) (lf 12953444525)) (node (lf 16711852185) (lf 990890335050367008) (lf 16711852185) (lf 16711852185)) (node (lf 2023639) (lf 846754799969337358) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 1026930679290298440) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639513) (lf 9150611991234194735176) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194654) (lf 1112518865231642718) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 9445795896623801139220) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191075032088930599054) (lf 136350717116456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 846751500763291656) (lf 4362592303) (lf 4362592303)) (node (lf 8121016361) (lf 9445453616455050592264) (lf 8121016361) (lf 8121016361)) (node (lf 3375385) (lf 8191201135623248773156) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 999902477678067772) (lf 1204359)) (node (lf 123708011454621) (lf 136352327729216) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806492703664705601568) (lf 639588116323221516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 8707854069482969071624) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 128655344124066) (lf 8412616104405159706654) (lf 128655344124066) (lf 128655344124066)) (node (lf 15034073288) (lf 990873288056397844) (lf 15034073288) (lf 15034073288)) (node (lf 1974511) (lf 8191345237617185357836) (lf 1974511) (lf 1974511))) (node (node (lf 10330428896601853558792) (lf 954870333990141982) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1532083) (lf 9298185928430976794668) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 1071946878650048548) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 9445804900524521013262) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 1026943873429831776) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845856923) (lf 9150666047623862812768) (lf 16845856923) (lf 16845856923)) (node (lf 15101304993) (lf 6936606350433440595976) (lf 15101304993) (lf 15101304993)) (node (lf 141304358969585) (lf 9445579727140221845530) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 172037) (lf 3326269) (lf 1071977664975962182) (lf 172037)) (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1112510063635562508) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 8190993956846249820172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 9297969753449839362088) (lf 12684992677) (lf 12684992677)) (node (lf 6241820693) (lf 738675004706947098) (lf 6241820693) (lf 6241820693)) (node (lf 2056403) (lf 8191020979543525720078) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 900827139535339566) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 8855464075059188760628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861148) (lf 1071960077420576828) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527069) (lf 8781370836397368541204) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414155484147122316) (lf 1135039060579942512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570810925) (lf 9372026979807314968678) (lf 68723570810925) (lf 68723570810925)) (node (lf 893029) (lf 8781289765007005958152) (lf 893029) (lf 893029)) (node (lf 3252619) (lf 738678304516898848) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 9445804944504986124382) (lf 11208302727)) (node (lf 1368103) (lf 7379454319987958022172) (lf 1368103) (lf 1368103)) (node (lf 598025) (lf 1112477078420455438) (lf 598025) (lf 598025)) (node (lf 1135039063399366828) (lf 6936669403027247153164) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 83418980840616371656237060) (lf 13087801408) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11745419407) (lf 9371954888128416448552) (lf 11745419407) (lf 11745419407)) (node (lf 14967038103) (lf 1071955127940530202) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 8117288046444081840142) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983952629915) (lf 900827140743299136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1368215) (lf 9150666030031676768320) (lf 1368215) (lf 1368215)) (node (lf 69825498701915) (lf 130853897093190) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204578824415) (lf 999880487445512212) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606352326811) (lf 125354795368476) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557073053) (lf 1112467182413004808) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108016365720846502) (lf 8117261021547782684680) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326221) (lf 1153009474127577120) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7379454317793297612932) (lf 3277149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 9298167905236374257692) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731143) (lf 1071955127135223822) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017742) (lf 8117306059743079727116) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 16174817455) (lf 9297969755648862617644) (lf 16174817455) (lf 16174817455)) (node (lf 16711753881) (lf 1062947929088426016) (lf 16711753881) (lf 16711753881)) (node (lf 17249018041) (lf 8781496933888400261134) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129505521685) (lf 1117002671837872200) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 9371981927318366765128) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1112519964743286878) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 720660607472500762) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140077751713934) (lf 125355869110316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 98415418064904) (lf 4228243487) (lf 4228243487)) (node (lf 7584129065) (lf 8191093033839028895752) (lf 7584129065) (lf 7584129065)) (node (lf 3162395) (lf 990882084149575716) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 8191345250811324891172) (lf 286725)) (node (lf 53330676293663) (lf 116560312827956) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 999873890375589896) (lf 17114341567) (lf 17114341567)) (node (lf 8121098281) (lf 8117414143935113560072) (lf 8121098281) (lf 8121098281))) (node (node (lf 221195) (lf 3277151) (lf 221195) (lf 221195)) (node (lf 11342766217) (lf 8855473069064303984668) (lf 11342766217) (lf 11342766217)) (node (lf 1827023) (lf 720657307662549012) (lf 1827023) (lf 1827023)) (node (lf 9372022478413690945710) (lf 846753700457709580) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429659287) (lf 878300893853155356) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475363537064) (lf 9371810775139363586092) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1117015867253129368) (lf 1112519960582537248) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523833403) (lf 1071934784022298638) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237020685) (lf 1026937276360065108) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622825) (lf 8412724220483030745172) (lf 16711622825) (lf 16711622825)) (node (lf 15101321437) (lf 1112519965682810988) (lf 15101321437) (lf 15101321437)) (node (lf 70926889525313) (lf 6936714446720102334490) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1597603) (lf 3359031) (lf 8707854098070271393852) (lf 1597603)) (node (lf 1008911880453079196) (lf 126457259802696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575585) (lf 1112470481216372748) (lf 12953575585) (lf 12953575585)) (node (lf 16846282987) (lf 9445732839631948070920) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723245044522893318) (lf 3309935) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59927477723149) (lf 8855473070163815612446) (lf 59927477723149) (lf 59927477723149)) (node (lf 5704933395) (lf 1062947928283119636) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 8781650055176219508748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88520954929289) (lf 900827139132686376) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568025198314593337380) (lf 9372026947921477763116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 135802303070268) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 8117261028144852451348) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638221) (lf 1144037463741677664) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504365) (lf 9372081019704308629600) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843361) (lf 8781280757807751200776) (lf 1843361) (lf 1843361)) (node (lf 141304224686305) (lf 1153006175592693786) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1071986461069115462) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 131956831289446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 178127595175940) (lf 1071933684510515212) (lf 178127595175940) (lf 178127595175940)) (node (lf 132507057873125) (lf 5903624713299868942348) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 46730922074131) (lf 3539327) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218125) (lf 8412580081105698816040) (lf 15906218125) (lf 15906218125)) (node (lf 16443482325) (lf 84670381867034) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 6051225688587089690638) (lf 8389599349) (lf 8389599349))) (node (node (lf 50029859676187) (lf 900827139937992756) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515699) (lf 9372062981116543303732) (lf 1515699) (lf 1515699)) (node (lf 139103053766869) (lf 1153057306910392380) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 8191093040436098662420) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 18144022421519) (lf 85772107743256) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 135799215906830) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134706081079461) (lf 6936642379230459625480) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 9445471644047699640352) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 3260747) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912598055) (lf 6641602571436743295004) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 78070023610382) (lf 876635) (lf 876635)) (node (lf 69826438324271) (lf 8781343810401557757964) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108525703317) (lf 15302418532) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745419407) (lf 8855473075661373751336) (lf 11745419407) (lf 11745419407)) (node (lf 16711868617) (lf 806234503990509600) (lf 16711868617) (lf 16711868617)) (node (lf 991351) (lf 6936714440123032567822) (lf 991351) (lf 991351))) (node (node (lf 18143888236557) (lf 1080971125838446656) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639465) (lf 9372081002112122585152) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 1062970470351863900) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9408965512754617893054) (lf 8707854076080038838292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606218076311) (lf 123155906297886) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905906333) (lf 693629117391912968) (lf 139100905906333) (lf 139100905906333)) (node (lf 8121016421) (lf 6051252706886319079432) (lf 8121016421) (lf 8121016421)) (node (lf 3326223) (lf 8707863089876363362336) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 8707863092075386617892) (lf 155659)) (node (lf 10625756950164884652056) (lf 136351522422836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 1062947927477813256) (lf 12819226783) (lf 12819226783)) (node (lf 13282160192310947151912) (lf 9445579717244617195528) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1206988891270258698) (lf 3178857) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416524425) (lf 9298239962830412316700) (lf 12416524425) (lf 12416524425)) (node (lf 14966972559) (lf 738671706172063764) (lf 14966972559) (lf 14966972559)) (node (lf 8657969263) (lf 8781496932788888633356) (lf 8657969263) (lf 8657969263))) (node (node (lf 14429708439) (lf 963877533110681628) (lf 14429708439) (lf 14429708439)) (node (lf 131954281644200) (lf 8412724198492798189612) (lf 131954281644200) (lf 131954281644200)) (node (lf 6241869851) (lf 90164651515940) (lf 6241869851) (lf 6241869851)) (node (lf 16980598971) (lf 8781641049076476379150) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223397517) (lf 1135023667417153620) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751533025091634) (lf 9150611997831264501844) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17248821471) (lf 1153052358504087662) (lf 17248821471) (lf 17248821471)) (node (lf 70926620958785) (lf 8781388854094412939290) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 8781650081564498575420) (lf 1409359877)) (node (lf 10699552943005363372067) (lf 139651399532616) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953559201) (lf 1112477078286237708) (lf 12953559201) (lf 12953559201)) (node (lf 1941613) (lf 5460875833932270125068) (lf 1941613) (lf 1941613))) (node (node (lf 113261375897743) (lf 3539315) (lf 113261375897743) (lf 113261375897743)) (node (lf 1941677) (lf 8486276985408123666472) (lf 1941677) (lf 1941677)) (node (lf 14698602707) (lf 1071955127537877012) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 9445804899425009385484) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349909) (lf 1035935127954047016) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447573) (lf 9298167915131978907694) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605853) (lf 999902477677985843) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 9445426601454356086804) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572181645) (lf 1135032463510175844) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221977645) (lf 9298240002412830916708) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 5903597689503081414664) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700960) (lf 8707863086577828479002) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 8781650099156684619868) (lf 1006706695)) (node (lf 125906229436549) (lf 138554572243056) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854519879) (lf 1153057303689166860) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 132507057823917) (lf 8117234002149041668108) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801155093) (lf 13087506460) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 8486403086197690269736) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 999883785980239898) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566517) (lf 8191048001141289992206) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957988797898440714) (lf 1080971125033140276) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 8412724209487914467392) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 122057803939910) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 846758098504220692) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882915343) (lf 138548666662936) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 135805658841139) (lf 103916399665325) (lf 103916399665325)) (node (lf 134155788370084) (lf 8707529810309797806088) (lf 134155788370084) (lf 134155788370084)) (node (lf 3260681) (lf 8707709967489032486944) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15503515811) (lf 7379562406379015110684) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 990869991333789710) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567638062) (lf 720652910891106316) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452239) (lf 9150666016837537234984) (lf 16040452239) (lf 16040452239)) (node (lf 15101239449) (lf 98417028677664) (lf 15101239449) (lf 15101239449)) (node (lf 2040055) (lf 8707601871202370748430) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025429) (lf 954873085252239432) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543129) (lf 9298167929425630068808) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 1112519964609069148) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841377) (lf 8781650059574266019860) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606218043535) (lf 109962437656616) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298010295745849426076) (lf 1112477078017802248) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7584145481) (lf 8191075019440519381000) (lf 7584145481) (lf 7584145481)) (node (lf 3195157) (lf 9445795903220870905888) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 9445795905419894161444) (lf 1204357)) (node (lf 123705863954585) (lf 123158187999296) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 1112519958971924488) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449976939) (lf 1071931485487415304) (lf 7449976939) (lf 7449976939))) (node (node (lf 11543879812) (lf 3244397) (lf 11543879812) (lf 11543879812)) (node (lf 128654538801314) (lf 9372080982320913285148) (lf 128654538801314) (lf 128654538801314)) (node (lf 16175079631) (lf 846775146168942612) (lf 16175079631) (lf 16175079631)) (node (lf 16175194349) (lf 1062926485121712140) (lf 16175194349) (lf 16175194349))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 13745439023113) (lf 13745439023113)) (node (lf 417827) (lf 8486529189186280128556) (lf 417827) (lf 417827)) (node (lf 16846135515) (lf 1062939679261089828) (lf 16846135515) (lf 16846135515)) (node (lf 16846250171) (lf 9445732842930482954254) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 1080981571400237142) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107355) (lf 9298185957018279116896) (lf 12685107355) (lf 12685107355)) (node (lf 141302345490593) (lf 5682227753418909384712) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002353) (lf 8191201130125690634266) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 9445804925813288452156) (lf 2483134469)) (node (lf 1859747) (lf 136354475212896) (lf 1859747) (lf 1859747)) (node (lf 17248559289) (lf 1112492471449255948) (lf 17248559289) (lf 17248559289)) (node (lf 59930565189677) (lf 6936615359831718608908) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992653) (lf 6862999535715749363752) (lf 12684992653) (lf 12684992653)) (node (lf 1744981) (lf 720660606197432346) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 6936642382528994508814) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 1144021519011135528) (lf 12416393365) (lf 12416393365)) (node (lf 134702859460773) (lf 8412724202890844700724) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725718556701) (lf 1062952878165819452) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 8117288049742616723476) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117288054694580748428) (lf 1135033563021803622) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311917) (lf 9372081021903331885156) (lf 68723839311917) (lf 68723839311917)) (node (lf 8634112179769926238370) (lf 8117206978352254140424) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162371) (lf 9445795899922336022554) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 9445804943405474496604) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 139654889193596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 598087) (lf 693632411363393550) (lf 598087) (lf 598087)) (node (lf 1080994218402152620) (lf 9445399575458545303564) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 83418980840616371656237074) (lf 13087653934) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564847) (lf 8412670153098246389800) (lf 1564847) (lf 1564847)) (node (lf 12618104422856248573974) (lf 1062947928685772826) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114389) (lf 6051252710184853962766) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073901723) (lf 954870335869190202) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564839) (lf 9371954901322555981888) (lf 1564839) (lf 1564839)) (node (lf 1135028616763703452) (lf 129750358917190) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634616894) (lf 8781496937186935144468) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357615255) (lf 105563585773596) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021021) (lf 1112466082901360648) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913024071) (lf 6051225685288554807304) (lf 6913024071) (lf 6913024071)) (node (lf 3244301) (lf 999887084515278880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756688309476966532) (lf 3178845) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1384489) (lf 9150539909450900865052) (lf 1384489) (lf 1384489)) (node (lf 128657491869890) (lf 1062947927880466446) (lf 128657491869890) (lf 128657491869890)) (node (lf 132507192058031) (lf 8781370831999322030092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957683957892) (lf 900827138058944536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174669997) (lf 8412499018511429255212) (lf 16174669997) (lf 16174669997)) (node (lf 16711950537) (lf 1112510064977739808) (lf 16711950537) (lf 16711950537)) (node (lf 2039929) (lf 8117414147233648443406) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569883) (lf 1035937872303685643) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 8855473093253559795784) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 1071978764487606323) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 9445804903823055896596) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140627843104918) (lf 98967589650476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 846775145363636232) (lf 4362592287) (lf 4362592287)) (node (lf 6912811049) (lf 6936714436824497684488) (lf 6912811049) (lf 6912811049)) (node (lf 3408153) (lf 8707709969688055742500) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1062952873400778812) (lf 1335431)) (node (lf 123708011454617) (lf 138551351017536) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806492703664705568800) (lf 806222408020246540) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726115) (lf 8781641045777941495816) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961448981879698046982) (lf 3211631) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1417261) (lf 8412724190796216795166) (lf 1417261) (lf 1417261)) (node (lf 16107815112) (lf 1112510064172433428) (lf 16107815112) (lf 16107815112)) (node (lf 17248952557) (lf 8707854071681992327180) (lf 17248952557) (lf 17248952557))) (node (node (lf 10330428900450345598984) (lf 1008913529518686238) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466531) (lf 9371972904725949218860) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 1071955128611618852) (lf 14967070875) (lf 14967070875)) (node (lf 70926889607261) (lf 5903651739295679725588) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 121508719730843) (lf 1035951072684589152) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 9298240000213807661152) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821469) (lf 630578719320277000) (lf 17248821469) (lf 17248821469)) (node (lf 141304358772929) (lf 990876586591436826) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 303109) (lf 3350935) (lf 1153042459476590662) (lf 303109)) (node (lf 55528894341157) (lf 131956697071716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 999897532962947084) (lf 1859779) (lf 1859779)) (node (lf 13429734148749317144620) (lf 8707502790911056789516) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (node (lf 11611185293) (lf 7084387486198430908456) (lf 11611185293) (lf 11611185293)) (node (lf 12544308438262509879316) (lf 806234503587856410) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056371) (lf 8707529813608332689422) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 1008913530592428078) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759956) (lf 9150611980239078457396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492372788973043740) (lf 1112519962461585468) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527037) (lf 9445453623052120358932) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615890572) (lf 1144046259834699888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570810909) (lf 9298276037806919712880) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 9445372551661757775880) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 8117306070738196004896) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 9445804952201567518828) (lf 10134610055)) (node (lf 3154452519) (lf 8412471988117571960860) (lf 3154452519) (lf 3154452519)) (node (lf 1646729) (lf 738668407637180430) (lf 1646729) (lf 1646729)) (node (lf 1957999) (lf 693631313126834188) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 13423370312) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 8486529186987256873000) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 1071941381696372762) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 8191075022739054264334) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983818403986) (lf 954870336271843392) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023591) (lf 9298239982621621616704) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 135805658841158) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106334) (lf 1062930883168223252) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357582479) (lf 136349911810076) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472861) (lf 666607515064238088) (lf 139101174472861) (lf 139101174472861)) (node (lf 135255434215590) (lf 8191047997842755108872) (lf 135255434215590) (lf 135255434215590)) (node (lf 3162383) (lf 8191345248612301635616) (lf 3162383) (lf 3162383)))) (node (node (node (lf 900812294652502150) (lf 3293533) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3825541157) (lf 9371954881531346681884) (lf 3825541157) (lf 3825541157)) (node (lf 5302181903) (lf 1112519959374577678) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762366017710) (lf 8191093036038052151308) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838659603) (lf 1080971123154092056) (lf 5838659603) (lf 5838659603)) (node (lf 16174653609) (lf 8412553061706957799468) (lf 16174653609) (lf 16174653609)) (node (lf 1117015867253227720) (lf 1112518861070893088) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1153058410315284664) (lf 9445579720543152078862) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477261) (lf 1135017070347386952) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526441) (lf 9150666034429723279432) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 1153043562411065438) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590897) (lf 8117288053041151606810) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 135798813409288) (lf 8523341871) (lf 8523341871)) (node (lf 8121000009) (lf 8707601867903835865096) (lf 8121000009) (lf 8121000009)) (node (lf 3195163) (lf 999889283538534436) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90119) (lf 3178785) (lf 8707854084876131860516) (lf 90119)) (node (lf 53328528777241) (lf 123157382692916) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 999897532694511624) (lf 12819325103) (lf 12819325103)) (node (lf 7583899689) (lf 8191201120230085984264) (lf 7583899689) (lf 7583899689))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 12416524453) (lf 9150620974244193681436) (lf 12416524453) (lf 12416524453)) (node (lf 1958095) (lf 806232304161914900) (lf 1958095) (lf 1958095)) (node (lf 1974385) (lf 8117414146134136815628) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 900805692213133323) (lf 10671546515) (lf 10671546515)) (node (lf 131953073684648) (lf 8412616112101741101100) (lf 131953073684648) (lf 131953073684648)) (node (lf 1117015867118911640) (lf 846766893926080548) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114833147) (lf 1152999578522927118) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569877) (lf 1035944475614822484) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622809) (lf 8855446078252865290324) (lf 16711622809) (lf 16711622809)) (node (lf 15101321437) (lf 1153051255569743923) (lf 15101321437) (lf 15101321437)) (node (lf 70926889394241) (lf 738675005982015514) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 873787397950718084) (lf 3408183) (lf 8781641074365243818044) (lf 873787397950718084)) (node (lf 1008911880453079192) (lf 131954818023496) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17248559295) (lf 806229005090111500) (lf 17248559295) (lf 17248559295)) (node (lf 1958123) (lf 8781713103371979554824) (lf 1958123) (lf 1958123))) (node (node (lf 95668115988614) (lf 3482023) (lf 95668115988614) (lf 95668115988614)) (node (lf 1417381) (lf 9372026940224896368670) (lf 1417381) (lf 1417381)) (node (lf 14430150867) (lf 1062930883906732052) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 9445732841830971326476) (lf 2023669) (lf 2023669))) (node (node (lf 10805780631) (lf 954870334661230632) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593337364) (lf 9298276000423524368428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057755) (lf 990895278289027123) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 8191048004439824875540) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506840682637) (lf 1035953271707844708) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860085) (lf 8855473108646722584676) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821409) (lf 9445363544462503018504) (lf 17248821409) (lf 17248821409)) (node (lf 141304224686273) (lf 8191345245313766752282) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 1153051255569743942) (lf 11074117765)) (node (lf 88255274414894044227608580) (lf 136354877866086) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1459221260487163908) (lf 1071955127001006092) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 139104127639781) (lf 6051198665889813790732) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46732801122323) (lf 3178881) (lf 46732801122323) (lf 46732801122323)) (node (lf 130304812884133) (lf 9150449844055423057960) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832803989) (lf 135800021368858) (lf 14832803989) (lf 14832803989)) (node (lf 8121131061) (lf 6936669404126758780942) (lf 8121131061) (lf 8121131061))) (node (node (lf 85231410240267290920763402) (lf 954870335466537012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 9298023806540972556346) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 120952453644339) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 8707601874500905631764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636831121423) (lf 94568200896536) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 135799618560020) (lf 106115557187765) (lf 106115557187765)) (node (lf 134156258156770) (lf 666607516339306504) (lf 134156258156770) (lf 134156258156770)) (node (lf 3178761) (lf 846764695573987360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3293515) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745435815) (lf 7084324429206577840156) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972554) (lf 135799216062478) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 69826438291503) (lf 9445426597056309575692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 9150620980841263448104) (lf 16040452263) (lf 16040452263)) (node (lf 14430052505) (lf 846764694902824992) (lf 14430052505) (lf 14430052505)) (node (lf 1040503) (lf 738668408912248846) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477275) (lf 1116999922857476160) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 8412724213885960978504) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862875) (lf 1112518865097424988) (lf 140202833862875) (lf 140202833862875)) (node (lf 2105473) (lf 8781641052375011262484) (lf 2105473) (lf 2105473))) (node (node (lf 105014032031887) (lf 125354929586206) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084401006900703232156) (lf 1112473779482869768) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913040457) (lf 6936696422425988169736) (lf 6913040457) (lf 6913040457)) (node (lf 3391763) (lf 8781650066171335786528) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 286739) (lf 3457315) (lf 8781650068370359042084) (lf 286739)) (node (lf 10625756967207516225564) (lf 138550545711156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 1112518859460280328) (lf 17114325167) (lf 17114325167)) (node (lf 13282196226605658472488) (lf 990866690986786824) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 9887652997285959254020) (lf 3309929) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 828755251310133384) (lf 9372026939125384740892) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040714383) (lf 806234503185203220) (lf 16040714383) (lf 16040714383)) (node (lf 8657969261) (lf 9445579719443640451084) (lf 8657969261) (lf 8657969261))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 8486511174787770613804) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 98417297113124) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 9445723835731228196878) (lf 17114816747) (lf 17114816747))) (node (node (lf 103914654638235) (lf 1144030866671910996) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124558541550665754) (lf 8855446079352376918102) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321377) (lf 1153057310265835630) (lf 15101321377) (lf 15101321377)) (node (lf 70926084087873) (lf 9445471640749164757018) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 9445732868219250393148) (lf 2483101701)) (node (lf 1351843) (lf 138552693194836) (lf 1351843) (lf 1351843)) (node (lf 17248559293) (lf 806234502648332300) (lf 17248559293) (lf 17248559293)) (node (lf 68727060930667) (lf 5682236762817187397644) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927837191354310790) (lf 3252619) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12684992677) (lf 9150359772062875484200) (lf 12684992677) (lf 12684992677)) (node (lf 14430134419) (lf 1071938083161489428) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 5682263785514463297550) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 1080971124227833896) (lf 10805780629) (lf 10805780629)) (node (lf 101716973625493) (lf 8412580087702768582708) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057749) (lf 999902483382517820) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 6051252713483388846100) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 1144039662764933220) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221977629) (lf 9372026978707803340900) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 6051171642093026263048) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506746634698944) (lf 8781650062872800903194) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 9445732885811436437596) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 139654083887216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664488512367419398) (lf 666610813599121422) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139104396091565) (lf 8191020978444014092300) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 13087522846) (lf 46732801187861) (lf 46732801187861)) (node (lf 1360121175480778766) (lf 8855337967672552390696) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1761367) (lf 999897533902471194) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 8707556835206096961550) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957989897410068490) (lf 1135014320561684532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564851) (lf 8855446067257749012544) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520916) (lf 122053777408070) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2089087) (lf 8117414150532183326740) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 92369446043676) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 630578718045208584) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008066820260004) (lf 8781316786604770230280) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326217) (lf 8781496943784004911136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152083657170950) (lf 3408215) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745419399) (lf 8855337961075482624028) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 1112510063769780238) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332299202606) (lf 8117288045344570212364) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822122132367603810436) (lf 17047249022) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403384938639) (lf 9372026945722454507560) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711852233) (lf 87968916750368) (lf 16711852233) (lf 16711852233)) (node (lf 2089207) (lf 8781388847497343172622) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069845) (lf 963880284506996808) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120705081) (lf 8486529204579442917448) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194702) (lf 1153057309057876060) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841345) (lf 9445732846229017837588) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122608365592719) (lf 125355600674856) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 738665109102297096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7584145449) (lf 8707583853505326350344) (lf 7584145449) (lf 7584145449)) (node (lf 3227925) (lf 846766894597242916) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 9445804912619148918820) (lf 1335429)) (node (lf 123708011454623) (lf 125357211287616) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806208975238779568160) (lf 1153019920025387016) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742819) (lf 1152996279988043784) (lf 7315742819) (lf 7315742819))) (node (node (lf 11544002701) (lf 3260781) (lf 11544002701) (lf 11544002701)) (node (lf 128655344124076) (lf 8486313008707584557086) (lf 128655344124076) (lf 128655344124076)) (node (lf 16175079625) (lf 81368558493716) (lf 16175079625) (lf 16175079625)) (node (lf 17248952559) (lf 1071933684510670860) (lf 17248952559) (lf 17248952559))) (node (node (lf 18143619751945) (lf 878300893987373086) (lf 18143619751945) (lf 18143619751945)) (node (lf 417811) (lf 8855464070661142249516) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 1062947929356861476) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 8781713106670514438158) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 1135024766928781398) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393243) (lf 8855473106447699329120) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843421) (lf 5903588682303826657288) (lf 1843421) (lf 1843421)) (node (lf 141304359002337) (lf 8707709964190497603610) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 106501) (lf 3522875) (lf 999920069864292422) (lf 106501)) (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (node (lf 17248559265) (lf 135799081844748) (lf 17248559265) (lf 17248559265)) (node (lf 68726792478765) (lf 639588117598289932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 7084360464600666636328) (lf 15906349229) (lf 15906349229)) (node (lf 6241820755) (lf 806232304564568090) (lf 6241820755) (lf 6241820755)) (node (lf 2023603) (lf 666610814874189838) (lf 2023603) (lf 2023603))) (node (node (lf 101715631349897) (lf 1008913530458210348) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702322458773) (lf 8486511179185817124916) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492374438441861204) (lf 1112518862949941308) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224653501) (lf 8191075026037589147668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615939732) (lf 1144040762276560998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311901) (lf 9150666050922397696102) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 8190993954647226564616) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 9445804907121590779930) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 8781713150650979549278) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 8412471985918548705304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528713) (lf 806229005224329230) (lf 4899528713) (lf 4899528713)) (node (lf 1135039063399415980) (lf 5903651734897633214476) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 83418980840614172431630340) (lf 13087703092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1433743) (lf 8412724196293774934056) (lf 1433743) (lf 1433743)) (node (lf 14967038163) (lf 1112518860668239898) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 6936696425724523053070) (lf 16712114357) (lf 16712114357))) (node (node (lf 837756402579759250) (lf 1026927929907249210) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564823) (lf 9298185939426093072448) (lf 1564823) (lf 1564823)) (node (lf 1135030266232471708) (lf 135805524607046) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304358887647) (lf 9445579723841686962196) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357615247) (lf 109961632350236) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138589) (lf 639585917299965960) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449927751) (lf 6936669400828223897608) (lf 7449927751) (lf 7449927751)) (node (lf 3260685) (lf 1062937480237989920) (lf 3260685) (lf 3260685)))) (node (node (node (lf 900803497552822404) (lf 3195229) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 22542605918217) (lf 8855446047466539712540) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1112518859862933518) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 9445453618654073847820) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822230220957885309060) (lf 954870333587488792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953444521) (lf 7084360466799689891884) (lf 12953444521) (lf 12953444521)) (node (lf 15101141145) (lf 999887084515123232) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259515448) (lf 8191201123528620867598) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143888187405) (lf 1035937878545055816) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 9150620998433449492552) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918370892693662) (lf 1071978769118249054) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023743073) (lf 6051252716781923729434) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8191210140627843104910) (lf 105564659515436) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 1112492471180820488) (lf 4228341791) (lf 4228341791)) (node (lf 8121098341) (lf 738665110377365512) (lf 8121098341) (lf 8121098341)) (node (lf 3424537) (lf 8781496945983028166692) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1071960072789737532) (lf 1597575)) (node (lf 864779649745649816) (lf 139650862661696) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11806492703664571351072) (lf 639588120886624268) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 16846266603) (lf 9445723832432693313544) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593097067773902854) (lf 3244399) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 33538124849165) (lf 8486511167091189219358) (lf 33538124849165) (lf 33538124849165)) (node (lf 16107962574) (lf 999897533499818004) (lf 16107962574) (lf 16107962574)) (node (lf 17248952557) (lf 8781641047976964751372) (lf 17248952557) (lf 17248952557))) (node (node (lf 88520954929301) (lf 1026927928028200990) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466515) (lf 9150620983040286703660) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 1071946879254511652) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492573) (lf 6051225691885624573972) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521223348365) (lf 1080987068958376032) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548349) (lf 9372026976508780085344) (lf 1548349) (lf 1548349)) (node (lf 15101304993) (lf 8117197971152999383048) (lf 15101304993) (lf 15101304993)) (node (lf 141304224751857) (lf 999883785980395546) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 1062971565098647622) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 136354743648356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 6778691657) (lf 1112511163147206668) (lf 6778691657) (lf 6778691657)) (node (lf 13429788193594314407980) (lf 8781289767206029213708) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 15906218149) (lf 8412553059507934543912) (lf 15906218149) (lf 15906218149)) (node (lf 14832804051) (lf 846775146571595802) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 8781316789903305113614) (lf 1859795) (lf 1859795))) (node (node (lf 6789122479188201341064) (lf 1026927929101942830) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002857884217955877012) (lf 9298185932829023305780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839492374438441811996) (lf 1153024867290284083) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664395965) (lf 6936714443421567451156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1302559) (lf 1135043458626453624) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 9372063014101892137072) (lf 68723570745373) (lf 68723570745373)) (node (lf 827429) (lf 5682263782215928414216) (lf 827429) (lf 827429)) (node (lf 3326211) (lf 8191093047033168429088) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (node (lf 6912548903) (lf 8486258964412544385052) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 806234502782550030) (lf 745551) (lf 745551)) (node (lf 69826572574823) (lf 8117261023746805940236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339626131) (lf 14228676692) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226767) (lf 8855464068462118993960) (lf 12819226767) (lf 12819226767)) (node (lf 14430150857) (lf 1112519960179884058) (lf 14430150857) (lf 14430150857)) (node (lf 16443547861) (lf 8707583856803861233678) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983952621714) (lf 1008913531800387648) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023575) (lf 9372026958916594040896) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 140749501890630) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099734106302) (lf 1071938082557181972) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014166282383) (lf 138548935098396) (lf 105014166282383) (lf 105014166282383)) (node (lf 103915996946589) (lf 806225706286743560) (lf 103915996946589) (lf 103915996946589)) (node (lf 135255904018598) (lf 8707556831907562078216) (lf 135255904018598) (lf 135255904018598)) (node (lf 3211535) (lf 8707854082677108604960) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900812294652502148) (lf 3342685) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 2751766537) (lf 8486529180390187106332) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 1152999578522771470) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 8707601870102859120652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 5838725143) (lf 5838725143)) (node (lf 16174817453) (lf 8412580083304722071596) (lf 16174817453) (lf 16174817453)) (node (lf 1008923978503880856) (lf 1071944679626792992) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2056315) (lf 990869989521670158) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521677) (lf 1144024269602144328) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 9372026963314640552008) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 1153057309192093790) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889590881) (lf 8191075029336124031002) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 18144022470681) (lf 136350985551916) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 990866690986631176) (lf 12953575611) (lf 12953575611)) (node (lf 8120999977) (lf 8781388844198808289288) (lf 8120999977) (lf 8120999977)) (node (lf 3244315) (lf 1062939679261245476) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p38420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479673781711ef9478e35c86250bba1a1250aca1f142a1dcc50d51e18b0614ea8efc31b07391fee3fd80d311721faa8eec62b0d85476e1488474a30f16242889186a3b304e411351d7845e0a628eac627052d474e00991caa3a316148c348a991521a928e7c045032602e407a51cd803a094a8e5c01d049d20164458804a393130c8e3d1bb0d85471601b85bb217d45e600f84748fdb07a48bc407191761fb2037c071000201ba8e1c4df0add470606c87ef915e1fba8dfc7fb1172211a8dec4df0ae146ee21e862908e946e631486c2a36f015c05551478a22451a8dac5990aa546ce31286230d8546c60258068913300dc44c808aa35f0e2c14d51ad84aa0cbc1b048998fb2221c44c90bca2ef076c8bb51ab8b3e126a8d4c11301dd469e11a829aa34b010c09b828b00fd468e35586b90e95462e023918aa34310f4361519f845e0a4a8cec22f049d2b060c6809295772b041d08abaa33715f429d5199865e03ca89ec5a9229d118e231845f2279465e0958076a32b00540ae519388e60a6a8c8c2b121a1463e02b90708fb720f43ed518d803a02aa8c5c2b10131202e451880a90ef22ec43b51898c4e1a028c3c4c70aa14616313829b004a11d28c1c62708e9460636d8744a2ff015c054517d81721d328bdc627053545e605c91778a3a05628bac1a7012545ce015808a8af31bcc3778578a2e31bcc377856ea2df16ec2df9012a2db0d4436085da911f223c222516b835208a28b4c433044d459e015806a82b70e540ad51658b7a09128b1c16522aa02cc89a4801914620028b0d1611db607a47be516183c2076c765515f85760c0a8aec57710f9456e18f831d004d456683a863ea2af0bb40555131806e44c28aac081006605dc04441dd83ba077c1b051538066023c83a863c8aef221c44c45738aee11ac2b9467788da11cc2b846718cee19c423a48258dde102c41247618dde1d821e9c3d30e1a1d128a8c31901c60de419e514f8d2e127a8a6c0690fbb1f7445c87c6a29704bc114514986960d1c0fd51478b12154a434c86908cd1f2e45787ca918312d42a748b191622302449c8bb1125451636a86fc871f0c4c0a1838ea2870c4c1c7514186960d1c0f846fd8dda0e1437e513f8a1e07340a4513d8166052289dd12d011544e63ef88499176212289bc7410aa544d60a49133a0f21f42898c089225f110c896c7db107a2142895c857115e1f82894c13300ed230e0668326905f230c417512782e6374a134c2690bb9449637686fca1ef1bb487b5123897e1b0a890c6ed070a43da88fc40f0cfd0d5e36c8356a23344641294823830e397a3e1c7c310450c9e1888326a23b1bbc383875ca2370c641ec83750dba0cf287fc6f121fd446632587489163230c458464f8c9e1d2288bc6d90e8d0cfe18c833e91670c641ba833c903f059479043578c961d120fbc81f116507ce0f9835703ed445622a8f7aa22705bc72b5111841a1f4c45d8808a21f1b64325910d8b8e1ae43a1510b9e4205cc7a748438f86210a884c5970aa1441e2cb854e8fef22d43fb51058dda1b4c87f83490df9440e37686d706f61bf2880c86d0fe51fd640f87f4a1ff16b42ee481f917e207a412c7130ec11f163e28825068543f603284551b8d43ee08c908b8686422c3f950f984e219d42ef50f78da21bf287ac17f1e3920fe35e8360882f20fc20b50f38e0e1d0c1618746a1e305cc0b28f34a1df0c6c37787130d850cee18c833aa1db1c0c1c6c313071921b6461886ca1d71c1c3af50e98c42421a873c59b025e43960d18228a10f08bc14a4ac981a62b1e42687f191461fc23a6c51702b10ce618c83388e931d3435487488ba31bc413685b30bb5172e2e586ab0ba12b0e5648ac30ee62b1a003c0070002142c0c48467011e421c42f50e396aa2e7c3c58ba2a1c30d1c1aa828ea1bf2d6c5de876f177d437671d8f0903123bda86dc1db21b302e40ac50d78dbe171a3cec79d080a1d820cfc19f21ab01140494427886a109c1b0488f909e18343dec7bd111d434e16490d1808e0252867c895109722bc42544d58dd61352866c045035a024a865c5bb0d1e2eaa15ec2bd0129432613485dea18f09c42d685daa133116484c47c18f822172862c2d90cfd430e2dd90c18062111285fc08b0f771f543dd884b088942f62dd863ca1771f5c85cc8a310f542de2e0803d088942d601790b384fe01aa858c62108e942be15c8654a15b1a8424f50ab807a111412290a9909e20564438814a14f146436150a5872607640ab50a38d26186c32a50a18912127284fc51d08e941ce01a907301154276392864081170204045509b802e424284cc04f00d5425e00b909585720252050c0830141424e244886ea1230aac04a486f85ae02aa268c4d10d4a21bc847c8bf1151214e45c8852a11b0d0c40e908b91862092844c28900f1421e45c87d0a10b014405050838d264206243849ca0d71044383906aa0ff0afc32a507d8fa241ee45c87dc824b04941b0507991721fea83bc7fd11761f7a83ac899110e1f62839c24110271f544578812a0e31224055506f88da126a836c4a309a141ae377856b0f2e1d82834c6f104d20d82833c40b0e260e7220ec3f5040a10722f0c2710bc141968328bb70bf62b9a832c5e30bd22bb2831c5e30bce2df2830c2690bb5041626e81050a0d417e1b183a10831) (ReplayFast.packedGroup 6 0x572976c27500d54bae22d92d6a5d30ab432a52e78042094a972c48325120282971d28921094b8622880f7a2564212078c0f7002a03c296fc2b304a54b768f49166a5b718841568294a5b30a7404552d7805609fc948922722cd4b2e2e285c325954b5639586c2a5a7191c23a52d18a3e1b0a8f3c73b0e5620348f386c2a59f075c92852cd8092094c01080eea59720342a985510e56448a935c16b24d54b268f48088a58f186c15f92a6a58b061425d88aca58712ec06952c188aa4aea95fc8550fa6023a95ec8bf00e94aee2df8444a57312ec22142e1857e0b8295bc7b30f624ad63838764a567102c3898764a563013c22b923588f648d2957c5ad0bb54ab62368654a557077405480ad00ba0ba2954c0a900ba0d82953c6950ca94a964008466a54716dc32a52a1a44e110a94fc2d721d144f6286814c85c3010c34a8289060e0b8418682dd024a44f209bc50b0a71049609b8124a53b477c35486b90e1a173432c529b90a24a663ed8088a52f1f440445295a526110a947c5bf08aa4a3a949c853108d4a462df845b08894a3e22285d7108e214c228528d8e1a109421b91df03221d1a945c70d23ad4a2616690e8a50f101c8ef528590aa1f4c04452838db61d1a940c2f7052949fe42987c6a4cf499c93c527d807616ec91d527b8eae15ba93cc0b302de052293bc717073949d61b09273820e49c60858026a4df41ec04f526d90021f8c04f526b81660522934c7df1092430a31ac4bb007618dc31a853d10f648ea933d1bf2475499600d8076a4c70aac8fc5261a472211a84fc48b213d497e16680a0a4bb08ac8d7525b88ae110a92cc13900f9495e9038074a4ab0b6434052538bf217ec035525183164362927c2d506c1493616b80aca497142c4345249831648a2923c613248b0b3491552438a1a052a462c4370d320c2a41bc837118949060c28033011d48fe232853aa47b062c836523b89761122914c049245148e62868826a46f1434059814ca46b175c228523388a248c63359215914a216a8f1c043051201d28e4c425242946f60158088a2c744d4114515385a60d8289fc04d013d44f690a8074a26b047c0968360a263013405050f188da0a52836c0b901dd418e0e6888120bf002404f48bf850a0a341b048bb809a1f4483d80a091730c6c8e448b5891a46f2457c6b123c522b60409130915702148b148a98102454a453c037217d04163798104914700cc89a488b854e228a443c48722792206042913e90e305ac878486b8dd641b237bc6e50ded134e37584d28eab1b9c3aa47538dce1d4a0a7c085029d051e0428146829b02140a6414b810a052a422c5e520c5052604281488147020c051432586220c92194c31106510276041809c814b020c052409f8106027a41ec3f120bd02260408088811b0204046408f8102023a41bc845106d1fe642287f88fd322d43f447bf907a1efa41dc83d1075205e41e8816900720f440147e5907a1f92415c8bb1055004645d8010816b222c05a4867911621c2432c88b10d508b6453822c90c722fc45447b7917e1eda418c8bf106120e644388388f7322bc3dc4857915e215a413c8b9104d1ed645c87b490c322e444046a5915a1a9242fc8ab0d49119e4328466905b218c233482b90c2119a414c86708cd209e42f8466868720b41a1480f90560d0a3f4c82906851f9e4138342845b203c11640b58fd202d23dbc7e7016900463db80108f7f1efc00847b98f7200423dac7b5002145b622d85bb00624802842c47d01064212134c6f104d143ae37790eaa1f31bc487c479d8dde1e72863c6f1218d432637890c8a187116c861475d8dde1d723b2c6ef0ec91d7e377875e896710ec25947638dde1d8a060c31f01810cf618c833c8bbb1bc42ee45e18de217822ecc6f10bb1418637890608bb71bc42ed45df8de2177a2dac43d0b69137637984dc85df123c17746b78d6e45b2917c48922fd48b63cf9120a1d30acc87448a385ae075c056846d210d228625a85508cdb19b42b288a1110b228c4425135810205ac0599135011d48ae1539086a4530d84096832f01d9489e42487c8a44b0a9c1295223849e1b84459480d8a2a2032910c5b704a5487e235855085b70b6c1b048a5910e229290ec2a704a1486e15382d7045e0a4c843846d0c560e7405652198ea219b290bc23901a1455e2479156a40704ac90152158866481a909c04904a5484601b82a30b8242fa907c70d0531483604187c90fbe01a404f8113037e0882903c059240d0b8621282e10615482e0d392098556025a903c05b06c1480e90180eea40b175c3055203803601d2900c445219e18f28ffc1a723fb00fc04947cf907a1f3a8fdc1910e9901fe14e8613059a0a5203ec07d002601fa8fcc62705b20a528fbc59d093d47d6392853aa11f013c8b3425986861a94847882684a3096400b825085df017c17780aaa3e712a429151f183c60d82406c5130d851ff645d87fc8f831f0440651ef804203ca8d3c629234d47b68f58e6b1cb605a474351eba3d605940bf8f92a3d73f240b98f78a3d31f243e9c8bb0fa5479e21d8474a0cf0c6c833487b90f6228c4264a8d8e462a32579c01b01512bc6388876095b32bc456c877315e50ba61748360a393154c2a8870d0db647221cec31b08120e728f2d1e502fa059c0c08e5ea3cb47940c481751cad)) (q (ReplayFast.packedGroup 6 0x8bc0218254a943013404e548d881a10248bd47c3898a2032352c7c30d492dce028847d01492a16a468b72917b17cc542482f905e22f2a4fc6050bde2ddaa4ec5ed0c06181c573549b806e44ec221549988e611aca4bc6f10dde19eaa4ac04d00d5524e2398099002e0a62a48c04901d9523e237835300c2456a83bd07711014f1602480f101de0c649e2548da91a523c30385f915c1523ea468aed0c022eaaa46c6030c1217f456f4b73a91a2dcc5b885ff16f92dce2fd860516e552365678ad10bee2b2aa45c7d1011549be026926f0fa152260df8570a90f417c0a45485830a5114a41d0bb0a71520642492b8a8ff0a6414a840705ce0d82a3ec05108a14e0e0b19382a8f711cc0aa829aa8f300dc9fa547780ee01e41338128a8eb42e429f5473807e4252a38c489093551be3a88564a8db06c4a35c2c1012d51a600a8092a8cf0e0c1475159a2b2023aa32c42d0611518e028844ea8c314740ed8570a8bf48dc06c83a70a795176392853ca4f3143493c545b8c420a62a2cc87b0a79515e401887e825b04b42198228a8ab110ca29c87b0a7151460958041084a10b42199303240e02dc95e544f83ae02a2a26c1d7245d04c6098944b865a03b2a24c15d288f008414c5445806606140445443809e113aa20c173287f00dc044543d817250ee1ca815ca873440c12746758cea1782135c02722b609ac1b0411d81f2080c08e54378e121c2c23a54358026007412b543383be02b2a18c1a70aa14f7601a85bd27b950be313922aa85b167c24f542b87fe477aa14c21b07ae10e21b6c6cb06da0ec446154278f2a103c33c90eaa84b1b7438691df068e101c874833aa84719cc3b146718ce21d7a8a8c3e322a150860668118a83f05441ce541da83a2b4456685e515955076a0e85ff0be62dbaa0ecb770bd22dcaa0dc61b0cad50663838760a337142c8cd53c98106073428793c9013d505e288848b08e94b76151808aa437022c00592dc8c1b18343de885a9117222c90d5415854e08bc23985170a2a421c9438298a82710443b253df8b324f7aa08c161281f0a74047540d8c26502e38d8656a81311b433bc6770ade10443af54078f9646a29cad39521b15016309882aa80711cc32a540183224ffe28b8550a7fb11cc2a853fb80ba109a991c02d26454fe625f84c5260d4fde01593f582fe02229f9c1a7263d049e09d812706c149ee245927aa7e349bc3e353ef88ce42e429b50db8316436a9f6c1d704414c1632d86550e124c129f5c7b90fa94fa624681e101514f9e21b8228a7cb10dc18653e38382027a40bc81711351f9e91a861527611ede3db87e6a7c3013c964c02b25914f7e39a854ea7bb18f49edd07501154f66286882aa6274c4c36153d78902072405153d5a0f64eca9e9c51d03f14f463ef93cf9092110a9e6c61b0d014f2e42391a8a7931f9443453c7806211f422b913f227344e422252f58c4e4bd29ccc48327314f1605b8360a7871c348ef4241a15209029e0c02701be095a9dfc275060d4ef63e7806aa7774a4c22241ed83da02a29dcc01b01e54ede2d686c2a70b146c9c253b5807a170422453b380a211f404f53b190ae20b28d4c031088601a425a91a8a3a314440d691d091831c6c46053a9a752110a9d7c03f21214eb60cd8092a75712ec95c93a990f604da9d3c7e110ae48d29d2c71f0b0614fa9d1c84d10a21fc43e7939fa73e034a9d0c5530aa21b6c38486c2a73f002403447bf8f7e2144222539d81664d6a9cdc71308161d7a9ccc1bf227d4e5e22d9227809a00ec991922725714e56204815ca57300ec95c5393891a07a48bf5391839215fc9a4538d809e00b422c938ca71f42e4233538da6464e2e3e3938990a648d29c3c137267a1f9443f53858c5611d29c1c02d009a4c8c3e487c70ffa41ec9a05381838244fa063c0c704894dfe42b87fea6fb16142a7537b80ae21ba094c13d02520d829bcc51121614dde23f882685b702a416d80aaa6eb0de419e5373958e110a9b8c7bb011d4dbe0a8829aa6db130c983536b845e4b7a9b4c5110b0a1542174c2e505d14d9e0f681ef06c10b6e20682da826f15fc09b5365832e02e40ae53638f921f4c8de53618faa4d7e42590c2a6bb0d1c0fa535b83864d662878148a6af16642a75217a42e1ed2964c17725924c8a8ccc13523314d5602e805f06c147c60f391f0a4db14340e0926d02914d4e0989206a6a3007412a534fa366427a9a6c13502460d829a5c04906754d2699e820d268f202c3f1506d826641b29a2c19720d94d0e05c9338a67b120499e53418382118e231809ea67f02cc069533d8392027a99dc0b900824ce6263813301dd4cde26b84b2a66b1154993533380a211f40e081652663027c83e8088a44b08bc912532f8e76132c2aa532d8c36427a995c27f21314ca60268068a64f00dc2dd93258f760222991c11700d14c8615c8098a63f0b1404b531da25a48ea98dc08926331fc43eb531785a60a5298ac481039a028a989c0ed0dc603ba988c70d07394c3e26380f0889b11ec2eb844ca61b04e48f1530b8b7e42fa984c7df0fa6022a983c61f260b1874361530381da03bc371833aa60302cc0b58880a5ff08d42e652fd849e094c2e2833ca5f71a7c39a8656a5f3114416692f78ba619fa97ac2ed05354bce2db8444a5e320ac441528f88f64a3a977c5210736) (q (ReplayFast.packedGroup 6 0x93a218c1a108620fbaa85c28906195426163862129e5183e2e285c30d85182e37a91030c1e182c13a85b704a119b605480ab037e0b3433655078e4a18548ac5505839252e2a81c395052d522623e9488a3b316948ec51d78566475a97cc05120f6214c97c80a0a1e30b5c04a8013002e43c4055529d8556188404a8017052a0a6416a929caa030b2c04b54a38b16528aa7fc50d02d205228fac1810afe142c8fa54fd807e0ad404a54fb82fa023aa7cc03708855226429907b00a2518c04f84cf291153de2cb8498a9eb116c02692d6a9e708bc1ca8298a9e3013c22854ef8e3618eaa76c477235553ae2c3849aa9cf11dc24d48a182c2228245acf5f29ce165c23b847d08f23afc7b685110936127c229845d1b9e00c4a7584b5116a137c277844303de15bc42785770d0e11dc23086a30d423dd43af8f710d721c3c2dd90d708ea18ec4d5877f133553aea738477093e1a1c23c8f6d0a2211842a7871b0d423dc486185bb29d114de221887b0a6d539e7af84791eda11f475f8477195a32c42c5849f29ce3cec0f080a9015a017c16f82fb024e089aa74c84f0aee18eaa73c4771ebe11e47b6858b093e126c229845d1b9e539c72980310d0e11843508f71218645b4428829d0f9e43449958f48a9cf3d9c0bf93270d423dc2a72c5a30941538e846836ca53314ec94c887ea9c302fc25954dfa906023aa10c3672841537607f886a8def0da437b534b81e202e436b837b269603baa6cc19b27fd535683187d0a9a3121426e54cf830605dc7e654c586e243ea9dcc171287d47be22e81330a0d473e027845700d1113e23d844e940b008400b80f293b301248f7825693a308bc12b45ab894612f212cc5ab04b127260b2943e842b0dfc21c41058b2e1b4439f87330db21b6c39d86dd042a27248e78e2920661aac35689d9020a281475590cd034e50c47b980930a2e011c7da901502da0c8c4e84a05940a4ee40b081710aa2145c7da53b982264ee29a8c01326a14ee6015808f0faa1f2c42580692772013478c410588a604124ecc6d10e7e1ccc36c873b0dba08544e491cf1c52044c81986ab1fda2764755817d2989276639d87330e7e1b6436e821513b1532619185bf04fe2ae24ecd0cd13b23dcaa62ca050056023c3e887d520f61f2c42593b91e320134034933d08a64164a51c48509354ee601584890936127c229806f00d2012c8388675088a17fc2f48a46a39f11749dc49d9a06627648e79014a7731b4436d86ad020928362df9324940f00f494849eb809203cc01082549393085439f873b0e6640cc36e86d90da2272475590cd1ee627ac191901513b30ac412849c9842a1cfc39d873320661b7436d86d90da21c6ca6a8a0527723dcc01989d9011e152c3ec87d1107241e45068e2929463fb44e48a07078927264e48a0786464054021935123c527264e4820b140d528e71481911f6a02cca518413044e06fc0a383a113d5528e1e2832329464052506c7330db61cec36e873f2066535436c821527723dcc36894cf208e53144f5c9eb141a17fc50454c58e661b6439d86dd0e7e40cc10a8a050066023c3ea87cb08ae22b40668068a7731ccc36d873b0dba1cfc81994d5042a03c40d181971f6a00dc04487d10faa41ec83c884b277238a4a6280f300924a4480a54c59fda006c058935b20b2531478c848d10dd53160e0913f08be05229dcc041277201d2502c29d053e094480a42158e7e1cec39986dd0db61b6410a94d1219a3dcc502803f012a40cc8e782b12029473e19185bf141128168668f73206638a48e78fed034e024c4ec8047202a0c8c50280cb1391473e8668f73005a40cc8e78117298a1f243e9807129915346368873f0e661b6c39d86dd042a3aaca6c8e29005640cca6a827501121f543e594c529a2114c8479046a9b31ccc36d873b0dba0854a6c8f73008203cc00d94d6a9b31ccc36d873b0dba1cfc819821529aa09d4a6c82892029536e23e9462a9b300dc14f8323011e1f6440a85bf048d535e22e807693b327144e880cd13b153560b0818301e23dcaa69c0b311015346a688f73022e3fb42cd8506a9a303c42a58506a99f013c82354cb839a44fa8e7c17902ce3dcc8e78fb4a98b09d422d806e842b1cec39994c51c52044c13a873f0dba1b6c36886ad020a114c03787c90fa601c401894cb042a3dcaa66c1830111532e39d8733298a38a436d873f206609d408986ad0da21b74082845300de1f243e980310d5e1a9c8668eab011205f4045816102e23fb41dc83b3053e3ed408f8a03202a02e41418425245108560899033299205840b6817903063ed47f68eab0a2e024ca188015042a1d32a64d03301123aaca64832323224052a64c9d101a2066c0598fb4a98f0a7c04754c58db61b443568073020b165c27e849b090a0412080c1a7012d030608080c0a9871d0439f85c6a98315aca5fc4110ec552f62df85bb1dd9527e372837301f21fa2568d49f15a217ac56654bb857e506aa5cc04d27e201aaa5bc1a907d552d608181faa967481c01354b1806201a28a6c03701150bae026914d01410b9e17382eb06c152be0d487398e72155aa56c5c705661732831d07920f6120483146918d22506aa55d41f2856089a854c4452152091aa54c6f30dda1402a53c04d00a23672992c037264904260848026a94b0c7411a880ca947) (ReplayFast.packedGroup 6 0x414261d36101150416948903305923a3c6a282a31ff208bc90981050b6e130c7ab932b264a05840bf816520523e6ca0a80b902ba165c45c44c389860b24747803102ee455499287d508a6212ca7b923b20510416948903305923a3c0828f5726c24552082d29120660b2474782a31ff208bc08280310092094c13a90992041484e1648e8f006211dc24484851dfa4084817804d08ae0724a8292c9278e09d47ab85b7242556a601886210caa16dc222932b88ae4082953c50b0a754a4622d82c91d1e4a447fc95a325ad4a4631084c305923a3c0188d451a820acc87491d70caa195c16684070b6e1b642e1870d088a4c943a3880d0d86477c4238161087602fc83d815908ea06fc24494a11df9130e3508687020a40cc30a916d020a185434382c91d1e35146a082a31ff2116c99390c30b7605840bf816502ee213c8148f9b1eae15dca0a80b90c764bbc38d85530aaa125426184cb238d041681a869b206a121c1648e8f006235146a092a72066186c948932b10a21f6c044808b27ee059414e90291f36506c39581050a2e4e7e23a91a188764682995c453254e40cc30d82c91d1e00c422285b70caa0a7404587d50f9600c4810932b273d4a4681a92a72066116cad48851252156a624382c91d1e1f6c9fb94f720514a460188445252216dc9cfd2c71ff14a9e24382c91d1e4a9ca7b902926c251e2953c2c91d1e114c908942f1ff10b26810939f0f8e214c3e488490062115c22285b7009e430c948923520663fe481a861b05924a9a9cfd39f1eae011415ec2bd20414ffe2f494f0857b00c499582bd1ff14e7e22d95ab27fe4e7c77e95a9012d56ae01885970b1640a481784bb02f64ea29cfd39f27fe3bf4ad4d383244e3e6c0cd9028a7ff122424f9021009e4e3499190350f921a4c42490c320654e7e9cf809300264ffc77e848920e20bd424f55a58d2640d29ffd383244e3e6c9ff9028a73f045c01884b5273e3e6c059816301a61fac3f890790f9a4e7481794a308a6568c991539fa73e12d4018845b08854e7e25a81170062213442887f10f9e5694814817b08b64e7aad2c8510f9e569477e95a7809a116c99155a58336145c2448093012e005400c91db02b94e760b1939ca67f058c99f55a3809e4082ad0c39d05254efe16693bea1031a6c840559f8a1611e441346258cfe19f420886252b3b15ac3b0559b88b21f9a86dc51d21b556663108294a4ef1a8424e415582aa49da6a1c0c900dd090612084449a7f07f469f91fd08b6383269fcfd1263e40cc6a1884b1a7d350e6a19597a3fa38326a1cd430fc2013401880690226565c04f81bf2b01565e23e90209a871f244248d3fa16e462c7fc47f38902013405082cd0ab2564c7cd8fd10062020c28587f30f921f4c424882b08864ae430984b51eae062c09780b901de005c02295991d1d1fce2858481009a028404f81cf07f61564ac98f9b1fa200c40418d3f1a8601ac034837104ba1fa43e2881b0fe6565c4238851104e1f6c08c94451d1e063412e82d1263e1854819559981160a7414a5597a5720462a31c45728c542ce8c88ff90936114c859559588a6528aac9c09b205e55bcac8c481013d563e0d38093008e3fe48ff8e0d009a067c7ab803b08b609fc94893bda77a2142ac6c485093d562e2d284a0a6ef142c9bb55898c2a1a2431e55879a82351401f91fd2b0a3bf40b0849b0af6561c03b8113269201448105587893615ec24e8d411a8a00fc8fe95851dfa0584a8b804b05fa01f4089934983924d22457c8af23bd55062429540ab0b015c9179559231d20de22a90208ea7122c2ec468387f21c141c688370ea519f6341846d0cf9560e05c8156823f062c08f81d52b031694110557f8b52127aabec4db0ae150be16c942ea3db05ac0b78e9c8dc747948f640e98dc603a49ba557b8b4a127aabcc8150fb2022aabbc6cd064d55d61ba833b8dba0cea37bc6c70ded55ce1448252aae3103c3b1556f9dfa0734817526fa4de46f296ec03725ba44b49da481390260912ab6c5550b6e52ee25a84488eab1c143aa5363805601349b1806a8d2b1a54a5d556b8b6e4c92ab4c4030871559e1bd833caacb0dec36b833aa5f311f497c55638d3650b222fc45f013d03ae37180eb1165558634f955f8e6e195aaaec7410cad44de0d49136a6374c6c068555b91c6009aaacc40d28ed555e26384fea253010489455558da61bf2aa9c7e5111155460bf808caa9f010c195828b049d553628b943aaa971cfc36155438a221214aa1415b8a2e06740ad55498b2e51c2aa3c36105d20e441495545872a055aa1ec195287946c6244859f28e208840548453022646c2aa1c5870ae943560c990d4a9971204a6555418b26126aa9fc7a7045154f61bc8338aa77189c342553987320a4aa9bc051246954d610f84f704495316898825d009a027c015806901f20feca62553386ea481a878c2ab21e154c6099807caa5f013408981bf27e34fc4034552d853a0c0aa95c38721ed473600991ccaa5311eca78523188f648c4a78552790ba1f94050552588ba01f2a91c043244954862d685d8aa3f1694114527fa4fe01b2a8ec2932a3700840ae5519822615ec1135517807e02529c5c15f00420a4a84cc04f08b24e2c84c516b885a45aaa8ac19b23f9544e0048148aa2302f40ea8158aa1f0ddc19c550d8666)))) (q (q (ReplayFast.packedGroup 6 0xa748fc4fd185b20c227abc083062e0c5402687b50f8e4f2a6c0c4b501de03d4199812f19cd35d601b8083062e0c545fc8cc3009a4b5c05c87b51a1a1f1c4238049235135a618780411792330c6758d23017204ac6a080751ab3047c45f4d39809631140bf8cea99b305cca20913319b1346e020906c99ff0b64a814cd9862e0c4c89e4cab80a2311618b8315006e4faca1f4c11a23e19ea5e6c0432ae51efe18b8315006e16ec22a87be8957211c222445f83b2109411240d79eae31140418317062a00dc06b943f0fa22f343da40d79eae311401b8fd101060c5c18a8161179a1ed43dc87d10fc2022c22f8cd901ae06fc04f84811aea076c67f947902fa35a469c85870955035e06b8cab08be336405c8f57188a05843a695831ad206241ca8d3888bf3d5c622803701060c5c18a8bcd0f721ffc3f087b5108e1f44a2081651ad233fc2cf845f039a35d424285112066114c24d445f862e0c4c22f814e979b01446ac40d782c23d5c62280371fa2020c18b8315062206140bb818302d635a467f8d3919b2167c28b85510aa612d43a08d810956022ca4d87d10faa114c3da87ef1096012c02680d7276a30440898d1b008601da255c5170aa61d046c08551179a0c3c1518d1b29e618a41ca93a10956057298dc0b92a894b662c48550a57b02e40ae90d90812010409595112579429601b83170622511425d90a4a45f0124a8651c1806e4c74a225165862a0c4401a8244a14b061481ad1c10fa940cea7c88a1287d40be1669086a05312ec9da4f579fa2020ca8b8c11012a025c0268029008a32ac18b83150f6a1ee43f587ff062605848148cff034e06347ab5029862e0c44810c11701a13fe60cb917c9fa33f441538d1a9fa33f441558c45006a0a7418a83111ff21f6440a91649ff30aac622803525b13f461568d809eaf336491b8d689dfb0c5c188803326353a3e288937c9c1b145c0ce85549a8b05ec9d54d41831e429241bc2a907220b5414942bd8c420e4414b41058afe142ca424057857a3a3c0828e0d006e3e6c7e8805722aa51e40448f57205205840b28041106d22e624285871171015e7cd8fd1057a3a3c02b8efd006e1f443ea907b10a6212c810845508fa0144842844528fa4cf491a82cd0b76174c8179035206612143f9c6930c3619fa02bd021057a3a3c7cd8fd1020a383402b87f31a823514917918f2ab201047ab817700863fe42df8455264946de2c3849e9f370414706845d020a38348db8efd00ae4fa4817944d1f36143c91781bf09120af4747919723563d5c81484bb030a49ac83c88750a7215eca3851978082465a8dbc1051c1a11748db528b8256478a8dbd021251611540828e0d057a3a3c01b91b710aa21249608ff92113010c84451b780a246da96fc69b2b154a2e028845500260074945884710a646da945c455057a3a3c01b81051c1a4b042228ff90b6e16ec14492df206546de91a9081206945fe24294f6a16744b49204d3f8bae223a4f1c5d7148920de9a18f9a857b0af43f9c10508ba383215ec837057a3e6c0828e0d007e35146a094a32b0a55bc3f981f313c51fce0828e0d2a2e04e42d2807d05fa128215ec1051c1a117415e8efd020a38343f9818d2042014423e819b205234fc8198fd10106528c817850b2b0e121c81a88370fcd34fe08294731c191fce0829596857b041470691fd020a3834244917f007e2b0402b8d411a8a46dcaac84531fa24e4c81781610336064c81493ab1ead04163f98e8f020a3f440cf8f57057a3bf40268d3f02c206347cd80b3216640bc83b9592a1670af477e81051fa212142c9928a857b116c99590290fe63a3c0828fd1216606347cd8489033e3d5c95c884710a241e43e79279037e02a400982bca16742cc81987f3263e3a3a995c7f31d1e42cc819810527e63f428d8c5bb088942ce0828fd10b4a568c3f98e8f236200c485990c2a51704147e887f31d1e126c229819f1eae00c4026958f20524ae4859c8510f9e42ca8d8c7f31d1e04147e884770912121c2428efd206a40bc0268d3f0c2a06349e48f9a8fe7116c0828fd10b4a4a2c0828031236240a49488efd26564e64242902f0fe61f7c3e9884901160a74ad45399893e4cae350928aa36346c494581051fa205840c8943f1f361f4483d92911dfa0134ac984850a2252248105291891242b28d8c1051fa200c49958f5725223e6c0b5943f115a1f443ea84b520f21f2c2a885090a2249ac0df91b12add4a460828fd10062145c2a884b529f2214494887cf1dfa075c8d8532ba51604147e884c7243e1a84a16529190924a2c02681051fa200c490684770906569424f528b820a3f44018903324223fe49458f57252205849959399205256bc25a95ad29f156be02485570aa214543a286d90dba03c407a81130042095c12a829d04ea022c8f4806ea73340cc995929102c248447fc928b1eae01240828fd102e63e6c05c812f01de12d4a7c884720f64fb4a1782211dfa4e6481a55ad909250bc44590351dfa120cad5c04d24194cae08285a51fa14a469939032a51740cc0828fd1258a40a42cf9327258a40a481992111ff205840b58f9b0a2e15442a984b50db6526c3a2829d0e124a2a06ec0dd004d484e2a084748987188432a42c9809a4cf2082d29120660b247478031020a0a742614105a52240cc1648e8f0062) (ReplayFast.packedGroup 6 0x336462a80b9032a196ca01815d24ee0f3c8a8807301d9465e350807f18d220e631082d70cae0a5c1e58308878700dc04487d910720c4c188829f190a0f0c8c3c5b70e36196a8bed37b18d145961998250a2a30c4c188830d07960f645004241807a0902899c2a52a0d447e24093c8a157058c9a0506d82d249b281ac03b24cd3bf604292389aeb434c94e4d4b890254126a3c2a327b934e601e928e9a4f10b4946463588ca18d2691c47d28c5344601d94cc9a1b00aca7d4ad1a93a2b42098c0410261341e1a8948e99d70dd4a144ce7807a4b0205ac317016908b618a822c999b00ec91d42bd856e0af2661c47d28f91d561fc875499770abca794cab8b4252ba651c3cf2849326e28c9336992f05bc91b40eb87ae03aa649c3d92ae931e631091d697f31b748a84bf381ae31e25e5c46d0cad231e3508654828f1154222407f828e0adc310807f0e8232d23dfca53143e1e0452a407f80fe00dc6a38083062e0c54028847d0f6a231c42382cd25822fca196c42d0619051e3df90e9285e0b3406b814717960cb42418037118e01345fc4bcb80fe00dc0418317062a2ffc02694f50f7234443f08bca991b120c8984147855a051a5e4d1c90451204622a9234828f20440a38037065a1efc144804321d208bca1782cd04a6035c24188c7009618848eb822f061e330c5e4839b0c1e10ec05f8026918f020c18b83150f721f8405047bf90220cb468688c70f7d0cb63df8147006e020c18b831500a211f43da87b9188a1f443f081610306022c842809f065a0a7c16681bf22fa43a465d48118f7e01fc4088d46918f16fc642481180fe00dc0418317062a014422a87b5002220444238855118e111491a8d110b6e4b1c06b4c85806e0a7c642808a97e743a468847bf806e348c0418317062a014422a87b50022211c42a92c1246a1efc683414f820607e20a3c07f006e020c18b8313062a051c0b0816b02e20cb46938c8d1a5a12040e6850f029e1ffc40087b90fae1f8c233804d0c262fcc020808b262a0a74166829500424ce2646c07f028e05c4693816b065a05848c38c8c97bb121485643c1890a164c8564147862e0c4ca1f87d120f205342848147037e418c3ec8839010631140268051191a01fc1888d231a8e2fe46a5858917ba0cb409581a30446154c209871b07812f7618b8313287e1f4483c814d0a12051c0df87d910720c445ee8efd096a044c2a7871b0782104c1134c8d862e0c4c6468c93038250fc89981469927020c6558cea991b05940b88ce697d3145c0c8855283b307640ad4bdd806e0c5c1889035287d0cb61968c96978f1d0432c432d806e020c18b831500a21ee43f0832d19364b8c646432d97d22f7464d8c8d00862f1c01b8083062e0c3c18a8ca3065a0a741528c93051208bcaa7883704a6481c2db8c9700a21ed4423844508a64222196c03701060c5c18a808b065a1f4264dc0371936328c2e082a32af235d264dc0371936324c14f9579118d326e310807f19361d0415b8cb58d42195a642c7d9102a45925f4cbe929ea3232640c7410c42195a5f4c03701060c5c18a804d0f6a1f448b987b90fc2311403f8c9b1796328c1528c93285e035c2418615013e20b40df814502b632025e5c6650f7f50bc06b4665809a4b92298c69328350cb63da8051192d01fe332850b065a2fa4099845d008201dc29880d7090600dc0418317062a007402587b50f721f443f0882d011601fc05046658cca0cb45f4813308ba010466c830f1796333405c8c8519ee16948cb818b0f7e08a4a9980ec990b0cb45f4813308ba01040418c848ccb0cb45f4813308ba01040418665190b05fc622804b00ed19965f4858b065a04cc22e853101ae120c01b8083062e0c5464287b90fc2027c0df8664990b012c0288d388ccb0cb466c8083188a05840c4822119690cb6852853101ae120c01b8083062e0c5464b80510f7231143f08161031205fc04f81bf190909ae332856483ab02e46a0842d031650f41ca82a908e6560c14c83e7052e075400e8017065a09aa5f4c53101ae120c01b8083062e0c545f4804d0f72429466c8c450fc205840c4817f013e06fc6428d87196b32d498d8ce6990b321464985a5085a08925f4cbf900a200dc0418317062a1ee43f087b50fa214c406b8483214a3114a3c809f17ba05845f48f57837e361e2d2812f044136062be946e9aeb0a8c8b24d698b7616fc68a4d39a32e33aa5f7c7610d011e4609a944a8a63020c2988c4500a201345fc845d0f21231e01b8315062216fc14f82448f7f062c0ec958307fe088a3c8c53101063114028804b214a44a464b4531a14a020c0b081890a62114c22a845b192e1e448948bf8885710ac1144791806e0c5c18a801b0026012c3da88470f22112425a80ef17f204ac69c4791806e0c5c18a804b0f6a1f44045829d0b6e16fc3c88bf317de0ccca1a479180363364187805b00b234e45e48cc31a4634346a092288a6305fc0c48161214a00dc0418317062a14c464b8d690036004c00e804b1eae1ed44238443096a3604077813320d91a1637085c68a63121c01b8083062e0c54028847d0f7e1ed43dc8011108e231c3f088550886111484284510a6214d429582cd0ba6178c2f2882d0c2619fc34286930d2e1d3c3c88d869ad305fc0c4816119b235a46ba506d862a0c445f785bf2156)) (q (ReplayFast.packedGroup 6 0x4d42648506a247131489152f79fa6115ca7882ed25ed478638f91e0ac0b00dc2a78553096a058489756038a2e06742a9560188aa4122affc4551c2957f66e784bb1c3950d60209584a7ff0ccc9ff51dd832e50d28d3c29b234e47723ddc08f0b6e1eea953c57f254d57ee0d78556abf345f47c555f782e205947e655f584ea0c841284739835e1ce2af9c6150d1242f269fc5bb1a7d051e01b85bb028d34fe01b868908aa34faa2ec4bb0a165172af8c59b098e155aaf7c1a30aad57b61e680ecabd7006c00980f2abc304bc2cd81a30aae088c64980f0ab6f04bc26395b6a11f115c84755cb8352572caf040c5818a01a28ccc049233157a623c928cabcf10f41188026abcb0c6407955e38266131c28355e18352155aaefc62b052957761ba8360abb7131c5f955d990964aeaaebc16502d63ce281ac50d2069575642395d388fe4a32ae8c84b140d573e23f928d2b9b211c86155cba236088aae4c4c9066e03caa2bd5c128ae49e2ae3d15d0c85571695c887b2b8156ee85b85c1054256eaae1c0a9003603b41ba821eab83143425d816f0a7156fe19780f0915f419c45755bd8de61bbc2b955bb8e4a54caadcc4f1243d56de0d180eeab6b04bc0d0833301e12fe63cc90ea81d311ac0748bf90a9d56ce074833d0dba155aad8c5bb13f556be3768504ab5b143c3f3433b867603c2ad4c445219e1902ad2c61526ed05361c5814cab470084a4855978c2a11ec41554dd90ce5372268c4b9096e13429d1c031022e4ae425d817b27454b0e95c8ac72585130620287628177130405d5593a57212ec0bd9475a8ea213205dc0bb1935563eab287c8ab0f08c42da557989ae49ea31fc6150c7d55d607a802104ad031606287b4aae711b4055556f865e27aaab2c849140d556611782af0656095aa9dc48f0dde1bc4176953aaa8b037c0135533909e15dc321550d817a009aa83c319063a0952a82c5bb0c8552be3ab94aea57700f495d54fb8bae45ba048c1ab012153ce2ff8a4aa99b292c2f98a44a95f16343d840b7816e5242a4ec19502b9524e0818360a8fb08bca3e548f804e02dc1744121824202dc088547d855e48baa31c1af0aa1514e1179087049e094c314868483ef07dc37b544d8c2a4802a12c04305165092a20c2af00fd4b0e0b48031022e02cc9614af3891a07a4579815ea7d3055414d483b9076226a399d3e90b321ca4399912329b150a61179428a86b145c2aa5429872a0abc1495425865e093a3fdc117273a058c05987faa32b15dc32042b5856a0e540cc9493232a02629f5c17b27d54ffe05c819529214fae25d8136a7d3066c2cc87c2a51b02149464c7f8a3a31fa9eec39507d54f2e20481f4a7931f0c2a8873f10191f0e2a987c30aad4eae0be820ea6cb145c9b253998b064e4e20a820ea1eb0b7c0568403061121c643890f502ee06147be50f590e243d479252e7802a4b9a9bec319063a095a976c287065e09428f5c04b25da473240fc17d02ee207a8f2c08723ca47aa9a1c1bd18fe06e20f6c05d03d94d0628681730a754ce619981a1266f10b41f752e388e6195a955c04925560944a1a825705060a1c971831d03b94aae18c832f25560d6c16dc05f05b54cae16f80aca63b4c740b881891f554c767cc8173204d3cc698e8189030a3cc298ecfc903063cd298dcfcf03123f82974c4bb28a64ae2972c171030636fa897d12f011d4b8e16f81df014d4b5e95c91bf24f14b4616187410cb542ce85992b8a583188497449d18e82274495ec2c32ab94aa60bf8136a51f11eca21528d8a1e209a936c33313b20944089827500dd499e128943524770be405540d1822e4c8c00480d0a46f1f543e587d110a611e49ff908ea433188416b8296a3af0c6418d83eca3930c7c18d815ca3533ef40b98f76a32f46840134073855a01ca4eed56513b945f628b943ca2a306440eb8af30e99431e1178314a14b1694a384d598d3a168c24c4d418e82067466cc5970aa52fce05c819517e5319605c8bf380920ccc07a4bd78a424b424e8c4730aa50c5614c9287052901fe024833313a101ce3508bf300fe18840398bd7062e0c5401b80810caa16dc22d8445108e1ed40278c6483c312340f080ac990b175c9184c7f8172057a630c6a90d7217320eec1dd25513176379810d06c1316639b941897e71a845f94c55860e0c24627c37d051d2fce31082d7052a08d494f8bc58caa173436c865693c7188414c8c7925fd0f0e23f9218861f175c170c68d0ea22eea039c6a100fe278c41c8c6100e60f0c62e8289060e0c34632840108aa0b845f985d7061e11b432a8657218e1cd4522868d18fd0c3e18891f7285a31fc21c868d06ea282a170c07f178a0c3c96382e10b6e31640be9324878701fc41c8bc513c6318418b830f062a00dc040829f190a0f0c04585b702c205c40c1817d0fa2500c62a8c4f18b21ed402592bc99031a343a88a4e93c71a84640807282631a344f140738d4204c4852807300fe020441c8c61189e062462283c30096317409991e2907312249bd413180fe31a4244917c80e7465c35090a519b201fc1878839178a313c62a819501720104098807308d611b486c815d0cae0e4c1e7920701da4af4090848503f101ce03f90a5189e336462a80b9178a0c3c03985b724ee114c992817f18b20cb46a08d5880e701fc8528c4f0082) (q (ReplayFast.packedGroup 6 0x5944a178f9b21ca584c2198425006e16ec222884f0aee211c02480812452494469d8d3d1c1604ac1449256a4a3342c38d9654a453109401b85bb088a21443e7884f0aee212442380490c5a02040269167264e09d49288d3b1a7a08bc1278253066e171c35c85af062a48ac05c811f05a648a2928c04d20f618542418d0b104e483404f871f0a12085c2cf814524a23e4a872c0370b76111442887cf108e213c2bb8f9b2c264392a85cd0b0e3e594a872d07b0102087c87296551c16542c09582890452125c03e565590a618542418d0b104e1c7c2848fd12ca754dc80c50e58c5a1c6c3a48d0b0b3e43947055651914e18c414e833303424cdc21683e70e1a18b4b2851cb809204ac14491cb23c5594621694410db2439c3a1561f8c2a1a2c31d40b7854a229c31880370b7611144278577016e3e6ca178efb1a161c6c38f8ef52a57068caf84fd18b3e154a05bc037114e0a942dd8445109e15dc14e842d03420ccc99b83e70e36342ca1780b69a171854344863a816f0c6c19981a12c3e31f41438283072244d405b8360914f18c44538d0b238a0a7415182a50b763f442168f9b2ca23fdc16c862723f21a6c243867f046a09a41834fd18b760a94151829d2a563e6cb288fd11fed59463478037088a211c427857701021854241863b104e1c6c38f85091fe2593e2cf85532c270584993552b8b760a8c14e8fd1264a058431685cb144600dc222884f0aee54ac7a59017258a05ac30a868920163e3c31d859f0e36580aa95ca170d1e28f424b8a3104521e1c3c68a412a5628fa10fc04d2652459c0898275043e584c18153f1809a4fc2685c631114e342c8e2564d8d36592e243957a9a1718b42e582a3054a592c7cd85bb0d1e00dc22288491a12342c9928a23147a058424b869b22963fdca2884832b5637d2b25c5bb034210b4151829d0c5a172c5118a172296592c343830909ea28fc3c582d90d12405ab25c62d0b96288c24b8a3c9fa31a6c7e841d5a87a11bc0ea48a78c5a52f4453964d085a00dc31694bd088a213c2bb85cb0c62592a31ac6350c75593631694bd2c91558e2439562ac970a8c778868f1446285c51e84970d3628c477787870c2a18ea981c017003a00840958075051a4c0ab23c2a32c8d592690888a72c8f0a9477255a38666568ab22c3cf02b9590ea748444ab97166cae553cf896a4f3c906564186320c6c1f3563f830606247b4563d88d61272b1dc2a906050cee09781a3098e0cecaf85639854e0c1ab1bc0b92451568ead1922eac6b0a9c14c56338a2252228acc68b0c2a4562b15c5932b1954ce2e09533216d4566390818322b118fe345863eac4f167ca1681a3243d5886089916aac331704a265617885a585aa26c68b289947a68b991e92651459615d9164ac2b10b4b0c50bf8b6e42faadcc28924b141a637686ef0f6118c6318845d2c352e1635985c6824b553c09248c58b765132318c6312c42589c46248998c2a1a2444c48c5886e00dc35185a92c16231414e82a3061a0c2413a82d90b7637fc222884f0aee1ef4b1548c58d4616a4b04862d0b9610dc01b95b9216616ec22288510fb6023c0b08173031208a4b178b852b52184c30a96350d46121c21b82d90612231433f82a921c20e0c5fa9068ab73586c2d486a3086e00dc2dd8445109e21442bb87db011e058411488872b71582eb0a829d061a0c2413a82cd2c15588635196272c4158b601b93daac4318c42dd8437006e111442788470aee1ef483c85a92c4258cc14e82a5061a0c24b168275050e0a0cb15942f182a304c70582d506c25634b178e23031e06846f093011b9d58beb178228ac67586c2d49609006e111442887db086e45cc047924102c205cc0c482292c6656a4a1786152c6b373c60a8e0b03aa3782b19c71b09f61ecab10c5a90b7600dc222884f0f7a15dc21b9621053a0a94186962d04ea50bcb158e1d1956382ab10d61b0b5216ec01b844510a21f6c4278577086e45cc0478161045250bcadcd6210c2a56e470e56218b7642f4ad486890e36588470e562d8b7600dc22288510f9e211c83d804d00d24c9c035811302c209d4111961306095886b108556ac1701349b1916702c21f1c112907b2c1558a619083e8ac2b00dc8b9804d0fa21f5483d87cb00d201ac08982752c2918c63519627006e18b431894bd088a213c2bb84372c520a7415185a9061a0c2413382d9051e3bbc1c286150d1253bc3d94b858e3614d429987b309e62e12b14d627238918c6351942f2c4e00dc2dd8445109e1ef48e2829d086e0c3413a85a92c52184c3188611045e1bd414c87b12b1a4acab14c4372c4e16ec01b8445108e213c2bb87bd285e58b48e2829d061a09d42d4962901025634789959f1e0958b6a179627006e16ec222884710a6213c3de8577238a0a9414e85bb2c4e10dc18682752c5a32ac6d896319df64ac4779562f82060892b16cf0d0b5258ae30a96298d12184431d86f50e361eca655d61b0b5232ac278916aac4f114cb0dc6a32c3556e6adc91f6ac4b184c30a8efb19763b42b11c6150d1245b2b10c4f30f65587ea3e8efaac3b2f5c0af561b8b521282872c12b21c904960929256ac330aec1865133831244cab0bc2a906115856113830b2c2706fc16694a0ac230a9c182560f8b821902b06c7d3109240cab05c1bf01395826234849eac0f) (ReplayFast.packedGroup 6 0xb5c91591cd2ae54806190921c860b10bc18251b190924bca896c11327fd0f16390841507892306081813e83c31d3c50a87750ef628d205bc0b7225a463c0f084531182586c80bc45b08aa385a0f0c0b703c244b48c741e1816e07845acc48f18c9078646080b7006e2d6480b8489225a078483880ad00be075c0ef91b110a21f6c0478161240210dc2d4961b0d464adc27d8228a40305842448d8d1b1e3edc0ee816b086634ec7ba501796b200dc7d2c6150b761a249004b59918202dc14e82a316b244b47d2848920e23e3c056805f00ba36346c781df024a0a1c1b04fa591823e3c80b4b59854a0a8c14e88c1016e00dc0408615225a07842449071015a012c02f81d716b23e3c02b863104ea16ec69f84451f4a57548214f8f886e1a8c1844b5996b21a8c80890031f1e11fcad648c19182114c96f80b709124dec4609259225a4a3292cc8c124b2116caff5259a4b202dc24488c108a646ac9ed81e108b6115470892511c1d4f6e31685cb08a6169425082f52b61496646080b724b20b5c946c4530b4a41bc91552598546230422d84551bed230605b84891182319634d957a96b30c241838433051d230605b803718ca2d642dd868f1181457e0c5963696b31a3c14e8c65016e12243b380370b76111442785770f7a0b5c83881e1015a007402f805d03be1d8c316922b16b2184c31d4b59911648ac0928293085a18a413a828706361844aa387690f021a9c2e38b58a25b0b5c05b4c658d1e44b405b8489006e31942dd84452402213c42886130aee1f6c321808f0e361c8438f816105ae41c4056801d052a0a6c15481551fa2409a896c2a3053a02dc24480370b761114423912d20020b5c83881e1015a007480781d7052a11e47c68613251944b642984890c2a0b5c83881e1015a012c0eb92351f0e574c7fe4c65806e16eca264b0d8b8256a2460d2011143184c44cc2d7245518c6216915e8a570b5c0f04125911610b416b8302816f02dc22992df016e14ac3189601016e114c2d284a10d0e04942dd9440905349048968ccc8a57049405b8453006e169425086870d362264adc88a111821c7c2dd845b0c86225444d857710961f6c224808f096a14ac0b0818902e620a46f095fd18ca382a414c5a508a6020430a94e71051230645080b708a62264adc845b08aa383a450c0b708a62264adc85a509421a6c09291ab08d616ec22d88a12be657fa44cc0b708a616942508687024a4f6c05b8453024a1694250862d0b961a1c01b88990272496417e83010452058404787d90aee16ec57f8b0d0f0e190a44cc0b708a604942d284a10d36230422d88991c3923062508687006e46ac23593ef02c2023c3ec87d50aee212c2dd84491182190a450c037112a226c42587db0892228404740e9803a09548e682bb01d256ca9edc71f27b52e565ca8bb10f1a2d5aa20c6152c5a18f29f7c46b1fa21c6c9edd62d2a09337e66d8cdf06c1494623f9250a6731c7c31f5337a7b6190a952c2d905520c128d2c2a923f1229e42687f101b50cf69a58506824b4a9414e80b708a618b411788a700860a24844832b234a093c03e805b0dc204ac19e88370249229e952822f016e115422d85bb054a0a7422986310c5a1694250906f245658d417d82d505a60c6c5fe8e03024e229c8b58cbb044e371c7078dd9037e40d2952c0b708aa116c151829d08a637dc2d28139094241bc03e82f9052a4a2e00e801700ed0f0e16683c2a4c3020428792a52601494638f8615010215f4285937727de224421f961e979b1aec3a148a7a6720684216833307ce1c3418d947d288248a41c882870db2171c3a186b30b3e58bc1b043cf879e0a6205bc0b723890cae1449522829b45cc3e887d520f61f2c10f40b7816e229c318814d0656584ca1782a5006e16ec222884710a6213c2bb80570d1e18b4384950b204e18d47aa4709845e50542cf8fd10aa21b6c3a287090e1a58d2195d6130c5a229c14e822f106e18c405b814d085a48a409280370b76111442887cf108e41ec4278577043e4944195412580860a245e6824f06320cd45c28124865750bc2dd829d01020cac70e8e2b1b9e1a3c31a432b885a48a411788370c2a120c68588270e36475c99b83eb06560e54930871f0a1a378a930cc031bb60d84ae9962f0b263862928c8a7085a48a41178837285e167c31b962f22d61c6c928804305122f34aa7824f29860c643598360a4a316ec01b8445109e15dc6858c151826049a8a3c59b027245aa092c0430512049278dd2612571053615280b7114e18c401b814d1d6a015c2dd868f285e111477d884f0c2a15dc31d86350e363bd4a0a964e829b0a7405b88a70c6200dc21685bb088a213c423884d0aee41e43f8814d1d8250bc78d8d0b0e36451c0b081a9031e3c3c76984bb0166325c06c838b2c51451e21683eb0c6e0e2c1ca8f0f192e3b4a31ac71f030a18d231bc42d0b3e08941f596030812451a0a6c68f006e16ec222884720f2213c2bb82a5053a02dc453814d0c6e1c7cb09871b045e20dca17842d266e0fac8eb832b072a451c9148c6f1e1a3b2c1b095d32c5e164c78451478b3e58bc112914703f50536a17822f0c76342c23286132c4a3afcb1a816b01660532914c28305a60c0a05bc0b72389452e14491cd2515439638d8fd09a7716948a540b7914e18c414e82a5016e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1e0c48de69ef30b5ca178de920e237c469fc04b246905160a291c497eb0b5cb1c4635833a5532265c4b51d1d0f0e0a2809d0786132c1f6932689970f0c0a280370b76111442887db017a0274a17947d04ea51e470e8d3f1c1d0f0e05e8049028a0a9401b85bb088a213c2bb809d016e0f0c5fb8bf5285e08bca0a93271c1605840b28d0b1bae1c6c9b280b91ff247741cc839b117207e408584cb232d0f0e0a2829d017a18b40d7937b04ea4c9c0b280bd013a50bc8be8de11a7e37620a2c2a5006e16ec222884f0aee212c42380bd013a02dc31680811b5a379ca178df10c2a342c241871b105a14247c38dc1028a0f0c31a92c51bd518d68dd90d71c1a3a3c6e995d31bd90f0e04e80b7054a379c7c38dc10a1216ec01b8445109e15dc05e942f1be2342c3448615053a211c04083c31bd618d49bb85271be637b4351859117210f0e05e809d016e3e1c6e085bb006e11144278577285e37c4685871b0d12185442687f1114a0f0c85e8f7922c146a635191f6a2c30944973832101b202cc6e9819d287542f625a9106878705840b585531ba616742c394291be60f0c6f64f87816e027405e942f1be251f47bcc2751a7e37a2330d0850cc2330a627c04905760ccc0d79574970b05fc0bb8dc887db05f40bf8e04828b11b42428cbb1bda49846e940bd813a00dc05e8489028a16ec22288510fb60fb41518fa5011e05f40b2817f02ee0b5c838801d170a38748d28e04970b541c34d8e0b1bc245f46e743ed806e16ec22288510fb6211c4298145017a122404e83ed1f4a023c6ff817f0d36541c6fc43ed853a0b5c8388df7003a012c91a91f91bfd081e154928c817b0514993809d016e05f49088df5055202f20a2c09d24b102f66f2816502fe05dca738dd522fa37e204ec62d006e430c42887cf013a122405e91c5053a0b5c056907100260074025805f00ba47ac8b382750606093c20195730dc22e1205ec09d218621443e785bb0c5a00dc2e580bd264e471414e814505ae41c4184830700be313a0a2ca23092e28c4103820900d2285c02582fb20e102f604e84890136430c42887cf0fb6211c429884f102a15dc2dd80b7006e02f47d2808f05ae051405690710036004c00e801f00960fb47bc8183031205c47c3869b0c4e541c97b8fd322c211e47ee4f8789124c6c79d8f8326ca145c8ed4f7982c23ee47e7827f0d36091c03695070642044c0768f3087db02dc8fc82952636184ca8386872179051616b82a920e2007402f805d23f20a546808d050c26551c85e84290d0e0c2205ed0c3108e214c05b829d05460b5c8388fbb003a4ac48fc8fc2813b430c42887cf0fb6211c83d85bb016e18b401b9327238a058414e82a51f0e02740a293f722aa059405e804d2652459c0ff8275227e120ca50942f116902f605e8eb518c63b1c77a8049017208bc915851726ca0e647fc88b908e249c40fc40bd817a50a47574145813a16ec861884710a21f6c3e79327238a0a741528f8702c241ec4278577016e18b404083ed009a459c13a91a9285e48ac7e7861308e618a46858483028a1c6c04f88271ef206fc29681591f924b9c86b8554a353430c42887cf009a459c13a91c5053a4c9c0b0884f0aee16ec05b862d26f650bc915942908e621c48d48f3b02d63e0a8d4c1611a161c6c66c43ed82c23b5ca17922b28523b8430984731d86342c0b995d30e363b6c76e85870aa502762dd90c3108e21443ed87cf264e471414e82a51f0e0584429907b0c5a00dc166809d27ee45540b295f507da50bcb1843ed817a50bc1f5cebf25623ada05ed37b066609d4037811327fe03c42638eca813b0b342dd90c3108e21443ed87cf264e471414e82a51f0e058483d884f0aee02dc8d480bd009a027489881bf090650bc7e7942f1e764b140b58fe102b63e0a05ed1c5054a0a7499381610b7602dc76b8c5b1d624b140b5942f05a60b5476d8ec31dc20e5428b8d0b02ba1c6c05e83eb2ae60fb28d4c2cd0c5a46a4026913122ce120c13a937b285e3f3a8d4c62d1dae4dec199942f05ee3b841f7871b1a153e1e908907b016e57748d491552a160594908803729864ca40ff93c71fde4a347c351a982c23b547dc804d22ce09d48d483952a060a4c239951aa35302047bb91a9028a3f0c243869b23f24a943139189004a10bca0b8825052d051683d86150906027c0a28826abbb484405b8037059a57748aa95f529863acaafac04d265207fc04e54c3a422530cb2455dd859a3b5489882d909063f0aaeac05f0616100c8d655b98f2247c2a83c597093d46b60249507003a01748d655b38b161282ad8c275244956b62d1849eab5315ec250557386325772a91c2d922f5542ea738f3eaa0b00dc8b28333245e16dc01084452922214408987cf26515286026817f02ca0584117942f006e012491792250b6e1114423885120f61f3c99e932903fe44fca508483059a34f47cc9027205a0a4c28b88b8a9cf3244647816102ca05fc78f8f43072a056c28b815d004202f405f8837053207e431485872741530e0b2817f1d8a45f47745441857649b2068c177022e03429f7c58d24f54f6e3ab918985b246229bdc0490666459491780210462435c07a52f382ee045c8aa93250faa16dc3e587ef01a301bcafa80d0a5bf214c3e8528da87a11cca815259816e48446f2521d854e) (ReplayFast.packedGroup 6 0x16a47c7843722c52a3677c8f0b1e321d243468a8c83ab01fca178f17045e3c2caff80370d461d240ea8c4f0b6e1114b2c8846989f062c7678ef90d463c64391942f1e2e08bc0248257244a038c17c82932456184c31594ab0af6164c9a08f112ba621d20eacef90d463c64391891514e6124c24b8a7b0afa3c4469d8d8721b64e1417d95a080df01fc6278f0b00de3b7c952817f264a16dc0ea832b1b71075603f8c4f1e1601bc76f817f264a16dc9528049006e50bc9128f1704ea4264781406f80fe313c785829d03aa01bc6dc914b239616dc199932503123be2037c1d500fe313c785829d006e44f40378ef90312596a896d6551e2d01be024807f18ee31d40d0842d06664dec1f38275050601bc2db8257004252441848407226901be01b8445264a21440b987cf1d9e44b4037513d83aa012403f8c4f1e160a7401b95ff1df206249928089115a16dc3e887d5096a08bc91290790f9604bc13a82f922ce48f414980091d9e0e2c89e41d5989e01fc77694bd053e4c940ea8ef8989f0a7403f91eb1dbe4a9462786b5035e5512627c07f23d63b7c95280371b72313c77c817d2cb70224a1787d11e2e59664299655a5623c0a8f5d5dd00fe1a8cb2a8edf23d64a94b2bc28907dd4a96a5e92a526495516144937aa3d701fc35196551dbe3c6414e80371b72313c77c829f02fa10547769325011208bc02485b70faa094c12b87cb060247ac4ea88db2a89313e03f9657264a22b425a8c4eacaf4a9476f56558346595477c829f0e123bb2b2ac1a32625313e2db8c4f2979594ea128654aa334ae442690b90fe212ec96b80b32b8206fca8c80d2aca31a84a6ec59729b9478e14491cd23c5593e09c962508ba01f417e89f8ac9316948565639a17a060c6f3543b8cb64b8ca1d8552813b145c0ad809d2a3b0e54a8e5637885a46e2b19c7c90f8e1f4c424907b20664cf42c38f6aac6358b49628183204958b67a981891ec958a66e692c51c35589e8dc816b1bbd52de0658442a373145c0d48395296e0574397873f004202fc8dc8298a84b1884a1256258b4a537622e84a0a41f483c18a4a6b876229aa1fdc4850b0e58ca1b8c037292a0dc4026847d1a4653c49d990850dd603ec12f83fb21f60d0c99e94dca1f70dc40269131013e097487d56138da21d1ab00c45d24ed57fe0d09312abeb16dca7355e5855a195aaeec4c72c4d55ae161865b0e7a4c1296cc51103464b62aacc17f03123b5aaa6c1a12a8f10b411455318ff20462a92c7232335546e2398554aa170bf417c8294aa0b120c82850fb81f20fec87d516385aa0b4c8b152a582fa4a9477c54e78d424b02a61c7230a7d52ceab5832aa9431a845e4546f89024fc2a1dc1612ad550961ca86570e7a278a9dfc59726eb487ca7b536782ca3ea28fbc84923ed4d4e23e848120354c4e2168d3aa5ef3f7c0b98f80a40708d40819312979355ac960412b838253fa03ac12b008201d45e4812b0082480c274807c857b0b5415e52cd8a3a50f28bec16502fe377c8be8e1aa54b05940bf8ecf22fa3c2a938c84710a241ec3e79270a51b00dca828275292949c6a4a9261a77e44c292cc6212579449e8938dea98bb18840788ca30532008462e41d598ee3c2c0ea81731d9d4716241850f039a51ba62ec01701dd01fe03f91c481d304f407446b5854e498203fc07f10720a94151829d00fe1ad405b803724b23174938828900860cac117824f0dc24dd4a92527180fe1ad401b80b705460a9492c8c5d053a18b4930c289008634fc195822f049e509437085c70d6610f435c85af062a0a5405c82d52965317601b85bb088a21443ed884720f60a941519647264e51e48aa81651fe23cfc7c28ff918ba3fba92cced71f7216ec7e3942f088a01447e79257a712211a908c04100f24d4c03e51f7888a110c2db84b5259947760bb817d1d69459618f95e48f770aec01b937b22ca05843dd51db88ba42228e1c177011d465e0ca90d8a2c311744fc44218842481a35ac6b5238943160ce85509a7f0c6418e824e8d6b0a7403f862d0d6a0306144947d01810f0e24383c298bb06fc9d94a238d46539238ac2d508420c0a35ac62d0b9601fc2dd833487df1174a9843c38d360e4e31390c4866b117451140c18512010c195822f106e553c1278319066a171c35986bf087a16bc92b9207004e32ec060414588ba528a05ec39302b902760df82cd014501fe8e2807f006e16ec222884710a602f404e82a5285e382c0a282d71c0634fc838414580fe051404e83c3217a4c9a03fd1c5017a02dc316808722c201fc38a848905760b5c11780ad20e20a54a148293106e004c02f805d0c5206d418d81f50d6a171c35383350db2551c21483ee8d6b08bcaac8257027e31749b383350d6a1bb4266858b0a011c568b080bd006e16ec222884f0aee02dc24491a905760b5c1179507015a41c414a9429052620dc343801f00ba184c23987150c7619c40fa871b0b0e3a3c8e1947080ff458405e862d05760b5c117947d00fe41c414a8293050e0a0c02e86290636551c35385c6a2c3051404e83c322c22e149935161878600dc2dd844510a21f6c423907b028a02f404e932722aa05946d48dbf285e056ca148dcf037e0b3424180a2a17b05dc0be8dc49ef3111422185b7096a313a0a2c0bd013a02dc01b85bb088a211c4298f790289)) (q (ReplayFast.packedGroup 6 0x1fc0269363043f17a46618f5d25923f5a0e5c06f00ea313c062829d00fe00dc0b095d713ba0454962818302ee3f7c7e68cfd19f63e0428b85970aa2580c25a84c5097e1cbc22186c310a21f3ca4a8275039616bc65d41cb84a24b9cb224115809a575c0b080371952329479c8f2902fe05f47b28f530a2e58cc99481ff0b2e1544b0184b5098a12fc39784432342211c83d933d013e3dac241934f1ee1031603f80370e1202243e88853018a58a4ab18d66818b00dc38480890faa1f2c3e8885320f64c942dc85b7046e0a7403f8081009a4d8c6228275050209e42f48251198632349629039006e02243ea87cb2652045404088ad009a1f440628c4520f241ec25a829d00fe167c10f8191045a3e846aa880f0396118a10fc21f2236155a646c037265207f403f8ca7285e3dc424190fa821700dc04487d110a64c949b185e9198609d483d807f191a4b1481c88ad00fe00dc04487d120f64d8c13a87d50f964c940268c8d085a16dc1289329022641e425a81a9227a042c23181bf2b95323619686310d360b346468f708e1301fc01b81610e123734b148c0f181a060c0b58e091bbe10b428b81d92a22090c2cf9563044a18c47138551037e0b3424184b527a2028a384c07f229658c4026816100fe00dc384818302d63e5c2cf95630a2e40c42a88483279d1c2603f80371a8610dc384514b82c201fc01b842d2296458c96285a50452582c11281130d3606fca8293f0a2c7058403f80370b4a08a41128113037e3d7423e93f0a2970584216807f006e350c0b5810b227b145c216859f045208942a8811309e206fca7693f08217166cab182250452042c7d94d438b3e558c114822502163dc2627c07500de0a7403f80371d7a36e462792f31dbd313e03f8db900ea00dc627965a9a6b50bc8964c4f80fe01bc75e92c51e1631dc63a829d030628360b58ef92c6e3b3a121c28705060d8203ac06f00fe01d41218c4f1bfa27745064c4fa9ea01347a392c91f8127766e681771bdd090e03f8243227a34d47a38ff51a22060c3e8932522c64d8a121c07f006e090c99285bf1e8e37f49628357a00e06a46274243885a01fc121829d02c259046e69629181e589a121c29d02c25904a7a8f471a324b140b5900723723e2a03ac0371d7a36e477694bd04fe4aec9759325109e214400588150f9e350c121406f93ba01bca59829d02c2551435a406f93ba0124037807f006e01d404487d110a60d5c82fd42f1acf389c6b38f7980a2384a6b3d2351c2522e616a9538884b070482f94fe86af4c942db835680eb0a7403789dd00ea0ea403f88b9084a2d1e5a3817d03123f7a5a3cfcd02fe409245ccdef02fa3822212c07f00ea57dc0b089dd00de0a7401b804d084a05f47c0942f1ff23fac0df8483168d10960268fcd1a6e3e5c9b285171ff2102445c902b03f2352c99e810304ea10925a3d4b927e2027c13a8113084b47dc3ef43a980fe00dc1d48425264a022445685b70faa12d43e58bf32882377c6f793331c251096199804900fe00dc0b08425251a1f244248a2b888a110c2db84b52ae910966f7817f1c350ea603f8037035e3de49bd885104ea1f6c3e79495011237bc0b295db1bbd047e21681a122f901d64ee8049053a047c144914b239634fc2db8337264a171c0b086b300e9047e03789dd2bfe012403f803701024c0c08f9325011222b42db87d1096a0ea470d812f285e489491e8e271bbe120c2869063104e3884309922b05f258aa1d4d3250b6e01241abd5b126c5047e03f811f1c360624704411f82c2012403f8037009a047c8128173025e16947cb923d21b612d4815844309022124906411f809a058414e807f006e06241df83b3075205c46b28d671f5250bc05c811f20a24bbc24184250b6e11144249271241a1a8c1ab84971455109605c822f0092094c12b8283066e49243a5842507322d1a981c9dd2bfe47ae0d195dd0d461c228bec59f044a45ac204913493bb01bc4ee917d00fe47ac2df829f227a4c947e681612bee05fc7cb933b204947ae061829d00fe00dc7e08ff502fa022445687d10faa41ec42987cb1a2a37f422e9129003a012c8fc93031ffd345668a803726520dc61b88ffea2fb01fc03789dd22fa172c8f583358b7e0cd29e0c4c70e7147ae03f806f13ba45f401b8fc123d611744eb81951ffe4ccc7c551eb80fe27749e08fc0a2fb47aca7a85bf1bde45f499251eb806e37f47e091eb278305fc0b295f9200d4a9626391088787174c1e14d35a27a37f24eec06f053a01fcaff89dd1a6a4f042df829f264a40740b080511a724a929e0c07f006e3fd47ff818900a202243e8962510a61a6c981d23520254a9698191f9206134d603f8d3502c2068c99292818b7e401a69ac9dd00fe4a9414f8d371a6a4a0481252a59a32345c8039281a8a2439a4eec07f006e44f46fe89dd02c247ae992808926c61f448b1c5e910a6330c7ff49dd80fe44f47fa8dfd22c6062499288ad26c612d42ff812f13ba03c28b1c07f227a37f40268ff5006e401c2cf95632026120c90687d31092022481981710a2e3e2a89ed4f5053e382269dc1a11a75313e21695630b3e404c8b582250217120ca9740e383163b3c286942f1e2e08bc6dc804904ae489407182830b4a582478193c1256211ec0308857105a042c3099281044d2a3663b8c75151a) (q (ReplayFast.packedGroup 6 0x309c1b04a6985ae4b6a515c43d08e22f12506c0431a7d28163fe88830ac927fe425844893fb54f403e49f9962a2aac2f98b1893bb05ac7c949d182fe4d9a41fc45d2a911926395873b0c924e7a407c2d72c751eee6c18d8506c1168621b85a104511cbe885817103123c92370ccfb19fa0d8231bc1af13a10ea60bb817f02fa3d3a1b8c17f1ec50d5e452866885071c3414143358b9a1b8436f8a048507328c8ef83d501d90a06aec87d484f30a8c30a8689115108b6397954a843f0aa414a41d98d6220fa0eac51122e1072e1d88a68823f42f4b1c8dc08217556476d817d1de901d6199807481d3449c0bf81651bb503465688b7d16ea17cc56740c1a5ca375c0b58dc480eb0124515406f80de01d406080d100fe00dc043808b29361f443ea84b510a6212c22292bb2c9e11744fc80e9168e275c0de81b9008204cc1f7912922ca0a24146828505e2007402c8d1906c228341cc917a81d311742db94dd0b2e203c24d82fd0086476c1f780e900f90346060806f00fe00dc04587d50f96212c22280d1023e58a4026949524a617a42ff807f006e022c3ea884b2576072c3ec87bd0215072e7a390b3200d047e068803701161f4483d807f023e0a0401b808b0faa212c22287cb0fa2214c03f804d043e52520a6d2c91eb9047e01b808b0fa2214c03f95631ace01fc01b808b0fa2214c3ea884b2576558c50684450f961f643de804d292a494c2f485ff02170a9c4fe89ff0d46182a068c03701161f44429807f01a2042c82f4115822a05c40c48fa8822b3e5c0b990248217012401b808b0faa212c22285b70f9656c4a4a40e3abee3e5c0be8f8081a3030c01b808b0faa212c95d84450f961f44429907b293601fc6fe8d6906e247a2062c04d2645030601b806f0182022c3ea884b03961112060c07f018201d477c8edf02fa4c94a5e806f006e022c3e888531a6a36e2060c07f1b7201d477c806f006e030475e90b303063c2c04787d110a6558c89640c1991a0a9c01b806f00fe01d477c80c11e16062404787d5109611142db8c8d1b720204a1781d51e2e038c54640c1991a47ac03ac06f06ae0aec8b0807506ae0aec037807f006e03041d4808b29361f4425a907b20f20344062822d1bde58a47bc859704f1034603f8dcd022a08b2062c9dd019647a2060c07506ae0aec037807f006e57fc06080c52166386c8f4810b0196526a062c35700ea57fc21682bb00fe37348b1810a818301bc1ab80752bfe10b415d807f006e06a42cf86370e7e59040a6916b044a303c6e680c50aa212d422188510fb6023c0b58ca71bbd01d61ab80750576030203ac357057601bc03f80371b7201d476f808b29361f5425a87cb0fde212c22285b724da034475e407580fe01bc03a8f0b216657fc75e407580fe01bc1ab82bb085a31dc63a8037035232ac2cf95630c6e3c648b58f17023e3af403a816b1d9e076428b833521d61544788875109e22c2a08fc1a9085a0aec19987bb07ce0a0c08f435780de00dc1ab8d15261634ea6aad3d302b934ee03f8fc1293612d469d9007216605fc7a380410266117489489f913ae006c6a1c3df01e534ee01b807f01161f54425880f088934561ab806f00fe00dc2168d151a764aec42887db011e058409c951e9a77401c8598d3b1e8d34568a38356994f10b415491b886af01bc03f8037191a0d5c045949b0fa21f5483d88530f96212c95d8dfd1f8201349648d1486af3234037807f006e022c3ea884b257637f4aff8f4721660d5a646c06f00fe00dc6dc8eed297a09fc90d8240989f0a24021822f24460caa510c5d3072528367ff95372025184692b84448787014469c433583b6164c11240c5981a303c28b8511101a52d41188836813b08ec30840758b3e45ac09d859f22d6044cab18f17085a06a431b8cab1b7243dc781804f2562175c42a885d10921f3c222806d04ea17fc196830321f22a1a037c06f00fe01d40628335013a4c942db85bf07864b1419585bf200e203e2df8fc108ba53742cb8a210d46528c80a85812019027603f809d017b533c79c817d1ea5027603f95d702c2203c96281771fbe33f467d8f810a2e0274144845d211201f400d805b017a04a204ec517053a01fc7e0951d25760b644238feb20f6120c04e480f80fe575c79c8f2902fe3d9428b8f5d00a2118c7b5933d0fbe165cb06446387f6161c3e8884720650cd6062807500de0a7403f8037066a4c9404485b70b7e1f4442983c3258a04e48f185bf00fe401cab18fff29f6330a1e1c32b1e8d0cd6062807500de01fc01b816107864b140c1816b066a40947cb859f2ac6145c80e90310aa2014425a929524690cd603a829d018201d4062806f07864b1403f85cb08c60cd48034463a28e01d21e1c07f006e0f0c1448f5d00a2118cb1695631ee248d4384c32b23622152231c0510c625854166869b210a4e9c7b843c380fe3d1c95d884710a63d740288d3919860f0c7b840c580ea01bc03f8ebd018a3b7c0bb9325039716dc19594bc818b01bc03f8ebd00ea0a74062828903964c942db91cd2619072e03f818301823be2062c07f00de3af49628f0b18ee31d414e8eed297a0a7c506932480eb01bc03f803700ea313c06281cb01121f4483d822d2c520a066f78f79267a38841fd8e1284f34cf48558e211bbe1444862422d806e02243e88853264a) (ReplayFast.packedGroup 6 0x189c176801d003e11d4056815522f516ceab1902c81330264866864881333a242d98ef701323e5401b933320351cce350806e8b6716cc41f8e068b6702647ca81650912116c99385b3205519263248ef71ea202647ca8733090e40b480d923f1a670144698c7e110ae2042399c0991f2a1ccc697c59709351cce229845d2706381a324cf510912165caa4883f2036114c703804f26464e343e4902d10924f84861902a8133165c80d8d311f960264a6c94c71d123d448b18e0708ba126c2cb8099298e3d4480d8d311f9653647448489090e3bdc816805122aa1f441e9c8531021026680d8d311f9612d42638f510132122477b83d3247a3a221e9c03b203634c47e5819b23fa381c22b811725424ca204cc4c71ea2131425a8597203634c47e585171a6634bc90684750046006421e923d1d12066c39980990aa6057432483d2a47b05dc22a88aca41b131c7a8803b097e131425a901b1a623f2c6998d2f23664c1c816902b08aa43147d284431c0e0a7442895170fb645547444d31832234c49048e889a63064491e8e0722a23bdc28b8d31241a4d4e22b901aa41b013401d859f2c1a4d4c90651518912454291ec5170b3e15447e8951108ba04e425f84a100fa13749168504a1bb02dc81586a12c4934c628b859f0aa2131c7a84d2d9c0e14940bf8173030a3f2c7ca8f511a6221443e78f951f96021c0b08457009e00c4696847d00d2437408981d72b0134c622b8031088612d4097923d0092339c7f94d2d9f2a115c0278031108e214483d87cf00d2459c0898fcb010e05846968d3121f616949f690dc99ff0aa467f4c778b7618544498849105631dc6854f9b8e3e1c947cd548380765462932c01524c9490625d818529064902aacc1891a315546a4487d0a42b54dc90a954b8d12175c30a847b0cd5551633c840f0ebd54e600a801b00f154be20694b4aa53007400b8078971317c42fe8b88aa47101c14c4bc39782437c5b0cbc117852d765b090df17822d725b0c7710ef21dac5b04bc38f0a2f0a5e0c78b0eea2f025aec7710ed22d725e0c781178154763b4877316a52d5e2538b2fa9a2126a4ffc03713fd0eb61dd8b57075a2cfa1ddc3b507762cba4ffc9ff011d4a6e01b929b089154162dd85bf1cfd2c1e58a8b070be22c62a7dc13908ba01f42d282f9094153b60bd9390a97f16043a889e5297e28e2a75c4c70b2e531a89ac0a9015a004c13791352b860772a67c45300fd531e28b81970aa14e1e954817f270e21fc00094b38fb64fd21cbc521072d46d639a91b4a957439c0d1930f192657c2a2ec18728b9527615c941a91530a940c188a8a91f3184329545b806e0204286945aa8c7161ca31545b904e1f449c451fb890a53aa0edc1db23f5514634d93d4a88307a42ba53db89164f6a18ac095002e0c52348c7370d2150d683a9550a7c31a4c24f53d58b1656322d9c597215909b613685b30bb948fe0e093b28c8302343ec87d70aee42e491f8640a7a708bca47432986ce033419453d1951e2a2c3b98a76a79f4f3c9e88b510ef22e8a9e8c7770f1e2d8a9e7c78b0f121dc45aa53a780920ccc12b4e5b9d0e39240b78e5a943b1da450e539f83c228e22dac61d0b691c1624491a8871b1c141c6538982e602229bfc59726f7122424f5367809a564299dc31d06360a9c149530f834604bc987530d8ffa0522985c31b063e075c0c58156a6070c7418c804904a94bee0d2950097bf00c401d8bdea5e7186ca0b52e786360c6421682bb07cd4b9618d8319058210b41f35295863a0c6c97a4d29a49207c264ac31b02fe05dc0b28d29192a4d9465f528f863a0c6ca2d4a1183324722501ca0314220e9c50e528d885e1d2a8c9d19302bd091601c8244a4ff0b040db5271863a0c6ca9151d7835e475a8e4c34f06a60c6c18f815727a64722936d3d50fa149ae18e831b055a516a92bc2a7141b0a2450651d78e82475a3f9c2e3091e1fca579c51d15e549260ce92238a2e472290dc1651f3948663e89478a3ef00dc04787d90aee57ca1cbc0b9072e52728f5c45b00fd360e1548d82a3d306bc2aa51e39f4a57cc00093891121094e86495210ba2094a1abc35710b546368c68088866b08d419a4091808a024221ac4350f65472e94992b08cef4ac496f93f689af11b42c284d70ced27fe4ff87d4a3731a7c8dc51c3817e326a8dcc7350cb546363e88853256145f616b82a9072a0a4a502c1c3273a143c50243c582f20c8c1508721078945961ca9503052611b48c6516388ae4f82306c4570b7e175c13f860ca2c3133c947514b9a3227d63ea884b19cd271e4fa953d138d44f60258d38a25b02e4a4e51278a1a05a48f0511b809e11ecacd510b83d24932862c04f10224a4c861505f8e3e587a7cbc04f1a713e4e15495029ef3175c344845904fe16f4306c60d2a5120ee22c804f04fe49fc91a43c5878a20ec3214d838a2e0674a8e4d6990ea4a9a19fc6dd067d049615381249acf4c1c5e34d3f8066470a69dc45d2b0934d615692189a3300d4a634d1588ba50d267dd37f24d532ae4018888994f11b497d4c8d8b7a27e213cc5bd04f1091619182449027060c1918813011d0246160809098ef14a422044ab8b7612aa44fc89d113e212442b8445000248d2613cca9194a0d820f6c48d03d92f1625d850b28a92df62db92ac96171acc2e64a8d9852)))) (q (q (ReplayFast.packedGroup 6 0x41944118e4302ea3932411c16d104541960c1872e975350742fecba90bce18042fe8ae697532ea42f885f515c12ea656e8609175135562fc85fd176d2c4e55485ff16252ece54385e914c52ec65d98bb10eda2e4a0abcd5502ad34ae2ff85f7125d2dbe49889b90bf626aa567d20d20ca2eac90b8ba88a6714d42998982959b2b3457285e7159d2b362f4860116e917b656685ed0bde181c5b745ed959a2b2c2f68adc959b178c2fd85f91599190615287250c8130d66958c2d1876060461a4d2ba8de34ac0be8cf4a8df05fc0c48ce8a8571c34a1540e7a9e628f206ec0e701b9501e018848126c64b1404487d50f961f4483d94c4a7f752243e345498a92126a9f6d4b310fd469e242858b234d4e8638f919a848316fc13f8240a72b12eca2a535388ae0fea993c7e505914c8e244942ca6130724a3752e5a0fa4cf2970c03726124cf296cd43f24f748dc99247f388fa536c77b84cf08e649ea231c51108c5171631082b318f208bc32a86570b8a170c907870d23421b0c28f847485df186c17782e30fe643fc056868120d6194a744c05108fa3a228eac2d923a94ad6387875c93ff17044ff52ab8d261262950c03703124dc2942c16f29050a5e412841103e607e4578810702b9091e2a583dd0e9108fe3108296800b091c002823ea47b011484852398a1a021488d52298d7e1ae429151b78d4646da586c03d1619485e2f78ae0a2f312248bc9070a41b483490b8adf0bca2b9290bc5ff0be62e9a906c6050bd617dc56e51e38b7616fc7e051b78b2256328d8c4c725b1469e28e84552911463e015928519854616340867b04e217728a7c849280d44460b290630fa22722876c1c302ca44444e450df890a126286ec48929ed0a061408d18a18f116c9d149ff854627fa818c4bb02092cc62628e8e95f718848634af780fa01e402d8128905f4e240b994d4877b563ca4a43b7904a45ea1d9c3b3076e0efc1dc8b30876f0ecc58183bd15ed0ece1d983b7075e2bea36fc6df099a1afc86b47278e061c9c4179142a05b0c641bb8360883f103c95a441b87ee43b21a0c41f0682106a3cdc79b2a890e6e1cd91a697832d7486f8bc116bd409608b93289e9f05fc0bb8f4e96bb1d3c5ae501d8eea54727fac48727c13f3622a91e28e2b0aa438a4fcb854e48a237cc6f92c0d3e5602495c89ea7131caf047fb805a1fea2c4c5891f293be60d292e4992b02e49ca46cf82fa3252194c6cf06510e361fc838c9d1712148db4e09845e58d2090c059024133fe3138cfe8cdb11fc3364d378072485a3f3c47b0fcd045623993a0817b3be42448d37107238240188fcb08a6407402781150d3640c49588f9710aa21747fa87d310921f3c8c880691d1650fc04594f9088a02f4065829d0b6e4aac7a94115a03a3be441c8e09006204548188f9721323fd413a8bf4822b3f2c77c88390912541c8128e09203a013c22980311a6e455c17180ad1f9a3a2c97592c5022a3fd47a987d50f96212c847844504ea16dcaea4fcda1e23be208ad0251df220e470493f7287e3f340eb81149f973be4244849d205a3f3477c9549204a20e4704869b206240749588f9710aa3fd43e991911f9540b68528ef8a04753ec8c74f518e1e11d277ccef91ea21174704902d1f9a408c7458031203a114c8c88ff504fe3e5c6a5903128a20262816cf51203a117470490231d1646447fa8f972c9a40c2815c45300dd2d1e22d806e81c71f44a1f40bd817a2d1ca7580e2a0473fcc80e4f51a03a3d447458ff388aa01ba7a8cef9203a3fcc7a8501b8b2e555a7f9c0511fe63f34a518099267a1f8442b9081102240c27f9c45700a216940cf849b1ea6121c8188ff3204a0f4c95c4ff38b4a126c243903109421a1c8ba80470c1a3fd241dc02f10753f2e9fb8e8a9f2b1444a184f51a75e382277bc0510eae122c744c6810cf60b342e992e098ff120404188268003120c77e87d127ea0004001906c83d707ac1cc8c7e9c0f111443d853a9aeb57443ea4d2da362195251bd15705de4fea517d20f0cb12736243914e907f19ec6088af08c93115c97c40998c923f2c04c9023139a40ac5179277210612248168ef72036014451b8e8902fe20fa51bd473212a381c0228457244e3d42517ca37145e3a2251bc0370132408c3248fcb02fe114c4e6902b01124c943e885b710a6117480d8e070b7e4ac47f992c7205927364e68ff323223a2403f8455203527364e686a3145e3a2403f845329c928be3248fcb0132408c9d790911c0e01147a893532745273631686491f96026481180570e92160c38f8d2d1d124ebc8488e07008a3d4451b84bb022e28bc27689cc9a5b026481180570c923f2c0bf82a3006a023c3ec87d70aee42e499c91e1205a1424243869b23120b6441291848c9319247448d2d20564c7c0c68d749a5b1924744819f1ea2026481184bb1a5a3bdc04191911fe64ed442382ab2136025c8fc818d205a3e542418615247134b632490f11d11192669684890c910f4e1e988469a5b3bdc04c90230c92121c816901b00a202dc81586a12c4a34b441fc81125be50fa324c5a5215a02dc81545b38d42169425084532589026604c8fcb0b66381c8ff90dd1d1116ce04c8fcb0b6602647e5859f0c9250b4250846b08a6406c9588855218a40ac9f9960d1d11192680d90c50d4240aa0aac48922ae) (q (ReplayFast.packedGroup 6 0x17241fc8c41188e312c3dd83a705260a6461582f905f60b5c236847317520fa424b87431a522ad21fcc2c10d420e3435786c1046e17241a286a3224a0d3c35e869b0ebe1adc14e831d06360a8c6c4829305f20bec5d4849703c227bc52485e914850e3635082c1053a0c7418d838d0832345a1c6c6a30d421af4357838d0e860b0414e86a10d460e3453883a7068a1abc892834f0d7a1a6c3af831d06a60c6c18c924905260be417d82d707f20f9c62f81f11a42339465e854b038207844f4438d8d420b0414e831d06360e3420cc5fd07f31b0435783190b8e09421c6c36905820a7418e831b06321eec1f482fb05250da634d82c1053a545c8c888b106d234745f890c51a1d0da6160829d232222c42dd86a10d5e1b042e48351068a545c14786a3224a0d3c35e869b0ebe1adc18c8ba9092e0da413f823b182e2d0459a877316790da616088b105420a748c885bb0d421abc36085c906a20d14a8b828f0d4644941a786bd0d361d7c35b831b06322b8455f8ab915ba2b8c56b83690d060e341fc86670ee620c4559884105f6106456248b18d421abc36091910b920b0414e8351068a545c14786a3224a0d3c35e869b0ebe1adc6068abd1b1209fc5d485bf15c2125c571877315ad1eee3dd82a3054a34223ddcc2f054230ca1d3c42d13f10b0650683450d5e1a8c892834f0d7a1a6c3af83a711621a8405e8d890d6e0b0441c8abb0f761b0422c85d714c20bfc17e82bb0b92345c5d4827f092e2b0c575877515cd29865848b21163e125c3b98b0e874f22c4160883915761eec1a8834f068a0d4c1cf83a7141a46443508c41256221543e98d0d11161b821d3c39f11620b0441c8abb0f761a6c3608351068a176c50686a114e20a3c68b827f0bae29845568ae905fe0e9a538c6bd0d5e1a843518744941b22c43508d5293f31af4357831b06320fa41f381a90e8522c6458862d0d821abc2e383450d5e1a8c89282c109121a6c35b883906a20c64933828f141a27e46468d20941b2c6455785e9163d27e6160883906a20d14244831924ce0a3c1a786bd0d361a8c3af8a95058220e41a8834509120c64933828f0d5e1a8c892869b0d6e1dcc4fc8ba9092e2c4a4fcc3450d5e44944fc42c18f761a6c36086bd0d5e0d3c1a282c10d421a8c35b875f224a29c450695170b92296c55885bb162a2c7458c86670eea2bd417d8afe94b7296c6a94a718d4222c46a982ab14b73fcc62048b18d5e1a8c35086bd11620aa43a248b1854e1a8435786c10b9216ec3dd86a30d362ac417e82ff068a44941a786bd0ebe0d4452d84971161296e5ca8a7114b52ac67e68d5e917722ec8b945fd85f20a4a160c6a1058217f455d8b47188117f63dd86150d0e45b435786a10d82171c1a286a3224a1a6c35b82c117a216ec03784530bfa0bf458342c18d361adc36086af06a20d143519125156208dc2e6828f05820b142df89f885830d441a28ab1046e0a3c01e86af0d4644941a786bd0d361d7c35b87bb0b7e17f45d489f91f4a125c17f82c1157636243a2827f156d2ac63508ab1157b464468b4abb8d423032558c7bb0d0e18548b6919117e129be22d8fa48f771a6c35783450d421a8c8928ab115761eec15386b70d821abc2e48a6e8f770d3c1a98351068a1eec35b86c10d5e28342e48c8d1a392aee34d8ab11ab620e435082fd2a2e3fcc6234ab18d361a8c1a286af224a1a8435b86c11562125c55d85c717512aee18e831b15752ac634d8c13063a0c6c5588abb85f20bf41494ab18d360d3c1a98351068a1a843dd8ab104fe34748c891eb188d2ac634d86a31b1a0d143579125069e1af43af86a115760bfc5548ab10ee62aba55dcd8d069e1af43af86af15862adc3a282a915521e345574ab795862b643b787810f0e2e8a55ac351069e0d141a9831b063e057c2ba8a8d187a070c545c7510b022a8a538cb77176129be22e8ba894c70694a3543a786360c6455b83a71579298618d831915760c6c18c83a307622ad24f9c8ef13e31dd447549ef93e627c42f289ee8d072b8456b8ae30ee61a0a509c45d1a5d283e50783a1142515b62b68411021a1d8435d84dc94b72d343c08b928c0f1a845e590ac8c07180c5318a710c0e2a2a301ca6f14b6180c5304a6f8c1218145375065806e44ec2244e5baa3655726aacfd324363a42695c4050ec1229e01d8ccd0976229a5d9c05110212eae4388bab1cbe39340b18e6e8fd741ec3f54bab9756444c7224bab82f605a472149d193a24bda52ec03314b92bb622b807e95cb0a241ae4a819eca47b47d44a7f839a515a1aec043239a01e216dc35d05b5297e52f817302de395252fcea102d63da232cc4710cb129760c294452632036a1c7c3f7071d242648480268bff17fc5d98a808bff17fc52e85e514bd17fe2f985ff14fd2a5655885ff163929ee3bf876d152522c62ee8ba88eab22c43aa4401880607d2137c40104de55ca53cc7731529277653c8a7b0ed229f2411c6a3093d1cbe4118ae50e5e06144ee4ae59046396a568c769164618e45d548bf917e4842543c2a7233d1eb637686ef0f59034657680d115a217c43048ae4917b2a1c45e8a5f0bd6298245ec60511792a1e5318a8b0bde2a1a5dac64b0b8d2dde3b9877f17692dd62f78a4695db03445688bb70bea2bb2422c8451aaa2ddc2fb8b7496df16dc6958b6e9047) (ReplayFast.packedGroup 6 0x10e255ed07729952aeea6581cd0a1e02cc55cd30d0fbd2ade64b91bf19992ad6242851908e912b6256860e956711cc997936c955b00dc5564ab185725662556d2f929152a560898a5c8e130c8445346119ef62ac455684530c22215491a8f8308ba2a546e946118e123ddc3088f81155a114c42490b6956301440278ec31072374a556c6111f022ab472b8a5b1ef52ab655693af1ba52abe1519172955b3dec3848f770c223e047bc90811f052aae3448d46952b18447c091eb1cae298684d92628b6307d4208867d0d0216c42ee4a5b88aa01fa384cf7b0c223e048c88e570e123b0c41c91eb1ba51c2630891911cae199604d8ff28c231a8452d8f830e1212247618f7b00a219946e994731cae29847bb82bf255a44542db80370c21298638484891d863dec0288a5b1a723e0a332cf7b14b63e0c3328f971eed19963848f7b09123b0c52d8f830cca291e89592b08e1342b493b84530e123ddc5238dd3005e298472b923d058a025c78e81610af6165c2c58f7d178a3dfa530ca611d862a3653482d7003a41c2530ca471ba61c24a7a8f76948f1c247bb8a5b1f0620e476183c31ef51c2693b845314b63e0c8c88e57148e374c41c8ec31ef600dc3849536948f291c94f8ec2948f464493b845314b63e0c3508e570cca1f7c42487d3005629848b9943f088a291c2db92d094e31d04a1d4a61997232dc2e24a5b890e296cb008dd294b7296c1778ec3285e3ddc30d84870d4200bca7a8e57247a0b1478e8097215a506c51581610af6152c23a8f7d0a124e52177c4870d420bbc9484a5b890e295e2299276948f0a7472b803717561b8c0b0844500ea16fc7bb4a3d8e4a4a62506c0ab00ba0c1c87a824293f301249e9432586220fd4846832493df0e0489249e9881a49d23fac40d29250c9636683b10649134e19487f5284101de0208076821f1b5cab34109821e042208dc0fb094603342699101023522c61ea93c28f77329c8d4474ba56a447432b46cf8e3615ec30346c18362540235bc01502b11abe07780f3066606e21fcc65d0ece1a343a8911d16fe2eec2f885f5177e1bf457743bb8e364a62078c45729e102761fc809d058203c42d284a108a60eec3a5926b26f601ba1ddc09d0cce0b0436086af06a20d3c1a28353063248f48c88ef90b9a0a3c24f83a1157a309ca6480bc87430b1495640f1813a0b0436086af06a20d3c1a2835301e20e841dd8c2b0dc2464416285cd25590eee1d080f1091212141fc8031013a199c36086af06a20d1422d874b2322173414783bb1ae22af463a827f1a950e86078848907f249ac5a340f185824f541d086c106a21adc2ee845307f2027435e834f0f761b3c2d184e909ea13dc3b088b100620b041a8834f068a0d4c8b185c901e232b433d861b184d03c602792eb06320c7c07880f302c2012496c8d128d9f00c404e8667069e0d4c18d831f0d9e35c46a69291009e458c0fc8c7125d6327c9998d13199e0124683815e8d9f1b3c458d26b1aa51b3e18d916325b205840bf81650d9e22c46b28cd526ca3292458c2c125224724664863719051eee1a8809d069e0d141a9926b0dc10e8635b86c106a2177404e866705821abc1a2874b2322127c2e6828f07411d2e9358c408d6f0b0424e43f9813a199c9358c0c87770b043608351058a4ab42ee90ad24ee0e8627a8ace813b199c16086c10d5e0d441a2862d074246442e7828f013a2fc42ee8bfb159e115467386b709ea211c24f88530912121c5ec95371825027633383a1247a2f7c8c885bb08b6111442787bd06a20d1414786c10d5e18b42e782c1063217741dd8acf241a13d427784fb093e121c1fc90c50d123e94687809d16750fe618c8cad1a3a09fc55c8ad5019a295a1ddc2c10d6e2a121d0c3a100fe199c22d88b087431abc31686c10b8e0e844f4866705822f44615803108b6430c2dd88510f9e0eec1fc8c1d0912541c619862d0d7a1abc18d831918721d2c3928b1b167e0e945a443f9809a409485a9495184630bc13a9302877716ec357862d0d82171c4f482c10d7a0d3c1a2831b06320eec1f4842f224a312c865868f175a2b4438f877f175e30e45c885850ec10eee3338bd12186213c2bb85bb0e36342c1fc43a193d218b433386c10d5e0d441a7834506a602dc5e885c708b6430c2dd884f0aee1eec9be804918460e8421692e702c206a40c78c3929062a321d0c31904a230cc1d092712676311c17b83bb1a150e86160831b06322bf458b8af90d1e0e84625843715fd1eee357862d0d82171c3338bd105820d441a2828f185e0cb413f87bb155527a614e89e9006247ac22d8fa507f127a63338bd100fe22c622a8bfa90d3185424188689083013488f46678cce20e436086af24ae173493593af14b616ec16088318d1228f235bc2c10d5e0d14a7291248ccf199c160868388ba56ca333c2c12c4a199c35b835310720d3c0fc86828d6f1adc22e835310720d3c0fc82c106360c7cb1e815f24e231ec8888cda8d6f49c4680468385820c6c18f94dd08ba58f40af9271188e545c8fe923d24fd199e9388d768bfb41f49b345c98bae42645238605148910663a88a0487f349c462343a785ae4cea1c6c5eb11d10da622e849c863b2d745e18b6485830b0414e86c10d7a1abc1a78345063a0d4c18d83190d361a8435186b70ebe44941b4838d046e))) (q (ReplayFast.packedGroup 6 0x10c592846b0e16170c87485e1059a11dc00a85b70c961b64328804700920934947875908a61cac39a87410376092c00b802903b6183c89192cb193612cc0b084cf264a0b821dcd40126023762170c2e11ca636947528e971c7e0134a6d885d0f9e1f9481280a51cea0734a008e6485c30ee474c8e930d1a1d441708aef0be62efa1dcc5d7089a21743e787e507721a345dd8b1d0ee62e5a1dccda71caa3a9c7208b73204a073473b94011ccd076e1a68359241e0a6418684391a4e076c2e483b91892282e61f8c370bae0b8462645c997ee34f42e48d2487730ee4659818311790ee651a8b1127a20ee45054a35955228d43bb8789168a0ee45494a3594fa1dc451a4a7d96720ee453e4aa996462c3c2f78aa8964b192c32380192426127a591c7770f122ca2588cb23164a1dcc58847598e56170c36c86ed09de183c40684e5096506ee328928f0e0e1bbc12580190b86191c32886d90c96183c55a81bb0e1611ac3ac882513c51e4e2be88348eb31bbc39b85c48e17121c23a41bb8e0e1bbc0248047002a1c2c88e94130eca4acc39b87352c3a1d640dd872f11791c2e3c990f7068e43aa379c3550bba3042256c6f30e1612b256fcea11cce05a473b4acd959a2dc456f85f5174d1d661aa87590bb52dde24782ed16ed2f8e972915484c700b425d845b28a9098613182610f712f7e8a09568978b11ec91942678706099a5e1c54d25052ede0668b56855f08bc157954e97633cc459d8e45030e39ba1bcc6d30b8d0a2e145804300fa54a41bc824e96772ec47a78b3b1d0d2ec67988e6a975f0164a864ba58a3a1234a2048b381f20fd43e243d787ae22ca5d1c7a313dd219e97885648d8f054420488b0864f14442a941f78d8e1dcc0fb832689ab1b544f743438dd60d0c43384d48ce33d443384b938afa3cb40b58e6696ff3c940b58e5e83a7050c0e94b77a6aa02ba5abc3672aed2d2629a8f24819f033c06588f28fd748fc3f5933e968319ec1388680967705ec0c08e48811700d414f808a965f4e148e34b0584da177421e80269567160ca6147ab8492421a09cc1390b4a117403e87ab09420c0411347ab88ba04e403e85a50f56586c59d47ab8b4a117408687ab0d5a2cba3d5c45d0b4a2d0458284a116921eac08681390b4a08a422e906f251653ec9b785a508ba41bc09c928b29f6408c0fd8ab305352d2622e9540960b11742d2810d02722c125a0c10d0b4a117409c807d0dfa2c165ab850696032c045824b3b89fe45142824ab387fe10248ec4a138de656ba457c62722f6087c45747f58d42114cac540e982d605846df80e91426376c0c493131bad10c639b8333058e10c2133c2670fe9284e2cf80b71bbe42b4263921e81d32f9c5f1816b1b7e058430880e902fa375c5098ab31bbe0b1c35085b4956701fc22984c70b2e487c24d4a81858e359a509cdbf1bae37542df8a131502377c1518ab3164312d48324ab388a64efc1518687006e165c2ab871b266d2a063a084c70b2e155a509cbe717c601fc6ef86a1058616d695e8ab316410a0e010801707220a0a0efcb9b173a1e045a7416b83be05dc0b58611030a030c04381610b6a1cbc6ed81390b4a551a2dac5b502ee05ac05b86108b6b05dc0b586110b3e077c0c180c302c216d40608b411bbd16d62da9147017916d62cf8ff5142611ac90f8fd10db61d043958cc1197e04e422e84bf00fa128494586c32192192c2da42738bbe43e4139907083bf05dc0b58611030605845408b3b0b3e077c76380b7252202f20efcb4903be02dc767442b83ba049c21541dfa6460b042cf84892ac610b48b582252c5e04ec0ef82db03ba337c66390c519ad2d963a8847f16ab175c1ab92b09693167c5a0c7411fa211ac8564b3fa15a4b2c35082bf25591f0e3e193c9097e08b259dc161030605ac01981770c222a0459d809b016e3e8459ec45700dd2ceeab1859f0c4242b435094e7243e128495e84ef1f323e44a9085c8966b11ac24d4b2b816e02f2540c18502d6021c06181770c222cac35080b715012cae04380c30e5e05dc0b58611085a06140b080b71f520f0416183090b4a08a411292912a5d2c9e5d18ba50f022d52581c34b068e07e2580cb2716061da45804b278eea1dbc5934b0596562c143c08b2896431d0472d4b1f9a8603ba58ec5d72a422eda58cc37506fa095258bc657162b1cb439e91a09627213485c884f0aee061c392853d08ca18ea172c23305ca5662584c0b30a1a12ec95c8847109a41e43f890b928bd2c1ea1b9180906b195c32a871b0b6e381a402c0370e825574329829d217d074e1fb914303a6201441a4af9880607e2575c4bb0a7221d443c88271096184c9518ccc8a7721dc415940d0a752b9e2858c7e95bb2b9c91e8f3f15ba3fc40168af9017a0b1404b84bb08b60584221884710a62bac04c8afd8b162f7257ccaf9013212142c5849f0d363fbc8628ff695f348f479f8add1fe212ec016845b0886211c4298aeb15eb05849044aeb8a16116ca2a93a90afa3ee402b8fef110e11e4a7885d71fed2b7656e920b1f712b765748f85247a2b7479f4ae98336482256ecadd15cf4ebc6fa4adda1e22b747724ae380262b8617a80aa95bb058c9c180b3157a114c8fd809895ab1c7cae393a0955718545554ad18aca0b343a78680958b483c32b4ac387320b548c94abf87b6) (q (ReplayFast.packedGroup 6 0x3f8c577904e86d310f41b4892d0bf618144d38ac113651986554868708d2127216ecaa90d0e0ef4238843d08d2198c16e867f04d217741a4835508720c2a16ec687087a11a416e849d2c12177427a866095df01449704ae1a25644c2331caa90d0e11c423485d30cfe0bc433142eb80560baa331caa906d310f42f585ef0bc624c4560892a85e72aa4343846906d20bca330c68708e211a433f89b305e2181449642f38eb22aa4343843d003e11a46d382f31c8241c405491572c121784a608a651d590bce17988db14be013c3ac845700620ef473b8aa90cc21f1c994806b04024ecc3f088570bde330a330c6870eb211c4234907b10a64be43308eac85e71d6452f8457077a2aa4343847108de10f423482f322f239043318e890cfe101421c83490bb9198e46a875908e20094756866311de10143af871305352b0636994ac95532b044748a5f053a0bf434d86a10eb22aa43998eab1f9a3ab2554c019003e114c5704a5f80ae0a743ac83bd1d323f6c0be8037011e1f544258aa913db1d6474c8019003e2b044f68a5f08a60bf4570c079202d2b064d588e895530a743ac8e99006e0ef47ed805702fa023c3ea884b14cd2a4e134867e94cf1a1c21e801f08d2297c83880a922ae58242f094c120922996473865f11dd297e3ac8e9908d227b451ac453093927b603792bb057e400a4d5c01f08d22b8245ec019212922be3ef914f0fc11e862cb87c28eb30064848470b935224ac30289aa8ca317a44bb43eb88e211a41f54647a6c6463c2f493248c074ac475644ad88e20b0c58b43eba92e363a1dec3bd0b4a11a424d8453093e007c4378732877b11a42d2849f0d0e126c2298139003212b430190ad0a8a067c5609175012a0fac8c8829d00ae172c1de460388d231922e4c29d0b6e428a2cac5d711cd12ce34d849e877b0ef425985c9118a165482345c99f6e0d1482a4595918a183480a45459d32369c75690c51d5512ce6e88de3068a387a256c0310076369c0cf8dd087d7069404943bd8032067c8ba8f691ee61d242dd8f9b13590d160b6803b16110c7e13f845b0779072e53281cb14cd0b8616c88ae82bf008c0ac83d102bd09361ca82b7289106ee15f8cb482a71a740dd413f863e02fc30740478c961944125830d02a61cdc09f80490496011c328864b049a4f940de424d8b86191c00c81530f52093438585d90f46192c328813f0e6e01241258047117a4f9453e424d8c9612b20ddc5a926f5054e1268453027e012402180290c961c6c2db815305c206ec1a2844500e6211c4268851109241ec42990b90fb61f3c24f8ff508ee1224259943f02c215140c2817f07d6525499495ab191243ea2a2c1610a8a013c958904d1e1a3d9c5f195ab1fc115160b08f591dfe05dcad58fd2896717242598185233636dc7088bb31c4512ce70e8db52a6e383a1a2c64b2b1906ee0a9813f0092011c00c86470ca216dc94781bb090a0d1423a95bd1876309428e81bf206a30a20ddc64b02a606ec256c46b093d06ee170824d08a604fc0dd8047003200a4323864b0e3616dc23a870b091254842a284ad0965151674d85379d3e0c3c74844b3888a211c42688532172466c2a244ada77606ec0248043008e191c32584ad1b2627b451a8e4a895b0b8412684530496011c01486510c961c6c25d817b030e1244738832d01311246285857d0a6d0b861268453027e012402380290c8e1c6c2db82e11896313472a8ea109760d14753850b0a8214dc52f8187172632ec02b43458032191c3ac42e1849a04fc02480470c8e16dc229932514be58fc02b82e119762dfa170d1c119763cb20a9c64b0ca2191c94781530376170c138c9ed0bb1054e2c5857b049a114c09f80490086092c0238019005200542e186470db2192c38d849108ea50dc28487472af613d417088bd036a054c1ea961d04e24a646b18c0325b23522170cbab0a3e183c13882e119ea05dc64e42e1830a05fc6454271987630b4ac98c24849b04fc024824b008e192c256827105c209341a2835121ee034687f80d0849b1654396864b049612b4138824d002a183c25980d109d6326a2cac64b008e092c024813f095a09c417080190db21d1c242943685c31cdc2ca87a10c0509c6325824b095a0b843d0827101a1180e0de860314fb2ec459d817d030205e472642e185c206ec02185c30c8e192c22d84551c221b644f685d91c2e0fe470a4a35a562394a170c64b04960b84138c27121d127b6243880d968243fc33d427184e243fa3accab5090a50dc3074753897651d4666474d8976142c2a0424d8de209322e4cdc71b5254dc6e74569a39611122a2ce931d4a54dc71d4541a8b23332259c6f10032170c323875308ea50dc28c860e83b7146c307413f83b604fc256c64b09410b8651289ed0bde289a0edc54b0032191c9098741002e005432881db0ad21d3490741db8e82005c3238651241e076c00a859b0ca2191c2a0854b210e057420381590a8e0b840fc810d09650b862a585410e56191c328922302ba05643079087080e0d7c0fc424d8dda03420edc64b21ba04fe0248043003200542e186470ca21b64325928f0eb2076c2448475242612b4406854506be0d342809323027d076e3258651251e1cac39a874104960054592846b03b6151c2cd84e10966183c1a6835908720c320edc6470032) (ReplayFast.packedGroup 6 0x1c348f396128bef104487545e3925e0df44b243dfaaaa0f7a2cac7810f0e26822bcc6730bb115a621e89a704d224aa2a4c6ef0e0e46822a2c96d0bce26121f5c97b12fa1da44bf43bd877a24ca178c2f111a10f7e21e8025003250e436985cc87b7555412743d1937226c42f9892e86d30da44da43cd92f617cc4bb43bd92461e04498436993661e044b142f392b625ec3c0897c8247048c4dd89b90f022592174c91512221df4489420d92e225f43c18978836b06d43bc8785138506d64de876f1375048e09189690efa259a091c78b0f0a26fa03bc20d0eb20ba475586a102461d641748da7006208347558c4d1896405c0da807708e210ec23486550cae28ac2db860f0e0e20342b48eac85d3048c80b820d036a0ba434d86a10e6609cc2ca905c85d3048c80b820d087a007c23482e900de41c405488e922ae127c2f0905d29822992174c1b5013a0bcc02780370246405c03b847108d2195451585b7088a211c429923507d60ba2179c20d024601dc2348c191c521a8451582e9895a1712106c123041a405c03f42dd83924cc2106c077004a47e43ac8123040b18b42a241b582461d6474c9017036a01fc82341b58246405c3ac8e99077a3f6c6b08d5f00ee11c40da8b1500ae05f499285b7118d048e0918205208e1d6474c8077003e476c46982a3200508162349600836b01dc2388cb4824720e4091846908ba49dc7f941238eb23134625807708e2009414a8299080e117400c801f28ed02be0128019003e008caad407785d20b7400c8023041a01dc58f8113024501de3ac8077077a39dc0578ea10afe3a9c74c82dd073e395425d817b1192242c1f283df07b60f440da898d128e25744aa81410cc2149c366820507e239049d9872708fa1f7c41588490c663332091c75900ee0ef473b80af1d4208342bf8ea70af60ba474c82dd08de006400f846900462c7c091813315be369c0188457239e1f243e388492912110c720852f05e6139c2b780ab2c12509c47642f3804a006400f802312120f944be420d80ee1d640128019003e008c1068ea70b16556a106c2f305d201dc3ac80af1d423a646268c4b077a39dc16e801906d2390469d8da70062115c8e78d450f9a395440581231cce2b7c0e1820c86d301dc3ac80af1d423a641de8e7705ba01449c894ed15be048c72a42f385d201dc3ac80af1d420b7400c802302262c7c72a84bb11bd0ba603b87590032007c1748da705e6044ca6b42f388d20bcc27684f109350bce03b875905d2369c74c845d08aa23d2174c4b500ee1d6474c803108ae110c42887cf05e6399c1748759077a01dc73b82dd08de00640118113022e395489681952bd90bce03b87591d320ef473b80af1d4200c425a8457088621443e7884d21721fc4423885320f23134625847108de05a42868663026e14e429e8e551d4e1c6c26491a105d2080c921838b0e321d6c30142e98eb201dc74c815f809e115ca5840af8eb201dc74c845508de0b7421e843b0eb201dc6268c4b045a02bc2cb854f096a06bc72a803b033a399c1ed8e99077a39dc00c815f1b4e34ec22e8e4112e2256c10587ea82bf00ec08b9373267d02be16e843d08761d6403b8c4d189608b42378cd880ef0b7403b80af0876178c330815f03c613742fb843d0032007c22e88e100f22374225826911cd048e2378019004644b40ca83cd01e902be05782dd0bc601dc3308369053a45343eb90b9087a306460b8e2502464aa470f819d0f41048e16e85e300ee19840578e25182e30640af81bf06d20a748a687d71016006401184b505d2387c0bf84bb0afe3744091820c85d310f421d822d1c1902be16e85e300ee19842fb8369053a45343ea884b0f9600dc00c802308ae458c8e7949b088a044c25a8b1f246e3dba03bc0770bee178c14e8019015e526c25a82f300ee17dc1b4829d229a1f543e5803705ba00640119163239e3cb4091c113163d02be6718ce108a6115cac28de280ef17dc1b4829d229a1f54425801f02ca02bc25a94f908a6115c09182e90a92233407280768a93131c70f42e9853a45343ea884b29f2114c1b481650fae42e4234850d0a7215ec24d4123853a45343ea884b015e12d4a7c845306d2059423481230a922332057c36902ca02bc091846f22120b7423783e5220d048e3ac83bd036a2332057c037053a45343ea87cb0bee006401182dd163e044c8e7846f087a10ec05782e91832387c60b812285d3006401182dd02662c7a091c22d23d102be099829d229a1f5c40583690bc617dc01b87d50f96044c8e785790af611a423781650afe26ac8b887d120f211c4012801f024604d417480af037e46bc92142e9982e0ba22bcc165022611bc00f8469041a43b40df80af135615e40998c17024604d417449ab82663892331d5c1267e080c93c466183d2057a2f1c5e30bef0a748a687d51096299c4f645e38bc60a748a687d510960b7415b81471e31178e1b4829d229a1f5442587d120f600dc16e9333276606fc0af82b7028e3ed20afc46f02bd0da61de8fdb053a45343ea884b06d2051c7f64369856e0b72179c2dd058611a441c89ab1c52533c24e42f18be623aa16ec43d15520b7417982f10bc20da2179c01f20e2198422982dd05e62aa43438a5f00ae0a741de843d08d21764b04950709ea162c33192a10bee178c4d946639e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d447b891b13020d9c07c8b5707ee0c42194cb7f0286233a192c3131216240c478890d07ee0d9c07c8bb706231bac84642f38436008c00c821d01de024c237821702b215ec397825e84d324dc3c1893884cb1e84b0441b5937a1e0c4d240af80ee074c475877f00f606d405741d38246236a0dac0770efe097c0b0877d03fa11bc0118217043a056447488cf11de232c0e981b511b1074e07c840500ee1df447483130e060eac1fb838f03a620cc2ac949f0982508c33c88e704ca235212fc0af043623320dad06708e2009438983c92a8a0a5203dc07b024601dc476876912ce1d3c0da87a1122909661ba83ff078e10e20dac7710ed626fa03dc74f00ee06d403d825909d6097c0878269129e138c27a84f9132e25f447f843f06ce26b4aaa91051266046c4da410f89d60c64087426980ee1dac03d825909d6097c4a684e309ea13e44ca897911fa033c1b39555220a24bc4d8811b80ca112c08d425f931a1dac4c4425984b21dac3b6899e84b326ec3bb89a280f71d3c03b846f003211a4011807b04b213ec27a84ef11fe13944d19103131a153c4cb856f129e03cc2ae80fb019a0d9c4358f6310e6160ca98425986f201ec12c897c80f70de416081b50e9e01dc3b6825f133613ac08784f906f2252c27a84eb0032008c07984eb130a23ec066836712e6138c4c9807b0ad2112c22d811a80f7006400f827500f643f212fc70100ee1db437386c904d213ec27a84ef11f2139488189831322097c4a4426980ee1db40da82f3062209a426a898284d313ac21e8601124e09a42f38986862325c4275896c85e71c0403b876d0dce10fc1798970821f1bb4238846f0032008c27c86d723421c641ff83c719d603bc08742f3887e1b2427c910309c623d44a2896f04bf128c11dc3110b7e16e43528328836b1d3c091807712d2257c3b584eb12ca25741bc84f512c210fc4ad412380ee104c091874f0ede257c31981b509ea13ac1bc897d131a10fc4d641238476097c4df80770826048c17983250c120ef2192c9bf00ee0bcc21e82690be20da2091c25f00ee0f8420984970245097e11d825f2aaa44141bc8933136a17bc4dd425f847601dc4d6825f064a231a12fc23b135a097c4d1832589ea25f421f84eb1319097e11d89c30af226d43749103129e0c441b1825912fa13bc4c6825f0dfa139427d86a9132e23fc3cd80fb0416250ca1083f304ca422a12fc9ad0bd224ca12cc9ad08a610fc4c686d50dfa1d6211dc0770f0e248c11d82590b2a231caa286a90dfa0db212cc23b124613ac19283df09ea198c1da84e3081e19e4aa294c10ec61aa437f87130ab213e437e825913560fd41a18927130e23dc4c0825f12a90d0e21f892b134e23ec4c9895704bf0dac12f80fb08960c4c1a14259924a25b44b988f512de254c4bb836b04be1b2c07d86eb09460c4c1f8825887bf0c9403b8785019e26e2192c0770f0a10f421d95550da6441427c8379036a262449788fd1362138c87786cb06d61ba412f899512b203ec18983f107461f1440e88c32206253211dc92300ee08ec19284eb07be0fa40da84f506f20ed21f4c0770f0a11c423494c109ea0fa488283790cfd0fa61f48979124a25cc339865087d3033c33983e9087e24ac2fa89a687d315144c343dfaaaa13d41da89a10d521bf21dac97f135e10fc4c7432580ee1e1c21e8595127a15b41f989910dd60c94aaa91030dfa09a44cd89490daa267418883631306099421f897109f623e407d94e2864b01dc463836d0b2908ee49180770f0e08ec2ca88c7127a2474192836d86da266c1bcc37907bd0db649485790bd22672192c3f300ee1e1c21e955522061bf4134899b12921b544ce831106c6260c3748265087e25c427d836d11f108ee4918413087a105c27a864d053a0ed41ef865909d608ec881826909f2134c31c80bd07d20c9421f898f0b162092192c93b123225dc4a288f50dd209941b1823d01f20c92269c985127e247c4d3894b11f60fcc374826506220d8c1b6c36d01f2423211dc4170c9a0a7449183df0cb20ed427a841309f2440c275823b0c7202f41f484d3087e263ca51882489a725fc49285790ca108ee4c2891f11f624ac4a5820101f208ec2694417924601dc3c2843d087606d44a0892109d6138c1f98989132a1bac4f689a92aaa1b4c49784f921de0dac12e88fd12b2080418983a31166105a4f6c0770f0a10fc4dcc4f512f1193649184f511ba13ac46988df087e23941bcc64d06f126ae48f843f12352686208959c92d710fc4cd40cf935210fc4c440c9819e251c06488f692bf16544b589690eda257a463c8c713761e3c4d148c78f0a1e1c4cf478188de008c0ae88c702b118ce31987810eea270a4b1c6ef0e0e0b048d04379887a0de21edc02500320f6c12b492380ee1e0447545cf887a1b4c2e74915937226f43b489ba832f1e0c4874193832606540cb84392ad20ffc9a149098032024a464c01905fe0252463c56b10491fae00c802301da13b407a47cd88d2582427a849c8f430bfc238802505f60a522bcc43d0af11d6e17888e68eb324cc4be860113591c2e5b7870a87a310f41a4837d0bba0f42393c6db0999198e21e86748b2b16544e1877b134516563c3876f13490f862ca89bf0f1a268a1e7c3e1079d198627489888c6727043b789be8c071bb4238843d08d2) (ReplayFast.packedGroup 6 0x4360e9807b0a8e237a07cc09d03a601ec238843d08d203e42a382e923cd03e604e801901ca024c0e9807b08de008c07c898b121613e430180ef02ba1cba07cc4eb09d20a5c4bd40eb83a62624274829712f1039603d801908d2008c1ee80f9021a0274072820d05ee22f40758ceb042a03cc274927681cb0394471410d81ca01ec3d488e281d70f74238846f087a11a41ac83ff0806479c9a140e5843203941a1810d01f201ec1ee825f01d61b6c2a68329037204643d1819311d6030c46588d711b2234c1b983a503ed064e03d80f904be0f74086854d037204643d386db08761d3c1a1857b08e210f4012831b0e1a1b0c188829482331b6c194846f00ee064c3b9838111d5039603d81d311be039408c434385fe15ecb04421980f60f740e988ef0f321c1c5e188de821b01ec1ee8019012a086486690d504be03ac36d88c9068650ac08688ee86871e64879410d91d21ddc46b810d11b21d541b1425f83a6237a10cc1d300f6237c08cc6db065103e61a18213043207f403d83dd02c2074c46f825f1196233c47480eb0db60ca407c88d701860d9c08c87f9116e0d8c3b3877717861c1c477436380f601dc37b87a311d50d0e109821b00f60f740b081d308de11a43d388df04be233c5e180eb0a9a1c3438388d70c9e2364477857511a615841d28098865310ec2a684cc85ef01ec1ee821b0a96083445e81bc85e310f41a185d883a70bdc03d843d004a006421d801f00460ca403b83630dde1c1c0e9836d2ab60bc4474809d0f121b0c36888ea85e301ec38386ef04ea10f421d82c10ce61b0c47386d105e10db603d83630652074c17b8275096a0db4474836b0ce61d6a1b6c07b06c61c1c37782f704ea10f421d8687013a1b0c36c86d10e150d8e194807700f623bc1b688e90ee20d8a1b6c07b087a0db436c8bb486db12d4194836911c6125c088436b86f213d4088436980ee01ec3b9836383fe23aa194c2f700f61e9c3d188e90c0a23aa188c8ef004a008c00c801f2ab60434474847108de11a48b89497087a17845328d7a821b04341b142f780f6234417b81d3062223bc473830111d20da43d1832886d301ec03b8771224223aa17bc8d108e210f4234830105ee2a4a086c5590aba04344704365806e4dc21b1c561119d0d0e2388019003e11a40118b41160a19ea194c5eb11d50c4621e9060821b10ec08684dc852f11a451a407b862223b403d8297064b11c4012950a862323b403d8311062723ac35187cc862323b403d88d105e6181447442f38dea10f434c85d90eb5040e0818af885d31bb44c542978b4658220a1c5130285048e01c812284d311cca04424d8c420932132c43b1569096e161956084b31224411411b8ef2046a123c51128c5033e01980ce847700dc222421d8912513a10bc487255508363d4824683ff1b445d141d3880a2fe203dc71b00f506d623e8ef6832f11acabd4159856e50920a1c6bb09ad048e14f881280bf017c8d6411b8d0e2d82087c02d204103ee1538c4e819f0a948ac40af83024e6203dc077019e01ec0128019003e008c475877f2ab501ee0878497021e033c0e980af00f601dc00f811b080a048c3be80fb129a0964675895905d21e0427b88fd02862484a60856b22ae0a5a0a1c1ff0286184207dc123021e01dc3be80fb09ee23f207dc123021e01dc03d80cf023613843be89950dde02740e980af080a065c21c84ad073e1b14372843d01f6056440e882110da219427489890946033443584bd0ab21c74695823b0d52171c4d44197824601dc067877d07a2074a0accbb70cc1043e0878123819e23aa087c077021e1df44bc81230c1224ba091c1d3015e01dc03d80cf02361014091877d12f2056421c8471004a0bdc10f41598c12178a08dc9c10efa26f2087c1d30602033c0878579023624c449285f11259046e2bc83cd0af218242fa89b2821f033c03d807713820fac3048934819f033c27a80cf09d6074c03d8159021e28b41da898f12a2555488284e309f224d44db899912020d9408d415983a6033c4f786a90b161e72088c8e511ba10fc46f40cf83a6135403b811102b2083405781d3070201ec0da86ed080a10e404e84ad08de00942a780cf0b9e0aecaaa922f07b61b4c237843d0876008c87783d702ba24245d581971221033e03b80cf0f0625ac4c1415989f613bc03b811102b2440c4a487831299056619080af03a60e0403b807b022206d4376840508720274256839f08de0064011854f01e605644c188f9133e033410b85330e3e243c55f826907b6173c7a3823d1335085e3478f6482b31b343c1898911fa14bc5db80cd1042219427285ab132904460e980af00f601dc237801908d2008c0ac8217064204444d28a2d09f613bc48084e50a9e263c07980cd0ade14bc79a85811ec5044620289ef0d52044210bc1d30702085c03d910312a1085e0e980af05f611c40128405043e10e20acc1d300f627bc22983790d521b541da840502231a6c3af40c9839a1842057c1d3015e11bc13284eb04361554179811101921af42c7879c822301ec47740c988460e7c10d802309d6087410b83810dda007c271811106c2096c0ac88d9220603220acc471004a0f24a3f939a8193008c00c80ef08de0564064891711e624144a3814301962d22064c31300460064077809308de056419280c90652)) (q (ReplayFast.packedGroup 6 0x20462245358b8614d2369c3cb28551b3626395fa8d5f012435743f98ab20fe218bc3170f6d134637584d08c8f116432342718b5a09c2365c03d215116d60d785b487371ac41cd4363aa762dda1adc08310d1090622d824085b70d6c16d41fb86c607ea364c18925311b0e35586b90e8d17ae5138a290bd62892258c04300f20a2c90344af8e2e12c43614109895e042228cc5e91449042608484dc83b714640ed46c5806200ec01b8d928d6b285c51f877514851a9650a81e1273e1e345294251a2061bf4128467f9496293c3b48a4c8bf717ec33f878b0ef2294a33fca4b0eea293a0efc1df0cfe2e843c58b528cff1e143c1877d16a119e65398a6b14d903ae3df80eb143a286a208c41101a119ce01b912e8ce3277453d8a7915211816593901d17421dbc5a845fb9432286c3b88a1e81cf039c30285fb147d0ec65018a0f07460ec45004257845e0acc12b466388221034340431da79e438c5cd8775169d046e5ae831d1782046c3be8b628cc34c9475046598b7e0822328c45b2571193e0268481292a19363ee80a08c7305ec1044633822e0134a76461d839205f42f3460984ea019a301c04d003d180640488070ffa41eca43453f897614fc8e04209999a21ec104454189761502225c2cd089517d63538b0a8be331841aa8761101917be2df83648bdb05d4440453fa30e14fa2f3c5812725178e09785228bc30b2caae45d985724c8400b846e819307240644523858e15a401093a6849b063c12640cb819653e21ffd38927ea184212ac455258908c663092290a461ab42e640e18bda2b3206fc5a313990376a66860516e9017e118804900be579c12a80dd01be03841ff45cf89761154a2c92b88b7315fc41a45ab809e165613f857980624ef4222435586aa43fc608417382e603a22bac7dd210915b630f9122824b10b411782d7106e04947e5821f050e11b40ee456b825e4ffa07dc2a701f515a619981a1292115360bf81771ecd152e0bf817d204d152639493568a8f06448a44545a902215229ac61d2b0d14ce31082b72a0514be14e853a8947128c6fe433b898e531c19d45138b6e08ea27bc5a727cd138e36c802489c32ae49d944d7816605b406c40a7855a029a26acee9107237e2269c1a90f8513361619464814f34d453482d7003a0c2405580a7085a2f2c0eb9310897b0624a92431f80620c7c7a444ad8556271a251c8391dd911d67b894731b9d11c63e3815e88df1884aae81f688d343c46d8444b871608fa21ec22f03ed0cee8d88f5322920cea21dc2b90c42425c51744238572188484b8ac4883b06348bb44178a120b72202d42f1b750ffeadf93c487ef54448af43f58e4a015a137c01d00b209bc12743f38a3a4fba1f8c28928fa1ad21f5cc9506c10fa632d873126090f8628b8d4087bf145c17443db8c420adc5e343d98c4e0c421ebc511091a0b721e8c35f06b207c4ade43cda7f2153a1e4c73b16610f1e1548395271504a6094928a874b122c17b83a4877b122ca4c9170876b045c98443af83022aca1d5c621215d0e962459497214e0b721c7c08527b10e3667f8610860b0aec18243798e2a2bda00cc019175d0dce00c92d286df0064597436d803219c21b5c019160d0da600c921286c70064939434f803227a2084c0190211037600c80dc868700649964341803227e2194c01926f10c9600c9182863300648ad4313803250da188c019282d0bde00c938485e700649a742f18032427a174c01921610b7600c8474804f0064013429782e6184207dc0fb060509f6115812284bf543c4fe422d80324bca10cd4590881083634c93da836b189c0da4209897614e2100c53b0fbd05568ab801d234a05520fbc6211589074e0b68aba832700bc18f41198316560a08ac1cd090205cc99841118a1a22aa086c031089103e69af887881d71dbc3ba8a5081b715640e494be81ab036c00180d481cb014423e906d00064cca068c01915e23d443b040cd81a22a1203dc019090a161c23a91bb22e2045203bc27d0fd1009614a908725fd008e07a84f101d9007e0bf82dc80330064012801f019a008c46f8019058201ec36d8549021a00944f98076819b13ac1b54023821a00640128077019a0de401140cd803e006424b84b50221008e4f8801900f61b640754019804a01dc00f80e500f60064011811911b623a446b80f90f1641ac47588cf09d61b4427c88df0a92232c079834f019a0804a0c858f190d046603d83190dba152407cc02500ee039446d88e90ef223ba012c313004a007c03d87a50719009600f807b0f2e1e9417888e6803f01ec00f86d101f201dc3cf9608803f00940118019003e556c07288db00f623ac3c680770232235c18c86dd0a921ec419282f28233039446d88eb06de1e3403d86f7116e210c20e883d119e236436388cd04120ebc1a040f981f2238a086c0e511b503e607288db00f61e3c3bd88e901d7258c47740e580f603943d387a92c11039603d809d04be1b6c2a488ef06d2238c0e988df01ca03ac04e807b0db61524274829712fd0396072807b004a006421d82ff0602097c2a386db099a1fac1ec9119192503ae04e80770032039404981d300f611bc21e843b004603ac3b880f907b20f2c216815d021a08b408c84eb09f2242c0798baa8233244c3f58baa821b1dc437688ea81f301ec08680f90e91) (q (ReplayFast.packedGroup 6 0x560c14c835f2405233683a95889197539c1b98784919342e495346db85861b6a290c51f0a42183ca0148c78b82417a462c87b0891112e83c9513089521f624282f6847b0e3c3ef93e281ab05ec30a868b0e3e4e9443e88790aee1fbc99c863b047a0352461cdc314fe375245ed2fb0c420ae484b80972b320a640c695230876477a375c6a118f2539c37586ba916f01441e948b3805656aa41ed1911b851af631082f708061af206cc16f01b101d6043807486d712141b5414f832a053a06dc76701b52026935883c86a312041a8476b807a202208cd30b02310ece150876a83970ecc0e547dd88aa1f7235ec2b315f504961d381248b6b11cc2da439b8d7a0e6a455c233262d0d2624393cc85b70d2416d489f8a3e538206dc65d01b5017e359805e84df004c13743f783160fda447c3130e852206028804d1b8d21ce377830e8f6316a421b86a30f623e3a133c5a90d46099a1e3cf9308e60f1a438c62129ce0ab42e8486d806a0a8c928961890d71d4456d47b3a2ba417a3d8c7b1083e1eca434d12b090600ac930909890cb401c345900a90870f0c74c483f9b423a4c7bc8ea2889741ec83c80a50896052a41ec621055a566498b924e9067583442a4825822606fc01593f0904706fc7fc80c89043167c250481d855a11ba326c04d0c9a0312211cae90d4251b421147f98b76224c42487f91a15206e121961080ef072403b47f98882132e38d84ca87fb0b54915425d854e1fe203bc1c11cc101563448da280a716fc01e85d708f6185434487dd00aa552c69c888f0cd2206c1fe825d00a601da193c587064d205e15088c490271a8492c45f7831a48221b5c58726d20dac19345718bee15c2404c5c1054251323fcd1bb0d091fde2dd87f683bf1d440ef47f78c2a430c42788470aee209c685850921c91fae351957e8fd3116c36545f78bee15ba174c4850add0b3e288848505d101563ee954b08f61a242eb86150cd20ff469c805100aa0b3a3eec5bb113d048626d81e50241099e21b826689af2b1c26b47cd9eda4704826442188420c323d4c50f0f511f1615084bb030e1daa1a9c2a106a512b619184ac8f8720dc77a477189761dc23dfc2ab13f51ede38f95928d6f170429e41799d0a05e472540fba42a0b3407d439185520e448ea40fb851203ea210c42908410abea1482af22a517462e89317255d019603289c48877318421d44038a3a0b721ccc19b0a2e1adc9d641fb83223972077c59b0346439c263812f295601240778221268a008420181fa8233075c08c92cf03160e64235913485cb05940744257856631e4874936b04ae0b94203902c8f53020c30a92f123890b86a4682e08f4f170410447a5a85e36923cfc0c11b2a05b46c9469f854254ca133d3e509ee41a4184826704490d0602490e904ae0cbc1a045af8312501a2ccc3c90f3d15b634f87352372166432b92e30f5a153c2d7856c8f4705e42f347a185be50ca3cfd171260d1e7613a92008f374e0c7d046cb84fe0a8419186ca80eb0584371807510e10496092888a8f2f00bc0168f428f1f05948de478d8e6a1a7c3c24685a44a1a148ce478b83ae49323c4c30101d507e615182a51fdd041e0ad863505aa041c0fc478781924d9a388c02b0e211dfe1068e168eb714945c281851b8118aea178d9887cf063c21682a9072a1dfc1f386dd0e8618ac3ad4111838204423c2c6212bc91e0e53e81bd13bd1e0687083028eff063c9ee43f58e3e0fd23bdd42f1cf91de667f8e848eef1d3c8c4477585ae0aa48b24773a85e39fa1a9c32306a508fe156823e8ee302cc01d850d02d20824666903504062b220a7c14f232d1dbe2dd85cb13cd1db6a3a84488ed71c942e093b50ed2213c23291948ed351649da475f82da073405991c519564d6212fc25f16651d6ea2392ee8eb3522442347278f4a54fa365c5c10d95193e32793148db71cb432b452f8a5e1f7a29ed4e91999106e3a88a8e86cf1d241cb8742823b1c9c36d8bcc81b314340599279192e14f406980d908360d9c41987f702391636239858d23651d5622a92b9252654da046d26d01191cee43a92a88e231a24899464388b2510a1a9c7110c850d46064809e829f32540a793fe86330d4c1a8806106311cbe0bd86588e53517443d92b88e47061c2a0471d8902180e01586028e3316f477447179ebe02e47d143f7992a0fda38ad1a30f65005601080148e2712ec58992b88e23205c002470b9ffa0c8c7ad47038b324f02380d521061d077e3b381de8dff120c9c043cd8e820b0c95e92e307991bde0e482c9268e179a377d2b50eba1c4416e4549806e4534a1f829d02c2196c971956c868f0b0c2a441df973e130488e834703bd12960b891bc862f129418b46eb8e1a445a374c2b70c42594a2fec5fd22e50cee2cd833a8dcf4ad43ae911d291d1b962be86c98e461b22368d2b32ae208fa045c08b217612f2327d5532389158e5cf8aa10ac62e3a18ed3cf063a193c3c6877b177d193e18e93cf16be1dcc5ad42518da209422aac2750c9d086e2a7821b0aa91aee31082b30cad0d1e3b1875d068e1aa4892458d8b1a55e22dac46b107d10f6159843c80f7144403d454b88f62d522a4d1d70b690e6e35d839a895f021478d431b8a964c6a084c31b095d005600a81088a2b14542a44363a52a0d8a16dc35105b51b5e1d48f308dab) (ReplayFast.packedGroup 6 0x121c349861b08ae4be423888470197032c32340e3809a121c349861b11ca53dc071816b08a650fc96487d120f6558c1a88fd482af0e34243964902ae23cc188838d1236184405985f10c2239c45d58abc82af0e340ab85f1890e1a4c30d82c52322037c2f890a282af0e3418888f3123639b430d848705ba00c4349949708ae4be43e38847292a4ae46798e6f02ae09fc7de491b871a23cc188811708e2420c48ac03108a64e8c1da903688e3121c349861b08e123ce412838c86230c4457e838c862323cc18848e3955a4be414e88470a26428a188c311071a245448e891b1b92372c6e0857f0392142c4719478923f3d8c79a91111e49247648a8311071a121c349861b11ca247422e94f6923b372c6e091111b7d24561c68311122a246c6e4838d0622372c6e38dc1039215fc285861b090e120434993b30fc622142b2874f08aa3a2248dc38d1233121cb004917a7661f8442b845519852456243861b11ca1a4ca7b845d0bb2364a188c31111e71b0c1c6487b8a16105e25d92c5082e5212361c4872c91138670890631bb1105e2bd8453042d0c461c686930c361b0c1a195b308a6117420b8de91bb2070496b83111c1d105e34995b308ba114c1a184870c361d5c42392b9045a37ac6ed841709c11b0e1c684870d26186c361887b11e2237493b48f1a9ee239422e8dd91c2244446f4487b8d860e3407180512106114c22e92c51c322f8c6f540e3890e1a4c30d94f711ca114c0b592f901c51b0e1c6887b0d86420c46ec45308ba38446f48d451c1d1b0e24386930c3653dc472845d0bb236721aac4870d26186c36188dd06aa4b1a43dc38d1fea0e3441284870d26186c2d1908308a6117497c88472572367c86986c2904b165c7fa475789161d5cad9847312291e6e9fd80c48efb20941124491a3223d1a1c6d45107190fee3cd8fd6871b0e341fd84911ed600c422d809b0ef2352cb268f388ef3116c13f8f4700de46447284491871a0fecb2684910ef213a604d8b468923121c34d90812322114ca83849f01be172c27484f509223f94913904a892300c41da8fdf23c63fb425d8b8b171a1df4248477980623a8c47d8e728e5321ec221438da8a20e320f2c1e52af91926245845702be23cc3e3438d87f60e3432491eb14c2393a324c38d0d8a0fec8f586490e511dde93482c88c93593434d848714c21922394ca611c99192628584811c8a15fc16481c90fc622143bb8564871b0fec8f583fb0d8a0e34324964d0d3612ec39491912102172c2dd8453244e121c24f80df1fd213a43478b8a8e53431c738464994c23a6a238c64908e10e361fd91eb14c21b141fd88f1071a1a6c24084870b4a128422992b90e52244442388530726174ca7887791cb90e36319845b0e5224441c68e6a91e3120424390c3108e1a6c42988f11d2124460e692d6920b121c34d806f08a653da47dc45b07691fce34d95068f6f224447546c58d36121ca8340d981b257121fdc90b07f6384c04d8a611fe6368a1fdc6c507f6242c04d87b71b8e1a6c037845322fe23f470747b78cca0fea362c3fb1216026c24386651b8e384434d80b700de37a422994f71222383a34ccde30b061eda270c0b302c6070427043fb9216298434d84870d8a36746c986991b420fec6cf87f311ea365a3f9c58b0d3623ec42984ab02f612ec95c87f3109a369c85c93a48eaf162c24394890957114cad943fba9ee114c1fd84aa8d331a046cf84bb285e36643e293b51b36211c4268cff20f21fc485c89051b291a0634d84872ac653dc6cb8453039216ec89c93b285cf1d5c34c848b0d022d0417384270df652ba48ac45325f1244e24081c90afe142c56893d6922312ec9c3490f8b762b52486cb67221e2db2485c45d2101242609c8e44920b0364ae049038a161c8a47fcf2f1e3e44447a243919bca37e4700817b097623fa094d1a5072204a2480c5bb253523fe666887b90f64e9247ec5bb238123ee423927c91f3434c45e47078d721c1c8c246c3890e1a4c30d88dd0be2428c16186c28de7121c349861b0cf6304462c46c38d86461437994188d5b1ab45e648f78d1e2b5247ac69b2c552096412822891e75224239864891e3288407848ef8342512a476cb8116f217cc56943738a420dca475c71f0d1e18ea474c69b2b1917662a185d891cf0d2499245c98b9208ea472c51705b9238e05187d086d30da43c248e1858e568a46fc4870d26186c1aa85f1058e506a406c6d90b5a17322a1c61b090e0b742a18ff4846308c416e4355901a0d54a0c48dd890e1a4c30d81bb0be2194a46dc6a122fd0d262db92c681471204349907b10c2028c2b282cd0e9e0d222dac61b090e1a4ca4b825b058655ac2da941b0db24eda46cd3b320751a5e23e94b8884306e437189d4836b1a5c0da42bb85761082137c30704de0c32313c48704db0b64313821f04da0e4a46bc09b017d235615a8e048f6f36fc3db8de291a745749d24897912e42e4893488f911e2ef2468c02f005a391a357cfaf2082388c01593328c6b12d435744039e660f0c79742b19f763ccc3e28fc6833b1214201415785621482074d4a102ca42f403d80e8817f0aa41ca943d032a11cc8e48299002e055a03dc19d0c6a041c05f807a919f4ac47d04107820e360a103d2b12071055e15480b9287a081c1cb8195072a11cc28f82d502ae)))) (q (q (ReplayFast.packedGroup 6 0x37418584ef03fe086a073c8692a6d0376073952101b9122e2d2800708a61a84856819708ee0d540268033258a0baca7a82cd099a122cb0687c92b56459c0b082750c8e0c1c15f9000891740ec81381830c8d0bae019913105d61f7c3e98849296e50fa238c0071c15106e35084cc8773001c7134355813604e405b835500de115470943558fea04e41aa85a507be106c0b08183077212d427894f90452211c21688532a6e380a1dcc41b0306058435085a5093e0f042d987f502720ee490f88471c0a08ec1618b7c88371a842d2849f078216cc3fa8033083612d41dc87d1108e023c232c23b053a2df21dcc13906aa41e442995371c220ee4707441b8d420f042d987f502720d5400394f90ce6211c14e907910a654dc7088e0f26021eec6ec8e170e960644346841a87bf1a84ac543bb902211542a24147916e051a1b3c5b70e12093a1aac139013a001c2d280b71c4e1a841e090ad0942388c2368e1508a60d5470e90b3030a142c14e940b0b9d0d562d280b71c4e1a842508453215a11b460a83cd1c16060c1408dff057e1954965819108790d0615185bd119a023a12dc50907764b8a12bc0490682017412b42338b4e13dc22f8126845b044c3044129a34a08cc094421781061204993924a81c71d042a440a3a3c2119447540078d36001a00ac45d0266010426385972bc6406c881801501e5001e04e8007090e5924238848b000e121c05180e3042e02ec1a1858b21be114c173822d04b637a4a7a8fba84b72f24043817f1aa9085e23880070146085c00380a300e6122c243861b06aa356412d845306ce37a46778fd31faa16bc7e34367890e0d9c708903729ea05fc4738ffc86cf0d9c0e484811c1e40640be926e842f186c24383df29ee23c4229821729ea41ec3c3942f1ff911c600384710145122e48c8006811b05fc028847d01060724285933d0a5e0232238c61b090e1154471436786ce4862217c58b093d0fce0bf864686cf218483d8ae70c26244a0fccf9d222240da003d64b000e028c04d806f120a0d9c33283bd072e07e41f9845b1bd10fce0bf845b0b76380c32085830efd0e5e22d8e0e86cf1a0c00341f9891609b2003c0a3072e242c243809b00de189c22a83bd03f20d9c8a680070c261f447ea8ae71fa50ef622d8e12800f453400383bd0fa907e6a1781f8800f0724240836725c217f43098e0f000e380a1dec84b07790d9e8a687d10faa41ec430884b077a0d9c7eb90c31bd10ef681f90c31c210e5e051809b12090a5e0bf8296871b406481e90370c3a3f4a1b3c2c91226383a199c161096a4a6a051d64d014502c622990b4804702e4024819506664ffc5f9802309da1262051c0b101460bce2c5848b27c107060e0827f0d2d0b9e349861b0d2a1c1c1c6420d88aa1a7a0f2c5b704ea15e2058c0e3247a02c20dac04d08ae22bc9d940b18146038c0da83970d360794173869b0b1600c4026820d1d2a3a74731845b08fa1d5c324819320da211c0898e7f016218d4221420d8d3610bc10682f2860b0b3418242f39cba3a4474c80f981f2449a0f2c0a30d360e5c0da81e505cf39cc2178e6c83cb038c04e858b0d360ef405c80bb03ca3a543248193022639fc7ca82f283cb038c04e858b0d360ef4245851d03ca02e4238836703260fcc1738e790b1a12642738f9486cf3a4474c85bb06cd11c634d842f8eae57320dac0a309160e5c2c5869b0d06368c6cb85bb085e126422981b51b3910be6cf8da31b4e160c347871f17222e7436c910c872f0f6405143678b061a3c38f8b91173a1b641b340a381460c467fa859706210e36243861b0d26525c30792c68623037c1aa41bba146203429840a3814648f407140a3814606eca1781931cd106ee05181bb08b60b243f087cb0fbe212402690c3216a1dca0ddc1930ef5059e8618e9c8147038c91e831101c624646d08d97072e366c0b38d9f1b4206042bf850b0392121c30d80a3100e211c43a85e7254e369c38d8d590376114c1c641679b2e072424084870c3623946ca850f02ce18042f3878d1b4d0e5e6cb8da117a2121c30d8693292e0e5c6ca850f085e367c0b4857f0902121c349861b01060b0c29d87df1106244a217c59707990e5e5e884870c360e5c16e851f0b690e3695d8d988623038c91e84870622038c041809b0d36242c6d18da11b2e367c24081c90afe142c1c6887523ea366c46b81f31b2a05a489392a71b4e1c6c2d1842f15421ebc317874f10cd0e36240886118fe1594309874f24a90d4657387b68623038c91e8310869311546ec43118d3653746d18da11b3a1a0401e862a842f1f4442385c922e5038ea28838d090e59241a88311042e038c1c684711ec63cdc0bf845b29ea4c941a48f4488e30d44188821701c60e3424386930c3611c422b92f90fa2191c8b983550dae0a74348447189023d643018f3286a30c4410b808701c60e3430d8693090e525c47294f70b2e114c40281b3013a53d447f92cb258d085e1c684872c92038c1c682170be2393a10bc48111e6038c188838d0c361a4c24385f11c8a393416481c90afe142c3f087e310ae22142b2874f0cf6174c0788e4a82af0afc29040e38622055c1c6848701c659241a882171faa21ec7e9421786a20134243869322aa05dc5f189150fae40dc10b8d59217212ec2bd9043075e14fc161809886a3) (ReplayFast.packedGroup 6 0x11c402684bf090200ac00f81150a4a001c06b84e108ae06d466e8611280e04bc0b0931d0a46079447041b588ae012402684810056007c04d80b906321ccc3238161036a06fc86c8d871a0a055a270c457009a1204015801f01ae53d47e18d1f025e1694a0381892a9a3fda25fc471000e01342708115000e3ebc05c84bf02fe06247f38099025e15a225fc471000e12fa08ac471000e0452270d2eb201d0456015804d022a035c6bc904102bf00ac9c487d50f961f4483d803308fa057c07290fb211d12fe323904088e3001c0198dcf1c4611c46f89111097e3784a758e1c88e300cc6e780371c4604bc2d284e129d6062c70e850b2a9a13dc23886e51c5513860198dcf006e388c04d8de1105e03bc70e44bf806e120400f80511c2909ae9fa826b0fa1106635095b2823f1f2cad340e78b061812063c581083100ce07380c70066026c08f80cb167a039c0638033000e032c08f845929ea191c12a8fc303063f8415f8fcf0b2e1a8453841318b2e1a841e640cb800e3f62019c11f02624ac442a88490066116442e87cf265211640654131818e039c08f809d026233c47e9859709961a841e68fc7097e1f7c266c7d31a2112fe07380c7023e04c47e984cb013a120c89882cd097d132e8f58fd6897f165c67886a129ce4b6c1e690e90b6e08ac7e381231f7504c607380c7023e51143e8848320f644c416694450faa212c3e88853256204c4258c6a10917539c31081f9855a138c3c24131a1863f5a08fc0e7018e04c408f86651bd1047e063813101ce37a435080e717da2fac061848b1bd6165c1e6811f03f21f7c3e9943e83f3039c2458deb0b2e2fac3508bed079a379c84282cd21d24b6ca7381f91bc9122e07380510066020ca2287d10faa41ec83c9085059a43a496d94e70c42379411585b70916048c3088f931bcd12ae928806e87fb43dc279854e871b1d547eb427d8c2a0d42098c0c701ce026c00381311fb2115412a873329ba3f82098c131018e039c13e838d29ce3f5a1c6caab06563eea13ec45d000e031c073827d051243242eb8a251476478c2fc86a1148909f622e809b00fa09f41c68a8484fb13e41c684a08263001c13e85b7018e039c04d813123823f84a6e838d8d423fca098c27d0cca1a84a6e8279000e09f42db80c701ce47047f1952102610de622e859720de172c02182891c120a9c84384070d0a1acc258427d8b6e031c0738cf119da001c22e8fd923823f4c13c94dd1fb61a847eb85cb019e010c14483791f8d09e622e8a2284d7218483d848304d507e62db827c82ef1854152909c822312fc8e140e990fa46ec38d91231d1d031e08891550fa2214c003809b018e01448b18be310221154231873329ba388a063c11122aa1f543e587d90aee001c0bb95a7018e051470a80e911b6384c2dd8d0b09964a6a074c09b0222031c8aa87d50f96569c0738145013a030c22980e900dd031e8aa87d50f96569c0fc80c7013a1f4483c907b000e05dc0198d512082120c708845d23b60a240218af72a5254e402590ab26623e7c0df8ac283f3031c8aa87d120f6001c0bb855905922f8c9eb804b059a476c70a84e121d248aca148e130c26380c2dd86891151043636c83f8818f044404d8597018e1174a6e8a2329461a847f985cb000e05dc0fc810d207e410413c8ffc83f3400c8238aab209104362c080db22de28c2063c1110b2e031c35081f9071a114c46d849908da4af48aa87d9102a116c6fb8e111c0604345f1438da2aa1f543e58177018a4c942df8df683f3031c350811103f212ac23141f980a22f8c8b180071bf634e471140c7813601bc7f984530222165c8aa87d90aee05dc1de85bb018e4a6c24285112b6612d416e86870a9e184ca7740c7a2aa1f543f787cb0fa241ec0bb8033010607e402681170592019c7fe8d370b820a8c06341f9a2aa1f642bb80071bee385415195f28223026c0888ff3022207e48e0838d0b7616fc7ff438d8222026c037845303f212ec8e085b7071a45543ea87cb02ee00cc1cb804d022e019c3ce8a5c872f2404709438da1120a249a8807d06422a520fcc111013601bc22981f9013a35242c5838d1ff60a9c1cb8e0f051241bc1fe84b0872f018c1cb438d800e40ec0888aab207107e608891550fae42e43e8907b000e026c037845303f20b249f58be32072383c02590891ff62aac81d41f9a07e23f481b4111822245543e88853176607e48aa87d50f960e34afa91c0871b40dc2c584850d4212643418453018a383a0fcd1550fae42e440587d120f6039c2ac81c905924fac9eb93b3059a07e446e853314460e32088d1550fae42e43e8907b000e04440e493eb11b1044600380c3022257d43e641118c42001c0198111033a458c99981451bc1044631082cf033a3e8c088903a848b50fc99887d1037e41ec92f83c6821b002c14f85bf0489031e00787d510961f6440a80c7021909ae2bf850b03922b9c13593d687371aa41cd44b3a0163fec5b29004891702cc64b925d0f710d5622b846281cf039c1aa809b07be2d1a183c0b71f6507566bd848503a90bae30a868916c9086e24384b281cf039c229809b00dd039e22983550b4a122c24192c505d60b3410d94f50d4242b423682ad0caa039c18387ab1ff5086e245835508a6120c17582cd0b4a001c02686a1032e58343e4916704ea)) (q (ReplayFast.packedGroup 6 0x2d432e8033029e539c1568785028215b488e8f3d0e023cca0a0c115016a120c0438a7d0281053e07180b929d61a8404e8115005602d424180870c42539c25882ad0f0a22ac2db82cd05aa44c43ef87d310920224224823b02c230d425a845325de4d3488b85a3067902fe0718115016a120c01980bf1e6e53ac7ee814f013206240a0414f8066235c79b40bf81c6053c08a802b009a02d4241803301360f8405f83710489053e08a80b5090602640be8141a87e1f4483d814f2261038e0a081150056013405a84830066020c07186a103ca18440af809919a205f4a1f926f29ce0ab421e81f70fa2071c0e285b71f1208ac94d829f20e61ed413b827b062d0796350807300560134241803303fa16941ef90ad08a6073c3e487df10aa01ac0348811198a43ea0e7c7d3109211948b9415f80560134043861101921e1c970926f0fbe0a740b0881f0dc62124952859708e6057a071c09d0282045401580b5090600cc35082c301c6334c79383472bfe3e9c1ff87d120f644c41668621057a1e1411f92db11564d3414140e385861a8408a802b01c60f7c20d832d08a60b342aa40e38d42050408a80b50906184406487870e3a49bc3ef87d31092079407181ce83cb1a840f285970c6d07960b082c30d4202740a081150056332c31094e7057a1e1445581e4829f0b3425840238ad6053c2358022835f1a84374415f8caa16dc224823b096a114c9ba41418282045402680b502be532c28787df0fca1f4c4249173287e0d6c88f829d02e2184c05e86a10caa16dc22d823a82bf050408a80b5013205c40af87d10faa41ec42987cb0dfe06bc08a802b009a02d4241803301361b545a383df08a601ac03495371a9e43ea0d7c115016a05040af87d120f61bfc02681af25d63efa0d7c115016a05040af87d120f6120c89882cd21d207420afc4a50131050608a802b009a02d4241803302821f443ea907b0f9644c4a65913f0dfe0b340df815f1e6e0aa42d2842d060608b4113415f835e045405a81410fa241ec37f94cb2bfe33e467b8fdd02be3f520d7c597022a02d40a087d120f61bfc04e848322620b34a6580330446328479b84d3046a18a410f4141822a02d424181410b2e08cc21681a9035d08ce11981410b2e045405a803304c2027479b8c8b2996143c3f282d11e5e50fc1ad81611e724b2c1ed42d180662abc4098f3884c31e3c08a42338282165c111c6cd0e8207462748114828304540159389016a07444e49173287e0a74aff8fdd2bfe33d40b0809d028200ac02694cb223e1f7c30986151092274415e94e711561a843c281e58b6e4d34a5d8c5c83a3045401593890282073e08a80b5090600cca1f891f02c2169421681af88b61df20d1c50b1b0104560e781d1006e045405a81af04d6068c70741af835e04546f441af822a06bc7098bfd17f6074409785a5013618840f286a101de539c156954d0c0e22ac19a8c6103ee445c0c5823283cb2ff45fd90e9025e1694350954d05a6065c1fb843c83a304540198dc6835f04540198dc7035e073e08a8e10835f02d404d8115035e073c0778de8839f06bc30a8483006e020c04d80b71bd6492c41787db0c2250fc05f8f86835f00dc04d81fd222209ac0d18ddb017e0fb470282a523ed068e88894eb1bb104563328051016a34c408a415b9bd637cc25e8de6822b02d4350805109060284166848a816b11c400380b5022a056c82681a3035e073c0c58f57204e35ac2fe829d054a0a7c13390510dd640220e7c4811f564c740e6926e835f57fc0d1c48101363f840e4911124de13847d5415b88e2001c05a8115013603bc2388007016a0454a75815b0d5e3f9a0adc59729d6026c0ad81af0e064a940d181f3039e208c3088fb70b0227920e7c1a30d9a1d0488891eb1fd5068e366873f098e06bc9fe812f261e52a4a5283ce82b7120404d815b039a4444937817101de3f3a0adc15b0902165ca7584c71f323ecc0e882a5037e208c45d8f53025e068ca9582cd045e088c9fe86d30535056e240859729d6073c7cc815b03a353ac04d926f02fa03bc30841cf8902131c0e691110bfa49bc14e816102e2155c62e812f1f9d06d63a086cc82b706fc41181a31b0d04560198f6d1ece06d40198597196232b40e78f2b022a06fc0e4815b1e763d540c880b7053e3dc459f8f48822b145c0198597116a44fc3ef81152c19073e01988b5039a44449378f3b02e202dc7aa88131ee106d60198597005601348b985fd25c21f540e68f3b10963caca0084b50886045622b8f5e816b11c4003802b009a00cc05a88b51eda007c79d8115016e3dc208ac033009a22d4015801f1e76169465780d707be114ca03816103121df42168f54816b11c4003802b009a045425f8481003e06d405a83070c2102d62388007022a12fc0da8319016a04bc2d281e5287e062405b954d017902d602684810056007c29280d70066020c7f58d031f86138c96e82a30fa21f5425b84b90bfa22ec57381d1039e186430b886310be206405a826105a10c662388007097e06d402684810056007c29283191fd64d84271c09b287e138605f831a863315ac0f2943f03122caa0f2c18b0fa241ec7ab936680471a8401141b588e2013425f84810056007c08a8007006606d47d1871701960794975900083cb04bc0c58569203e06247ab926e836b) (q (ReplayFast.packedGroup 6 0x49ac15681cf03e60744064865d0da2000443882191cce05a474c85d714b108663a8868d154d074600086a129ce49ac1568785038e073c7538e710db2197429288710d1a3a4c2eb81d113c6079638683950e8d0746000809b03e601dc55241cf8db2188432e85250002026c24282f7033a09942c595b30e8e0f4430789e307964e6c0e7831d10863a0a0e7d12509ca45042b941c78cba149404d81c5831e06be1e086a10f0a539c36c82ad0c4216944f18025032e101c3868747049a10b41ea8225296a08a20c7c3c1055a188445586a10f0a539c36c926b1f1e099c21b87b10b520b54376812713c61b1c11341778a1618540bb412b8b76342a004c50d0c2a120c11e835b0012200c0954177a71e51720bac7e527ad057e22b8444828f23141d740fd817206543c883ea81af0a84b07401f8b1e001c09c801f01ad036695c884d21721fc44239079007612ec1a280d8803f067c07e801f1102373c6e38d391079007eaa08453090a4ae442788470aee214c00f83c123221fac5d98df71c26231c70b401f803e550422984850782057a07ec01f2a82114c24280fd028e23e40afc4bb14c646443f58149017a3e6456e8f9b0a1a05bc3b4414989760d140c38fb307663e320a3d54108a658ac343819f14c60f048c88f551ee256ec7a440fd803e5504229962b01fa2f74343819f01fe4ae44238853119e0d1453180bc81ff3d74306849081fb120c041861501fa14349af882c81fb007c0cf80fd218a3c8a07ec01f2a82114cb158687218a16ec53187131f21035e0a384850b1e001c2ac800101060f040af80d71d2e3aa423e8457218616ec423907910a6348c07884cf0baa5184732850d104e186407e8e8d2bfe10b49428e5281fb143439281750432134407f80fd0291057e1e08147009a1214000848302be3a5469c92b1077639fc42a8e5121b657fc731838f0c26382491582f7250d057e0a390c50c2a120c04e80310002020c861845b0b76213c4238fa50aee209c14e8d0b20be14343928e991cba3a140c78266828f04e400380010106369424183c11b463674065c4551766023663b885480e704ec8b4401f831a51a420e40018002007c57e8072800305dc000801f00e600cea6791fa8003007c00084e90cca383a000c4e9019605dc30a801f013600cc0468001069201ba046c177016e032c0bb861502be00ce0bb8033028e032a019c177016e032c00f80730066026c6f48dc700de4b340bf8e03011a10fc1cb41778136007c03784550779057e241945b0c21032e003809b003e01cc0658177013a06bc05d858b02be01346ae92eb08b62d1c800873300920afc1298535038a41240e3903b098e0f2496a8e8e838f116c015804d28f205fc2c187d5264a4d8c3e592530bd22e5a0e2cd5d0ada40ec0bf93250b6e0fa20d7c0331ebe05de0af81770c5a026c59e417782be007c039803306aa06bc0bb8f66835f032c0af802b2666007c0398355009a07f405d81771ada41446b58fab033a4c1c9758647099240245f9831a82ef032c1f9815f8196007c03984850b1600dc0af83b90832114c70a933308c6378470e851d2aa251e20afc01f0283296c70a40cb8196007c03984851be2162c072d0ad016e389a065c01f00e6121404d858b215a2d1a051c17f06810236152943502ed006611782a71172010c00c8667055d007e00380330136117409c8279003e53742cb80e323f61a84046873308aa00cc7998f6101b63d6a046cff31ebd007e0a0815f0272001c019808d116a3cec2a68f5f006e0394a1f8051003e3cac3e891a71ed902361f7828d08ba44a402c81332516595c0a0815f04f204e4003808d1aba032c8249001006e16fc0bf93f50fb21f5c2bb90b91012028c822408d81363fcc1f7828d08ba44a402c81332516595c0a0815f0272001c3508683094215ec0d78fc3011a403a0d7c007035e341440441af806a27d49fa414182be09e422e80070066026c7b380412cae04cc1f7900924ca432481d85bf1fe611540a086a1220617aa0afc03302be06bc22e8f591a92595c099912907de3fec9458059051a2aac4049038835f057c0038033013609e422e81af1ed23fcc22a868d0d42289a0d7c5d708ba0fbc86484551449057e0a2803302be06bc0e294790fa2214c0198bb31eb50716019815f035e1174894804b02664a2cb2b817f090651e43e8907b10a6028416681c510223ff20e2c0371a720d0496d903e835f04e422e8f372cae44a47df804b1a723f520afc1c7027200cc0af8f33027209e40e38fdb08ba199cb2b912900b23eec67888bf011621b47e382bd1fad057e028803302be071c13c81391e7a595c69c8fc482bf06bc0af81c5038f00dc13541c582721174019809b08063fcc14482bf06b9057e2be868d0bae09e400383ef2192057a0d7c57d0d1a175c13c80072a42057e3a88a451466292424a86ee829f114c2f7414181da0ccc0794115898a0dba071c3ef08ba165c26395e309422cd4916854e80e701cc0e840bf9e8a3e5c7ad40b581ba4262039c0e300e60454015804d016a120c01986a1017e07f42d283df215a114c0e787c90fbe2154459806b00d220440c58c9921f502fe0718115016a120c01980bf02820b240e487df24de1f4c424815f029e05f41d485970a2e40cc22b8f4c82bf06bc071414181c606bc05f86a1013a) (ReplayFast.packedGroup 6 0x545c8fe82790b820a740c341eb8042003c00380cb03ca07ac10c8a2303ed0866007817b0042464400380cb03ca388c6ff850b0afe19620fbc1f702f64644a8b9473053a45bc22a9041209223dc82241f7897600ec0bd8d451c46416ca39872920ad07ae229845d1a8a388a0f2c525028a48f457e91b72946373cafe8e271c56114c0bd803b0e51076e00794a308a6489a0e8c5bd0789061e0b088f71ee904869d78e228197003c9cb8021232248f4003831e804b09a4012856e81430af4310878511620a62046d50f06720dd418640258a361c3c16e401f88aa0234408400f80420124050801f033e0094090800f0196061c81f8f5d08b624442fb8fa0830f0134010819f0776464469c8f468197003c012801f0c2a020c065812b21861c9442393770131003e0108a63004a0484010819f003e001c22d800f01323d5448885f71f31003e22d8031000e00848c8916f088a211c83c85cb033e007c0a48f711eda3d241508241001e0aac2f68097031a3caa0a4d191030e05240c689da804b008447c81d10a1600840cf8007004a373c70a8e2714c6382c0c387250b9d00960e88021033e00940ed805103ca0eec6e641e58bae014428584810042020c30a86890fce565c229889d0cd21d44531961b00ad076e0108a631c0500960e884810042067c04180251c2605dc6e340258a1600840cf87551b9a185401241d18042067c00f80071c22372c3aa8e22824323e401040cb94c60082050c0cb014218542418021247a46440908453080612bc30882b50eaa0ac2090c021232248f4050862d0196288ca5181d10042464491e86150c5a478c09040a1819600840ed838d0141076e065802103b648f48c8931f15fa0b142018fbb02c23f542df850b0a821b3c10441db83b6032c010923d2322100c02683ba83b7032c0248021247a37043aa8de882432b9c448884720be04820e8cfbf1fca3fa479b86150e3e1a2c35b4121999a3cf2065c0070042032c8c88fc28197001c02481931be1028691e8f3880934ebc010c001009204e40108e6d03a200040038049004216ec13c8e970d121854241809d08ba020c61b8e990e3e09f40e3853d1d263974725812101410086010847d03a2020c065402183a2012409c845d000e14940008e750b7611540108ea50b1609e43418ead0b061c7c486402180920004010800708aa04e473a8d451ca6010409981c90ab207442dd8c49188e117404d82792cae3ab41f7928b0b963a043478351050a0a3454d95bb0c260d3c0f98f931d190746000802100923a5402880071d520eec69c8e512cae39fa050c1eb117d01260ed804903ca185424181d1009a000404190c30b76116c0c9812b108e15e438f872520f64ddc13a8ea70132028473e86a30609076e0ed884703a2430c02441db803e07440f2848320f644fc0df804d01420b34429804900024ac40ed812b078e1c9474241e58002001c0f2847d1d2d0796000800700920744861884720f6079473a82c91d4a162c242907908b61094732851d29123a5a0f2c007000201240e881931d02430c423801f1d4a2b9c92381e4825704ac86790c283cb00040108007090201240e890c3108e213485c885320f616940268525014a06fc0e68e6503ca3ab41f3871f0afa1a3c9d08749165a05845ce82fb044907960df850b144610dca9a8e9702c2062c3218e530abe098a0edc0011cba002473641d18002001c6d280490b76076c10c81d083b7076c00081e50b16012401080071b4a015435181f7025608664488853176636720fbc50d1b2a16ec29287250a5214b42938d9b170e29dc5c881950dbd076e0008049000e369430a81da83cb012400080071b4a18546d0850b03b700946ce41d19b4a417c6d34049804200046d1800100423a54018804d000200840038ea9013642641dd8779006201340008021000e3aa44088f972132215473f8275109208bc15380492442057a0e3c50d271e449a0bac69d01ef188415b955e80431494000809b0042001c07b81c51ce903de0008007004203dc6d2845b1892311c35092270326394c74082bf02ea3a942c595b301763a5c0e386550cb64c1430f86dd09921cc413481cf89ce27620e3c485006216dc0ed875902bd05d601882c9042e1f7c3098d2c81ef000401080071d2e04e473a81451d4a117462484551a8a394c099912907de4a2c02c828d10110096241808327622eca010c6a129ce0ab43c286d900421cdc012843d25fe07da012c001004209e4a5380f70c420674350878529ce1b642db82ad09060094166817508a6071c0e480a50fbe1f8442488572a6e43046ce41c78002529c2418da11d26549c9584175944600820aec4d9113d03de35087850042071ca7386d9055a188400082791b2e39b407b82cd004903de07b92b08043071c35087850e360ab431094e70db249ac241800103a2142c0e7823f05320b34010823503ca05746168e772c3a1d442be8e6d037e1594aa98b7282bb008428584830afe07240ae8175034505760008083189a2f5c74c815d16e6058410041e58a16120c00080c903ca05d40d18e6702d2112c6b4417582ea22220f2c0011cee18442be864e839f074432e82ad0d42539c9358785038e073c36886d90a4a000404d81e5019207cc11182191ced088e350878529ce1b64292870d0e8e0f540f2809b038e))))) (q (q (q (ReplayFast.packedGroup 6 0x5747368e931b3a392c01788fa82bb1a84a6e8007001e00047cb8da110e20ab43c686d1061e369a03bc09d0d4253742cb8007001e08dc04d817908a6070403b81a707820cec0ae4077801e08dc3508597013a05e40e0845329ba026c03b83c10676076c0008e931b3a397474281d31c95076e00095371f2e21546cd879f1b2a364c6d087fd29a5070696885f50799069e0008da51d2e399473a802f038101de0bc845300021a84a6e8597001e069c1678076834f365c7cb8e6c80ef0004a5380070f1a08dc3738483000201dc04f87e10f9642d40f5417980021a84a6e8597000e003c1ef8419093211ac23692bd034e131c0d9815d0aa646d488e81eb03ca076c7cb817883cb00047388e450c22074c73541a78d42165c24c846d257a11ac1ef94dd0832001c007921f27be05840f281a683d7026c0f980011b2e36846d380771515079600081db1b2e367403b85d7122d076e0008f971cda3a4c74286f71d31069e0008da51d4a39d474686f71d5905760008e8d1b4a394c73281d31d4901862cd84d2801f003c8c880608287050c13240618002018400380091d3a3a5475484830b2e175c5d9885b114a05746d1845d028a09e4a6e8ea31d561a1c8378751248a19ba0aec00100c2001c75480091d3a3a545d9885d0fca165c6208c4302ba3a8c2428511045e0a9c43e91bb05ba448c9fe8e8f210a0b3414986c72a8655f49cd840b0f2a1e6440d415d800201840038ea900123a7474a8bb310ba1f9442d88a50906165c1648e7302ba3aac21b91a908da49145b981bf039a08940c88e6282bb175c34687510a96491c33740618d4200240008061251230ec15f815d1b3e0a2413791da82bb001c00480011d3e120c7488ae1256104fe35f86ab0b862a02030c0610002026c35094dd17aa009a030c0070002018404d80631892032e3508027857e188411784c30f0a22ac40e872b008e009a030c063000e0b3c63c92b3045e0acc310800101361a84a73878d0f0a22ac2e8846f0e56011c50580278b860acc947822f027e448c307802702ba0182007c0090002003c0658e7f059e39ea065c00f090a002457e9007000e162c0a291d10a2237f47a380491f823ffc22b879a809314442c584852a8258ac0d38589064e137c27887270ae1003e0048001001e39fc73e8e7b000e3a040248e690d4253746cc8e79148e0b22024c0010272366402680071d02002473d85970d4242b41ef846d08a639e491a885d0fca01245b982cd03f2539a024c009000239ec0df81cd1cb20644a0084f10441003e91e8009000e003c8098f47200e4034a368add1ffe01247e080cb1bfa545413c8f8b202a16043af40cb8076115c1da40498012482c803400f800e002404d800f084607147de400f801e4c7ca398009009237ec8028ffd0336115c9c18f88809307f4007931f02c2425401486a1058a51cc0038009013607240108dff1bf2165c3dd819b215a181c700874b03e60e84406858103c9008602683b5022e114cad49348801f4c7c0b086a1058a51cc91e80091922323c7a28f431b86165c3dd83cd27e63d2c56e86f71e5d00260418021001e032c241923d2322012400481db1e8e51cc57e82c5263e1a846e18f4502c20b24285857f0401076e00480490042032c241800f01064e5c0ed93af02f646446fd8dfd0a1615fc16286a115d5076e8c8814515fa37f2004c0490042464491e80cb001e07f42928009028a46dc0bb81db0b760e420edc0cb004248f48c88049001205140ed81779b8643147a04009819618540248021232248f4007808300123d1410b937703d621d48fa8adc801300240078633009200848c880cb0906020c0f5817715b907ae007857f009200848c8923d29fa0ad446140098b7600848c8804900122b740079091275e00a46fd84bb244e051c2298a232021002602480212322032c00782b500123e22024c1eb004248f4065800f03ee01242c581452946563422986870432489c07f42198786384a024c1f7009207ac010923d01963dac01c84bb0b7e11244238853176640fa0fbc1f70092008491e80cb001e16f410c82231ede1c7c09593af1b95088e0bd877109761f140c38099056a3ec210cc1452946114c10c8021247a22040658483010631dc69c87c9216a371a10cd4a308a605140fb80cb0906003c041817b007231dc25d922710aa1ca45d98e1683ef07ac010919101961a8c2e585bb106101260078049059255943ef4049801e07240f58021247a032c241808300924ebc2858dcd0c2a170401e882b104e220c42381a3088a37442298a228093003c2bf850b02f60124511845325d101260fb800f02f615fc28581eb00921e9c71441f7801e072406584830346220c43b93ea83d7008491e80cb0906001c041947315fa0b1498f86a102c207ac30386570cb615ec2d18613256a54840fb850b04322bac6e3830f1ba1086610b800e83ef003c01082c503d648f43508bcb24ee114c8c88afd019607dc91380be83d700843509095002e4c7c1628afd232248f40658483000e003c29294e710e24b6c310829918c20b3420f86c707aa445c2d18a2308a607ac0fb864d017d07de0108afd28e6032c1e18e1083d7032c007857f039207965508aa30cbe2a7a069c11701a5061e3d993a4819700848c8923d001e001c06581e503d6373c7b684751e92) (ReplayFast.packedGroup 6 0x36e27f8505098a27bc89282290a8e089a058c00f218621443e7845b005a0134003800104fe1b2c03696211d1901de02280b100f601dc3a8800f0d161854240800101b602346ce40db80f601dc0628481001e000404182eb02561fdc39081a91d0903160078001218a39b203bc0011b4e00b403b40b1808a01ec00080b11b4e0b2408f87e08163165c06d407ba9ba1a1c2cb845d0272199c00780070c5a000403d8e751d5a3a5c2c085bb08aa0de45b3407b8076120400780010c2a01dc3a8807b1cda02362eb87dd0cd101ee01d80db00ef003c0008e9900a220442dd845527750116240800f000e000404d8045020602c46118e53011a07f403b8e55082a16043d4807a80ef02c400082791b2601dc725407b80f63922058d1910206043406280fb016204e41e18f3281630314a3680b103263712086c1030ab2003c00381c9021a04440bb8f48822315640228103039204340fe800f0c5a026c2e085970b9628c44f3820b160623044e5410d83fa026ca8a81f3001e18b43b741038012000408140458012000402281039c9a46447a1810303263722081c00900024ebc7264045808a04340008597000e394c2ac809b011a04440fe81c900ee364c13c845d29ba395426083011516040c03e4077811a0724007800100ee4f1c2e08e4682230004725410da3220114007800702223d2408681768223003c022862d0b8251b407d86150b960434440911f0556025c4fd819b05423c82086d51705fe537207dd46d001e1704003862d1eaa0a842e587be80ef044407d40458002011403b810d1b260446026800f0002001c729861518460024726809b011a07f488f807b80f6390a086c077000200247268597121209e422e8e551c96160422a8b4a80ef01142ac809b14c60ad40f980c913c101160038001008a39247aa919115ba0f0c7a640458002011403b8e4701f7000400780071ca6392c862845501f6364a046c001001e001c72989091b2643147254077808a01dc04680c5801e001c8c88f2f1e9247fc0bb408d808a07240fe80770ab2003c003809b23223d244f081f32a2a05da03bc00923223d0a022c00f000e002403b80451e6a3d9c09c8dc91ef23d62022c08d001e0a8411b85590c5a026c02280b123fe54542e081f30192172c54c40b1801e0a8404f8fcd1b8d027e150802f14dd02360078007000224247298d931ef2392a03bc00f054200040228077011a364c16487e110ae00049588e4a811b00040048e4d0b2e08dc007862d04f239542e585bd0b022d3203bc00f05420aac4fb4045846e003c003862d0002394c2e085cb05562bfa007c045018a01dc00782370d820ae43109097012e2ac414c819b08764a1a022c0c500ee51cc0468045018a01dc0078237001222f46f5408d808a001c004815d1c3a120c0628afd1c32383c0e480511a66027a022c007011a043416487e10f96003c02680b102f202340868045018a01dc0048111001e00bc0628077263e1a840b0802082f348f403b41118ab20b143508a230e963da40888f58821b0114062800f00122bf47cb9036808b002404680c500ee425484b804515623d9c166903b0aea569a046c0c500ee003c11b808d117a03fe00480071fc102360628077001e08dc00488bd0c420ae432e8237247a4c7c35094e721362bf479a878518c2174455882991fba3f4c20f83d5283e175c7e4808d222e0c8c2d18b37152e15845a140c580ee48f40078009000e03140a2858b2b1a528c8db868708a60434024946d06d6066c07f8feb07723dc49c18fb281ff003c0628145043201dc004800f000e03140a2858b2b1a1a1c08691b728da0dac0cd80492946114c91e80ff0c1a0fea086d0511c36183481c40c5800e01dc91e8009018a04e408690511eca412c70d820710aa1ff4155809702c20634a698fa8821b01dc90580c5800e01dc91e810d20ae3f947b5903f1766115442e93af0f9e0314710410d80ee48f40078009021a3f7c7b281c90072057470d83b50592114c3ef87e314461ff44059053273a1e8c7d482b50179043603b923d001e0434229845d02f201440d38d390771069e03b923d021a114c22e81790b2e51b4003800f046e00bc0d38feb23c62ecc30688550d0e1a3442482ab093e3fb4223809708da12d40cd85150629069e007802f01360ed43bc8d4a82f3003c7eb8f5d1c2600f41da410d8b2e001c511810d1fae411406d9046821b01dc2cb84a10d0e288c00782370b9651b4003923d021a057422a85bf16ce16047f5860d1bdd05769d78076821b02f411b905d1ee6183422a85bf0646097c714407780ee000474a80770002001c75480091d3a003c11b810d1f2e368a086c597028a117409c82791d4639cc2e595051d5611542c08b6680ef001c004800100ee3a7c3508afd1d3605746cf845d04f249dc75082ad255a2f2ca90810c82bb01dc00480011d22001c74f8f97001d04463a88457145901de00386a1001e00042cb94dd00ee53ac28b81111b4a3a5c729802f02ba39d40bc848511b6114c3cd41798002001c6d28e75022e3a9422c930882bb311c28b8597046e0f7c0ae90ac822301dc28b8597001e08dc08883df215a02740aed401032211b4278845f2a2208a421994e7055a22ac2fa8360822301dc28b8597013a0574242819d022216620aec07729d61a84a6e800f0002)) (q (ReplayFast.packedGroup 6 0x14c52d84d52322367a008c0111c36168c70f868b0b1638643a88e0f08f601ea008c0011b6a0044010c01d14d1004600090931b69003e000937b1e11002632e85590b02077a003c6ed0d4900060038001001200840078011096a131c2cb946d23222ba404c804d00a204040178dcb1bba00e46fd405185560002008c001275e00242cb800100125364008846b0012000491e946d2322126c2298051241600be007862d0b96001c01085bb0132026c0f9802f00ce54f44f38a310406272a028c0070042302402840118002002400380110042003c31685512862153c0d681b10e3602648c885bb0b960cfc01780671bf63844344820c80cf001c0088021141202fc9c6870a80a3001c0088021001e37ec60280531c2100be00380110042003c6f690c51fa9001e0048001000e026c2c28511090a0514024946d23222ba4ac691b723f6009426d84df1d1e0c4c84d82ab005e550c5ef81f1081a1e0201cc3230072135c9da404da75e0002017d0672a8a0a4a012c02505b900060108001005e3a4c0288021000200bc61e80110012003c3168d39218a39f46d08379065500be0048011001e00040a294a7005e011622a92350ff22152017c001001e002404e85970a2212148b880111b3a03a409540118012001c00080111d2e0004007800700423a940a28da521864d4c423401180120084007800700224104a369191247a02648078f6d08aa1b2c0904011801247440038145013a0044018803b1b9d0046007800723f6114c2dd8511090a0b7430985852b1a1a1c8db814300420754222884f0aee18ec38d81151d1d00260108007001200040088e9f209a46440a2900903263872008c011001200040178d9f00120004058800e805f002400080211d36162c007861508ba1a0c83786871d2201442eb84551f9a34e45e2829d205e39ea008c0210012011400893af1c3100460088145005d0116008802100c601140178098808b01140088021001e00240269191247a40147b182a1022e12b2026c01100c600ba022c011004200240228139028a3f72022d1910042003c004802f1c3240147bc9036805f48f48c88009236e528c22980450f2e002406d802f1ff5011600780091c0a37e43b58e1e805f43140074011802253f401080092322298c91e8fbd1fba37aca518f3508a603ea008d4fd056a003c00480111bb643147ce4011802246440108009200a37e491e802f1e850046010800f0012004470c8bff1802031ca5140118dfe1f7c3f087cb01220042017d59527050046424802f009a003c04190b708a6011408b801100cd0116010800929463d8a008c071005e02cc0b180110472043a010c077008a00842ac800f000e0024000809b011a3a7c07787771ce902360078045009a185488f808d001e01dc022862d001200040628e6f059202943ef40c5801e011401094eb0eee1842046c08d004204bc007861500ee01142ac80090002026c07795ff1cbe3a1c0c58689025616ec22d84f722da1c841df8660811b003c30a8841008b011403bd23d00410116240800f000e002400080451d3e367c13c8ea10d121d4403d8e90808b00840078007000253ac0228da51b2a1854a53911e808b038c010c02100ee1564007862d013601148c88ae903e603243b740458042482c03b4021804201dc022800f000e00248c8808d018a288c22980fb201243147fd40fb801e002407d8a6301fe3de47e940fb805a003c003800901b61b2c81340db801e00247bc8689102e4062062c045011a01dc01085592322003c003862d0012031480488650c2a12ca062c00f000e002413f85bd01b603fc82a8a630d1e031481340db801e16f413f8f790d12003c0048fd3207a298c80c80c58e420d4a046c077275e01dc8c880c50902003c00380091c3a387c3a8868b00f6383a010c0772322023401080c5818a1a8c0078007001209e4a728e1d17fe3004063ce0f08a6014a062c00904f237e2010c08d0d4601dc022802d15ea0082046c07723220114004808d009a00b408b82c90fc21f2c0338af52692160413f900a811b011403b808d2322003c00380092012415470e94fd204e1a3c0e8408da75e01dc8c880450902003c0048e1f1bf2031c34585bd1bb60f1446a4077801e001c004800100ee3a7c0468d9f0163431474840a59092059a046c009000201dc748800100ee002400780071d3e09e475084810ea21a2c03dc615011901de022800f000201dc13c86a300f60294b0d942d08a611b40588bcf17a6367490a8053059a48ac6cc40b1801e1854ae78481001e000404187f7218a07ea052c077008a09e403d8a23001e000422980a51b3a54dc01d85bb2775029601683b5018901ee0008279001e001c6d2802d1d2e165c22c83b51cea586c86180b1108e2144740907b20f21f3c07d85a102c20644a698e6480ef01142408559001e001c000859700f601dc7568da5009a00b434785bb08b6430c1da884f108e214473a857720f641e442987cf1d2e536c66184cf01623a0406d80fb22d63a34390863b0c26505491582dd059a55c424980a5037e157c2b140fb800e000401683b51cea013408984f100da500413a8e65039a534c5b9816d059a18c474640db8ba6133c02685970ab2003c003862d01362cd406d811302760ff403684fd04ea17cc5d48b6b21ae157435c875d1705) (q (ReplayFast.packedGroup 6 0x1704006810f0f8a1dc40f582b50449003602d801f0122003415a804d02f6045c25d87c5205203544268057217246dc09b8098809b003415a923d01220ae411e400d809a48f400f8091048205ec006404d8122007c02d85c1013e48f411b862d0ee201341318897118d01360fe8767236e168c02681f30b96070a006d23d00b6007c04893af0482045c25d80d5001a01da04fc57f0b0601343b88077842e46dc13e404da47a098c8db8244801b04dc43a887920f200343f7935b044a0134120401f80ee007c91e823e803f01dc00f919101fd007e03b8091003e1f1415a816c80ef17dc00fc0910196035c03b87250a1a18b48c8809f003e0aa4391409f81224ebc06b80770e4a1854150810d013e2c32086c09101ae1f1403b40d78122032c2868615247a464411f80ff02de12ec8148769108e1c7cae981d1236e057203bd3af14c607ac8c8807715b9032e30880cb2322298c10c87c50459032e308819f0481027e0cf810f08ae0802048c09f28da464406d809104ca00bc22d805303f1027e9d7805b01960a8404f8fcd03f5027e02d809f0197016c9d782af00ef3de40bb405ba3224ebc0ed90c501d100f603e805b027a177c1fe8ba8803f03fc0cf81d48033080c22a810d039200f4b2b801f010a08ac08681c908ba064c14180cb04ce00f40d8828b02f6241c00c81bc803f04340e4845d01ae0734101847b0196099c03b819b007a4224025801e832704e40e4810d8406035c0e68077218a066a03bc10d039a121c01e80770362064c349822f056631e419286bb214614846518047049d064e08681cd0d26121c0658267007a01dc0d88193056631e419285c50626428c290838b19460f5439e85b70496170c307822b021212a455b80f5051507060b785408327186c349941b0492194a086c203021a072401892b110aa2124afa815e821b00f403b81b10071032e01e80770362043401c810d007a06c4065410d807a035c0e6859703361854344820308f6175c22a90c51f9a01ec0e4829d0e9e010c22e825312ea2da40868853104e1134284855b099e0ba40c9410d81ae07340cd8203218a072422a86890b76165c423888d088a1104902803b096a1bd48f7828a81e309c418740d7a85e00f2041c55107ba153a01ec03d039a1a6c10180830392117413c908303820aa42e5819b0d1e11545b84083807a073434d84870406043422b8083032611e4188819b216e211c4298a2129e1020e1018457009e04342c58bdd0552165201ec0d70506043401e82030106099c07881c904f20704106828b08aa05ec25d8d4503261ca42c58bdd0335083607881c908ba080c086913d2251020e101810d01060a34106819b08aa014a106c6a129ba0724078c2031f2e043206bc203021a035c0e681391f2e072206bc10d007a080c24395630d36099c361819b0b8204e40e4815f109e211c2bb8853072609b42e9820d01e21c9423080d6801b0034ad241c383862a72169c50b0afe1cba168c6fb08690b264699338857b123c16b82db10de02b400e82e0857735d4a1f42b98e4a04aa06cc45501b10ade22d92c280030004b2342b180024772157c00108d10ab600084a285570004202410b8002042a154c00129790a960008c62851b000460f428b800238b2141c0011c6109f60008ed284f700046dc4277800236ea137c0011e1509ae0008f0284d3000476f4267800238e2132c00118d9098e0008ec084c3000475e425f80023142126c0011d7109160008eba84830004757423f80023ac211ec0011d6908e60008c52846b0004782423380023bea116c0011d8d08ae0008e2e844f00047684225800236aa111c0011d9108860008c5684330004762421780023b32106c0011c69082e0008ef48407000471b420180023ada0fdc0011b6507e60008efe83ef000463341f1800236d20f5c0011b6107960008bda83bf000477241db800236ba0eac0011d65074e0008dac83a3000477141cd800238fa0e4c0011b2107060008e408363000461041ad80023b3a0d3c0011d7d066e0008e3c8327000471d419180023c4a0c5c0011dc105e60008f0c82ef0004779416d80023b5a0b3c0011db5058e0008f0082bb000476e4143800236da09dc0011e1104be0008f108243000478a411f80023b6208ac0011e0d04460008f16821f00046d4410d800238ca081c0011ddd04060008eec81ff000476a40fb80023bc2074c0011dcd036e0008ee881a7000478c40c9800236f2063c0011dd503160008bd8817f000463740b3800231f2052c00118e5026e0008c5a81230004634408d800231aa041c001183501de0008c1c80e31d4423f85811409019ea9d929523e20d8a028c01b002603b2026c02d01a500be00080110cce20e46378139005e3c2ca398e391dfe00e426a804d1dea042c8a5404d8002004441c802f1e162bf4784845d0d4249dc13c8f0f0cba0b0c9568bcb2a421cf41fc40398d421174b2b90890512010c15f801d05760a2c97e402f8002004441c82791e1e117463786670c2a1a2c01791912cae422414480431c723ae400e8af7019e1f0a017c001107209e478781391db613540178e39247a53f475c8ef50e320f12017c001006a0a8c09c8edb0b8218f444a889b10961f6c224808f1a7e12d40b081651d72346c7654011800236d400892911c36383c5ff8c0108aa) (ReplayFast.packedGroup 6 0x153a024c485044214441928049044a164c2428511064a009426782cf0a5604e405b827b04d6013c22b8833089d01262958048844b12142888325059e14ac08880b70093012400c42218a56164c24283c104de23d40bc962b0936003422987330031086680c90271ef23fc2016c02d21e2048205ad191005b3a9c10c8f6f044a389401680b50441089641c81208433048410c88391c49086691e8ea70432088682c8aed208508666be8d7f024234547128031016b410c090848905de49dc94886a120b613d405a420b8416003413b420d819209dc0a18071021d082e00b827a8407080c6ca90f10449080e1018225091249dc6ef834900fd080e1018ddb08a6082c2d184970b1637746a28dbf041a377c03f923d1b2908366ee8de31bb2089424482db05de177c4398de08417080c6ed8453044a4a446ef807f1b2a48f412c86988407114c112848917c22f942cb8dd92a0e4a4434d8ddf1bc201fc0298d95232237520f7c59f226d074e244957a839b12248d5419d85da06720e4caf327362e920e1c7510b0207062eb8b98814f1a8405341b783de4caa0d8d43b053a4534b0287d508e6212c28986528347005c0e4415b806637b40ad8df100b6074c24481a3093e1a746f987510dde37a413985d71491068e0db81d300b6122493b405b82b637c40198def0c2a37b40e98489034637ac285805b1b2e06c424e94710d0e15ec2d18df30dde1d4438f866d14aa004c3a4809507ca024a0d8c1b1036f125c0198ded02b637c40e984890b4637cc3778c808363056c6f881a31bd6016c6cb8def03a6122424f8de904e616ec7e685d7053a28ec86885ca834737bc2cb81d30912127c351815b1be200cc0e98489093e1a1c6f6847f1be61d4403d8de88067056c6f881a31b2e016c6f581d309120ca40198dee834743c40e9415b83a60bb40ad8ded033b122405681e90579056e0e984890ab20c941769157015a007402e948d28f607d202dcde903a6016c6f7815b03264cd202dc1d30912295c23d81d30912016c05580ad009606fc91a885915fa22146f681a3033a37ca02dc1d309122bf46f6819d1be6016c34687510afa28e45168497149d06760ce8def0d3a074c24495ac833b06740adcded0a16149430a808103a612240d88df30d161d442be866d003a37a4acf88752742056c8be82968363074c0d7c5a304b106760e9819b8b2209620c9c161052e1fb43ad4135826a55ba0a4d19906c104de34888df2145043622991910552172c069813923220434088827b1f2e0402086ca63033e00341198149034d034e135800d0469032e2928489090e04340e2857b019612142448487021a034c09b416f827207ea069c0d3022202dc00c819f2322298c09ec1a702061f1411940d38a1604f408a80d30272003406480190102446a09ed61b08a604f40b7806f003105be0cf800d14c6098405e8345035904f621b86a32c3604f400c818d0452117c27d92b6827b40acb0d4137821a121c2448485019604840c880d50032586c229806f021a122424280cb0242121c0c7410d891212140868487019604840c880d5003205740b182790cee050a086c4870912032c2bf818b023e07440868017003209e40e9804f0056539c2db83d302bd0436244857f023e032c0e884870316142c134800d0032020413c911b03a5035e22b92c4819715f4242848709120644065801901ab005c006812e819712142be84890b06057409c8143090e06443b385250056032c286821701aa04bc345913307ce026206ac767035d032e2448163090e06443b38525019606bc09740cb810204e488d814281871a6c185409f989a30fc61b82eb17a902366cd80bd1d1a4314742405b881e0342026d4130eca103c0564029805e387200bc0170c3600a417885f0805301340fe931f00b6005c01480c30a8606da026c0170d260eac00b86930bb2005c2438693009a0c4ca4e404d802e1a4ca4e85b700b6005c34984870052030c38d91172afe013202dc0170c361a4c01480c305964bec2f0941b21461c6c2db805b009a016c00b82cb214616dc349941b0e7a186c2f0848705ba00a404f808d074a16b433d85672b19023611087710119027e02d9191002e0b2c85186930c361784243823080b7005c34982cb28361cf485192fb090e186c16e949705e228445eb85ad0de501360268166802f005ca3982770052016c11992fb0d8254040c58179033201de15b822680b70e7c00b931f02c21a8486980290c424b043c2929d033a16dc38d8ae903221d340bc4029805217c41798029802e48f40d34017858a464491e9473212a4c7c3508029002e058431088bd0f0a0a5414c82d50e1a0f54a0f88b10732067403b810f047e093412282010afe142c02d40778c424c7c84a8017058a0a643508785052a0b54458819d07aa1c34a0f83990e36539c2db816100ee082c3a6809880ef4644a7385b70d421e1438d931f212a005c162862105320f5414a82d511621c34a0f8399033a01dc45e816128e60c8c04f813b0286057408b88a6813f4644a7385b70d421e1438d931f212a005c162862105320f5414a82d511621c34a0f8399033a01dc45e816128e61d340b381f103f2045c41d407783be036c48180c6809b1844286804c80b7115c41a404d847e0704308401f803a0d9c8e6400da47a016c00f8091275e)))) (q (q (ReplayFast.packedGroup 6 0x198c0a44029891221bc00e82d7015a092c10f93e88017000c0048e1308fe142c1058da304f61224040886f009634e440882ad10aa501444c4003801600cc00181550051000e01a8003028205540054003806a011c02980450016122416d8009041636946cc869b05c616f462a829d11ee369c0018b5900b5000e005848905b60b8c1058bd517a228dc061828f06ee519c87080ad22ae01746cc800303fa07d402a82d31b25015600e805102a24bd2029c00b09120b6c105816100a62f545e88da505c6455c056801b002601540ad818102f605a46cd8d932b72365202acb590015014e005800902fe05cc0c2805b16b2305408c8dce808f0024029804702fe02dc02d4053806a082c3d24047808a142c01a800b0912020416b8899285e0a9c1d38613182a385450681252b3e1a8c0ad887523c238aa022c0350016000c0aa8e22806b000c10580351b42296c7084035806600bc01a807f24a2114c5118a5b1c2d00d604e847f0c2a002c244800904162f4c5ea8bcf1b3a01542eb84550fba3f3403d866b00a60a743a882cd1b32369c3518a0c8067002c16b803304161a6c01a80611b4900d6005804502b600cc34d8273006a000c24486ef008e018600594cf2a91011e1058da11b4e36742c085970491011601a80330d0e002c001820b20e207340258453008a185405b8da11b4e367423f87510bae0d5c91a40458b3e00cc34d800b0912082c0728da4806b1c140054033a6fe002e105800a8007082c001800b8032296c0fd4003809200d40058033008a3a2c0148193090a0b5c43780ad003a012c0df81e9040614340238453093e000c8938591010238ac3f38e168007143443a887f20f21f6c0a594ff0716000ca078292808f56cc022c04900661a8c01a800b090a002410582d710de02b400e81e905ca01fc229858b23f641bc0148899043e172c2dd83f50e9206e45414035890a002c1058da5006a21bc02580451b3900d610580350336369a01ac00b0052082c6d28615009200cc24282d7015a36740f4847b0406004604281c68017067410580190d36533cad9400980124a7c0048c79056608bc06281e500c20044005815b0d421e1496080470db21c342e1860f006a11ac0ab81090952171410180a1194603d40ba820c806b002c0ad86a1258216dc3c2871b00c2002443882b30c4209dc0088143034600d416e81fb061e1154064823b02ea329c426810b119207c2030c0090cba0bbc1554035801200449598c788013002454681da8023002424280110042076a008c4850d7a0b3c1638011005208ac005815b03460794113817f0832114c99288ad04aa16dc25a810d021d0046005815b0d42186c24382ef292e4b1c34a80c503e216dc1b9871b040614343b8810f002202ec17340118016056c17781a3006e05fc0a1857f2531002e00480a703b6002c32e82aa8017029c005818f0191002e053800b0012076c0f287670d42009c375400b8092002c0308dcb034200246fd8c071816050c24480111c3200d417786ef016a082c6d081d3214a16942f1856b2b6a192c0b9824080c3002c02480091bf6301c6058143002238641778e231c220eec06c804b043a3772005c00b006a0124004806103b638046fc848905de15f43778dff0ea237fc0ed81d30b4a37dc13981c080c31b0c030873d006a012488e80c1006a1a84b0a842d0dfa169418e40c1806a032401480610182192c0e940c1806a032460c8c170416369c030872d058e012412886212a12095c8748c790caa092c91491f31bc605cc6e8867507aa0f2c25d9285171229d2030c6a10d7500d6004869d0e6e054c0d181db058e10c4a0d92e30cb6043c0f785b7238200a2008c13f00c10026008869d00122a3407b81ea8023082c0088a8d0031004654680c9024600440a1865d001207ac35082c30e9621c418781fa8023048c54680c9001207ac0608011006a0124242803302fe160c35082c304b6232a091c009046e048c0ad8049014e07ac13b82c30a6206ec3794123806a03040048a8d03d607c40648277058614c438d93ed0b0605fc8cd934102860d0c10140c1951a002440981ea801707bc23596488013094c14f8a8d0012002c44380c080172a34129829f001603060ad817d0245002e0048a8d04a60a7c1cf85a90b7e053c014873500162fa40608123824617ba0a7c5bf053e4a84091c45503f5002e2d48735164257ba004ca8d04a60a7c064800908d6121c242827703f6050c04580290b7e34e422a800b0bde048c0b092a5021d002611b80090d26539c1c9880d0f09002654680c904ee1a3412986a1029e050c04580292c92056c004862106d1053e129829f009200cc0be814f08310086010886e84a7082c00c8253041608ac6d0848925220bbc35082db1b4a168c6ce85df10e6369a129c4892c92056c0be829f0d42053c850424f8b3a1cd40d8424b89120b72124c751038109062778670841743c4530820a8457162c9484227828a07ea0fbc45b002e00640248419023e07dc0bf90c705764c94456820101d2073e2db84b5021b02ec2c5809d090a1a8415f865b28064c1419b8731039e0092024c8f500920f042958139021a082c00c410d816e09ea024c3c10b260124295822700325504474810c844f14ac1e08b46844b35d468c404980921a8cb154221890a144427784e50ae2) (q (ReplayFast.packedGroup 6 0xe6023827904c611740d38239014a00e493b86a103aa11b4100808b047a1b6c161875d01e24ab2052c4ab04c10246818826880f70274005813b048a064406a8019030a011c09c815d08ba12ec13c812100f604bc4ff81870592031c2db829d15c901ee02380a50072031c2df804708ba1a8493b8279024204e40ae819101aa006425d803b10521dc40a3829d042e02640ac92ac80e30b641db918880c315ec065849a80a7005c0bc809104dd00f604080db0206040407f95a50e75002e00580170d42006401b8053007a167c41090ad08a60184034885500e2000c958804480e304e401ec05300161a8401e823f00d201c422b94dd000501c6034818b002e006401b86a100e2594400192b110aa165c03094f680e31174034818b0136005c00c809d00064ac40988855099a05b2029c82500171b1401e8525007e00640058091241609a2005c00b23fe062a01fcff3168e05bc08f403d807a165c0598245007e117413c94dd2102126c13186870d42069c23b875104c201ec100403f800600f410084570166091412f8239007e005c098801905624b6201fc03d0402115c037801923220aa42d581d4807b07f405980b50182117413c9081007a0064037845502c609ac11a811500a601c40838222807b165c22e8b352102537413c951723220bf42e5803d007d030636280b50006045c2928045168e00648c88091020220ec06940b5904a005c00c86a129ba01a48b18002816712142888325014f051402b40a1aba64a5a03cc16502fa08b203bc5cb0c8a08c2017c02f02f100fe01f807880d31a84a6e805702c6000c2cb8017003208d422d824f0362045488e8c8080c31f4c424823b29f216dc25a92ad2822487a02bc049008e002c00180570032005c048826904de4744135938d04c1015e02480470016000c015805702ce07e402792b108b23e5c84c938d10aa217406d8275049a1f4c3e7806902262d1ca1f82bf02c2568c085405780060b3c5a34055a3d6000a029c1770402033c08a404780c2114c001800b008e0064029805500ae0b0c350850b0ab200ac04085250c4205d443894e70f0a1b440e281590db20a5c0f989e307aa01dc3c9811480ef11fc28592b10bae21545448a590ac214ea030c05300ae0b0c35080030016011c00c805508fe142c040817510e2539c3c286d907f20f7c08a81d1256205fc2bf853b10a9015e001800b00c20284005804700a6015c030818f0032062400180770fa2214c958822501d101de9fb955901fd018602b80530d3a01542858003008e006401585250c420acc9478061054a063c2e2845b0216032c41a40618d3a0acc310928f0d761c6c285802b0312063c03085c501964a62030c50b0136116c2dc405780a6011c00c85250006018402b80770dd603ea03bcd752ab1018602a80470032002c001806100ee02860ef8f9702ed01de2be850b00561b22030c0530a4a1baa02dc525053a0b0c08594de80ab014c00180550006011c00c800b00b6000c023801900161064024804f00564ac442a87d310924fdc04d8a070776496c0af80ff039e08fa02dc02b2562215435087d310924fdc0ae964908da281c0af80c70b6e41fa02ac1f702c5014e0238003168e0062023c00b0006011c0068017231604047cb826a808f002c00680170006011c05e8053033e063413081ad068a115c13540538016005c0068053247a0982029c00b001a005c13490c70005011e0068017035606940cc8261035a12ec00b800d04d21fec06a858b2322563408086870c1a09aa005c04500160064001804702f2014c11981ab034a06640d380770315014e00b8111247a46440d387c50205011e02281790016006400b8111247a4644a35813c808b01140d380030016006400b8111232251b408187e9046501160058027a47a0062005c00323d60444022818b038a01140c58003001647ac08886a1032e116c05980ef03de069c11981830502009c08140458006002c0c891eb022208d402786a101664bac0818035004e05e201ac45b00564fd40bf927a8017000c00591eb0221002e0018049031602cc3508419046a013c8b192eb034e040c005817f02fa05e41a382328017114c45681cf264900262ce873880070024001827b09120b6c6078c0d0416368c0058e1b0e0a38a470980331c4e175c346803508f607b40db8e8b23f6161c28883d706c2114c110836d004a184c267844d10aa216c42488a50cd60b348388013003a339c11d82ad0b6e2c6435240358012000c13d848905b6002c70d80330bbe384c7108e270e0a38a4377830f0ea2175c22a8b7b092e09242c0805b22a2377c28782d70006002413d800b1c3645446ef80331c4e384c244820b1b4641c4056801b0026012c0df95b7102233ec6e6403389121fca005c0090006384c004800304f6122416d800b1c4207b46078c0d036e0d84024820b1b46064c01988550fa6212401b845519ce023c11d92b9055a0a742db92ed1b9900ce00180090016388413d84890066389c408804b10dd00ce0048003033a09ea005c009000609ec24485590016389c34d82e322ae02b4709804b08f21154019885508a2174c33e80df082100ce00480030416368c13d800b1c4e384c22a847922ae017400d848905c602b434d850b05b602046078c0d109220ac67392b929f2184c1568dcd096a) (ReplayFast.packedGroup 6 0x1a6c1c98067006601c42ee91a305a100be000809d091200fc01c803b05b6149416b886f015a00740f4917d005e1a6ca9d839300ce01c421385dd0df6168c38a402f80020b5c244886f003a0e6c8be80ad03ae07a4878803f007200ec026802f0b46011c75580631fd9011e00085a309120b6c2ef82d7015a149404e804706c201ecab9837d070201f45678bf50b9501f6000848910de004c24b82ff175246742e5407b8002168c3a480bd091221bc009801b21e220e400180eb09ea13ac27c837b01e629f40de845b0cf101be7eb8feb16ca3f92023c749069a1bb4ab480ea805f000416b848910de00741cd80ad03d201348be81d721e2149401c8839000601ac3a4802f069a1bb46c5806f008d00be000803900ea1224437801d22fa149401d803f05ae01ac3a482db0bbe02f404e836100f200bc1c2837b06060ec41488028805f0004292848905b6177c03a8079007220e4001886f003a45f416b80ad03d201ac3a4839b009a02f40eb802f150e01ec07386050afa3f9203dd05d208e3e5c80a402f80021224437801d22fa0b5c05681d7013a00fc01c803b02a2000424482db06c21d2443782d721e200a414883030706090c81685cb00a2072c020802f075901e60008489007e0b6c04e803b06c221bc00e917d05ae02b40eb801321e200e418082ff2ae60dfc1c094530526172c0a885ff00a229f203ad37b000101beab480e680d70964000406986c2109c37d92b680c700042bd883900064fdc3eb880b0faa212c3e5817f0056122416d9071015a012c0df85df041e104c031849708b6111428c806a80c70004838804b1072000c185827508b6459a030c00109120b6c34d82e3015a18942ee86b90c462fba02dd057256240fa02cc0010b16072202bc24317e9014e009801b032a512a023ccf519d233f461687111a09011641f8ea480871164642404194fa06f4338403f800201740f180a8807b1a343478fea8077000424482df03ce02b201cca8d000100de1f18388806b16ec940402f8b7616fc80a4027a1e20002011c00101262b8c04b401f800220e400185d70995006603f8fea802f01fc7eb401580021234885400b85ae0002002c00b0092001414b91eb000200ac04787d5109612340db82db03da0124370800908b619442f7925b02be3ce47e084b50b6e0036143813480170004024848d005614441ec8587059e46a48fd802508a601fc7f584df00124da49588161257d00260248fd6800b47ac7ef40018002002c0068047000a18b400b80192cae00247f982348013000431680371fe600fc05180e8800b002c0138001001a011c22e800b0266002400a8005053a1a84b2b927700fa44a4030963d255a2f2c1428059006e16dcaaa871b0db2007c2e686bf29a2140c25a876c800b0004006804708ba002c099804100121a84341965700fa499489480612c7a09d414290c900b2001400fc00b008204e40008525013a05fc0858297013603f2002c0370016023c3ec87d50fae205442590b9003e12d40798321220621141b2800508aa03a2006c00d0d36002c91e8019001200045a38ff300061a0cb2b8163055203a4135803f022a0a8c0bf88f6803f110c29c84550a16058a006cafd062100262d189cd000209e4023400180160034000804901dd0006006801f0002008c01780a7001100be13c86a3000600540348459049d00567f9826a8013008c004801f002a000c5a3801f002a000c00594eb0b2e06d403492b110aa1f4c0178611277205b2017c079287d005600a800a8047007c41289048013008c0054001801a002c00080090047038c0224009803e18b44824001801a007c00080550016131c123800900290006006801f00160004071962300050006316800b00020fc402a401f804e002a006c00d000600bc22e848724ee005c00c8ff303f1005e91e800a801b002c91e8031003200345a386c302f207e47cb909901b609d4b2486a1057e0c3406e81ff1795003600680190016116c01880bf013a07e47f9804f25d6036c15f801702f24ac442a87d310920224085802300e9005e35082bf090e1a5496381370b6e0dcc8f29324801b0064031800b013a121405d805703f23fcc02792eb05ce036a005c00b001a000a005c00b00c6514402b400d828a002e005800d013a005c00c8037003e00d4001813908ba420c01d8039012100ee22e90830272142c11c823f04c215fc0bf8a3d025208f201cc00b006a000c09c80170032003400f8039047e05fc99a82008073142c00c91c1082e16ec0484035801a002c00b8019003e00e401d8201006a08fa01dc4bb020a035c08f40398b4a3fd45a3401f802e0064005824502c6007c06b8002803f005c00c800b048a061425d800d08ba420c09789ff285e031a00bca610019002e005824d001a121c0fc890b002e3fcc5308018802f000c00b801922c659240b3400d801a002c0298019005e09345a38053003200bc0fc9163038a059a006c07b00160034023850b0072006400f86a1030a020401d84bb0272117493b806108ee016c575401f807200640c280470a1601bc229813904f200f40218289211201f4089801f053a49042be857f03a100f60238139030a12ec285803d13fe09a42bf82a90c7100e6023850b002e47f48c88161055211740308208801b01ec04e81a70072006400b800d04c1))) (q (ReplayFast.packedGroup 6 0x1941538302806b0004013802d0e3e122400881b703da1a6c1608687000e20e40018035185239747328f7908b24ac42eb86151cb22154918824311260b34032952d0c7d00d6001803501f239d201ac71f0256000a016c0010d361a8c00388390006399c7568ea124723a62008c0010d361a8c01380071072000c01d88a1005a00d40088e671d5a0214287911a8023000423c8027000e20e400182eb1cca39d40088e9e805b000434d86a31072000c0168ea51d361c7c095403b8002009c34d862d1072010402280010d361a8c2448027008200fc37784971072000c13f803b008e39bc73b8e750afa21aa023c0010d361a8c0038027008200fc24b8839000609fc2de803b008e3ab47bc8034808f0004244858100ee2b5a020c0010d361a8c01388390066000a01fc001007618b441c80030b7a09fc2e5845b159500ee000848905b6001c41c82f9051e00bc05640359cba39b47488e9702d2185423f8efd10ea4e8474c40339cfa3a0474182eb1cf100be1a5935c802b20e402a40078002001c3828032800f01a4003400f800220e400191eb001702c474f40078002009c023802f091200e401d80070016162c2cb84f5092e1d2403780d10d1e19fa005c00708a6009c023802f0076086c02c87630016000424482db0bbe541c037807f0a6e003a005c0010436001c22980270d0e002c8388013002a00d4000802f1072000c0138453008e0274244803f007200ec03187210d3e04ac74f8c491d02145c121825c806b114c03f802e802b00040178039107201fc0464007800212243c58001005e011c01395490076122401f801500721d2401a806f00be1c8410d8763013a0b6c0038a130f060d8437c8041220627bc0059071015a01440a883b080830004244803f002a141428384a709b9001e10a800706c24d341c38040806b000401a85a50076122401f802f008e009caa4801500721d2404e82db00c201bc2e58763009a017c390878301723e542e386b306c2090c035919909d60332035c001013a122416d836104860cbc8cc806509d60e22032c2ff00d5017e0008839000647ac74340358002169401d802f008e009caa4801500721d24030806f006a1d8c026c21509f203aa01ac001009a058401d8489007e02740178047004e552400a85a500ca018416d803500be090c6a493351875017e000805f0bb62ea4275910313d500d6000802f008e009caa4803b091200fc00a80390e9201bc04e85a500ca02e4030876305b620e4001803500e201d437684eb22060d8407983810026177c10c80ab01c20eb439082f5163501c6000883900060a3c1bb838506fa046c17e8b01075a0862026c001005e011c01395490076122401f801500721d24037809d0b4a0194030876305b6013461a836100e201d4816837d00a248ec08d407580022ea41398a8480e313ac9a5406f800220e400191eb1d41013600087491072000c4ed804d006a090c14386ed1ade10e40754065837a29f42dd89da808f0004878804680af06bc000404780d2011a029c0011072000c8f585bb02561d4c729404d93ae01944e7404780020134029837b008e13e4275852500661694017803909120fd43a487830172015c07940538002011c029849709120b6c01d85250066005403085df009a0d34017809d007e20e400180670e3e01bc1218ba9221e116c476406f800200bc2928015006600ec023806100ce122402984970b760b6c2ef87630072172c5d483010d6900a6309802880af004c43740538002122416d803b008e1494019801500c2177c3b1804d005e00fc01c805300ad01a63ba800080af019c567837d0bf5014e00085cb069a027402b404d800214940198039091200fc01d82db03b202741b086a70e861bb435986f1008e00540178061009a171c033868f0e3e223c5dc85e5175901360008039005e149400a8033008e122401f82db013a00ec1b081d90ec21a9c3a18061092e1bb435986a70de2171c5d4878900cd011e000852500660054017809d091200fc01c803b05b620e4001821b0ec601d402381d906c21a9c35986ed0e86171c033871f009a0bec18082ff20e22b648e6827f23d630c2026c71f0dda16ec5ca40478002149401c8033008e1d2403a84290d5a0054244803f09ba203c00080390e920be41c1804d20e2014c08e40478002011c1a680750a4a005401d803304361d8c0178489007e00e416d82d710de02b400d8013003a177c033917d00f201a4149830302a20e0c816838501da0102034c2a70b9601a2035c00109120b6c17d957323a641c2034c71f0b762902033c0011072000c8f580639d324314756404d87060e1428040338002005404e8489007e00e401d82db0d46168c026803300d1013635386b120d24a343d640478002075c2d28072805f000401780390076122441c800321e20b5c43780ad003a06fc0f481d722fa02f4023857b0b2e168c74e8fdf20a6018420a905127561f04103404780020b5c244886f003a0e6c056947b03ae07a402590f1005e00e416d8839000600cc2ef804d00d6011c472954929d6541c30984530d0e018c75590471fda458c7b9406380de018c0a68e9480c7018c958854b10aa1d443e9884920663a8a031cea922c63dc2023d04b20723f7c82881c320a500ce000848910de00748be82d7015a07a401c803b05b6) (q (ReplayFast.packedGroup 6 0x3414e886f003a0a4caef839d0b4a20e400482db085a203ca33916b2bfe0a54309838b001602dcb24801118aa1a1c00d81bf0006116c00b80810a1e052c3ff88011096215c23394f9001e11fc25d88b4801300040058005016e003414e84892c92004402482d71116002409288991f1e1a1c6b98d571b0a184c00a400d800a002c05b8001000a1224b248011009220e4001800b0056005c04787d110a6016c000800b000a1224b248839000600ac00b808f0faa212c00882db0b4a00fc04e8007002636147d981dd08b6143ca7c823b00e612d40df88a30019005e000800509120b6c2d29649007e0274005800702c205ac00b80bd02e2335c794812d03b9005e000800b000e05ac0b0800509120b6c2d29649007e0274aff8ca908550056000883900064ac442a847f00160204003854b0ea220ac2878fb48027000400580050912592441c80030056001c04787d110a6116c2f792b10026574c46740138002001424496490c2622647ff400d800216dc00284892c92004416d803f013a36148b78f71001a0772004c00105ae585a002c001000a002c01c80090b2e552410d84530026005c00c801500fe3f9200ac0011072000c958885508f6001c308850f00160204021882a8027000424482db000e00242cb821b0bbe552422988392352001437780390016000c009801f002a41147d9816524f6008200fc001000e20e40018fad00b64b7c0104015800e00547d081c31f690056000800b1072000c015804302ca0282009c00100125524229807f0015002600088390006116c02b8008801f081c82840098002001c01c80150026002c002800909120b6c04e8087001e0b5c43780ad003a017401783610802102441b8749084206e405e89df0746274a007c0011072000c005802b01121f5c85c880b05b6021c00382d7057a21bc056800f003a01740df802f00ce02bc1b093a1106e026200ac0010072001400588390006015c8f580010016005c003883900063f947f682bd0082006401e861316c9004e0058087000e0a5c4e88a5b1aa9002600080050912001c1af835903ea4932002c00109120274005945115fa162c002917129461444229807f1b0a00546ab4005a7aa0004a28848d0016001c41c800315fa162c35181ed036e0b6c1b08009009e296c22b800522c6007c7d98f7102ca4bac4569325202612d42db80130269007e00088390006002c22b848d002a1444b06802510aa458200ac0011072000c0058a5b0056001c4e8918c800b000441c800308ae002c52d848d036e07b4351858b15fa1a1ca2880071fd63fb4002847b1f2e4ac400f829d1f82216c00988a50f7a0194181860b059a07843374009800207b400580071072000c00a845b00123e840b29325057616dc7ff8013243900560008015001500864e4800a8027000424681b70485002e0008007057a000424480210002009c009800b09120b6c41c800318823aa46218ea303da06dc74a8361009e115c01892b110aa21240118e511a72057c2218e7f0b6e12d412181348047000441c800300163aa474a858b256221743e7803108ae013c24482db1882310c0db81ed06c2012473980071cc6045c15b806d1d3a09d48d49549044200d2009c00121e2004a00dc001000e20e40018fb31f1618347d040138016004c01c8e9480270004005848900260084754401380ae00042448013001600847554013800220e400187510d1a00a42a5400b80020b5c000800b007e00ec351862d00220274024848905b620e400190710036004c02e80510046011c17e8095009a00dc0ee824300660114150808d11de547c0b081a9005a015438f857d00a5008e0008489015a1a8c005803f0022027402482db107210cc10981dd00460132023c00106060a74878803780020144005803b0d4618b4008883900060164114816100be45ac0468063000220e4001800b002201243908037008d017e00088390006002c01d801100921a1c01680550e3e243c02340598b4a002a02ac011001d01460008489015a002c024803f002200ec351809d05b620e41088023024e013604f8c48807f000424487a0807700040e9800a80230554000400b8002009c008803b091220e4a838003001600040088839007600fc01380030e3e015c031403f8002004401f8027091220e4001803b085e011e0958ea4807700040ce803a8087184c020c0010912001c16b886f015a007402e93cb053500fe000801105ae00042ac8489000e20e483880ad00ba10040fa830b06120a9c870403b8002122416d800705c6455c056805d0b610046013869b002200ec01bc0011072000c8618847005200da01dc0010d361a8c013883904090046000802700221a6c75288390006431474940378002001c41c8003006e39741758e64806f57a4ae98e9680230004008869b0d460b0434380270c5a122416d88390006161c8fd83d703da06dc288917108a6184c0128361006e0be4143946706ee41c400d801309be03cc74788d10e365414b214037800218b401386a30d3600448fd85870442122416d81b7058207b4288917106c200d600085870912144401291fb000e139c26f8e8f26d20c4c01a81b30e8a21bc19895ea806b020c01b40118002122400881b703da1a6c1608687004e20e400180351d3e3a4461d86151ef2010c73d82cd0486) (ReplayFast.packedGroup 1 0x8009000a002c05b84892c920044024886f0096000c82b903f1a724032001c001000a122416b80ad000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38420 : (runProg 6 (evenMask 217) (s38420,get4 s38420 0) p38420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h52 h72 h85 h88 h98 h99 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R Z7537 u99 99),(R u1 Z3 1)⟩,⟨Z783,(R (R Z4826 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1584 91),Z6007,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2663 52),Z6805,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3750,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u52 Z1009 52),Z5180,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1973 37),Z6169,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2856,Z6957,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z541 91),Z4120,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u88 Z1245 88),Z5461,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u108 Z2272 108),Z6342,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3106 57),(R Z7140 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z687,Z4592,Z687,Z687⟩,⟨(R u91 Z1427 91),Z5786,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,Z6701,Z2445,Z2445⟩,⟨Z3277,Z7304,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R Z7704 u99 99),(R u65 Z31 65)⟩,⟨(R Z825 u72 72),(R (R Z4861 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u88 Z1634 88),Z6032,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6875,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3822,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1113,Z5294,Z1113,Z1113⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6216,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7026,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z593,Z4240,Z593,Z593⟩,⟨Z1307,Z5502,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z6398,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,Z7177,Z3173,Z3173⟩⟩,⟨⟨Z709,Z4664,Z709,Z709⟩,⟨Z1501,Z5850,Z1501,Z1501⟩,⟨Z2477,Z6726,Z2477,Z2477⟩,⟨Z3302,(R Z7367 u99 99),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z7789 u99 99),(R u65 Z63 65)⟩,⟨Z906,(R (R Z4892 u8 8) u72 72),Z906,Z906⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z6090,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R Z2778 u38 38),Z6900,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨(R u88 Z1135 88),Z5361,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z2147 108),Z6252,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2943 121),Z7052,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z4408,Z618,Z618⟩,⟨(R u27 Z1363 27),Z5642,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2358,Z6530,Z2358,Z2358⟩,⟨Z3204,(R Z7206 u99 99),Z3204,Z3204⟩⟩,⟨⟨Z726,Z4728,Z726,Z726⟩,⟨Z1523,Z5871,Z1523,Z1523⟩,⟨(R u34 Z2560 34),Z6749,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3328,Z7408,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3663,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u27 Z947 27),Z5084,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1880 37),Z6125,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2813,Z6927,Z2813,Z2813⟩⟩,⟨⟨Z495,(R (R Z4020 u8 8) u72 72),Z495,Z495⟩,⟨(R u88 Z1183 88),Z5405,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u108 Z2254 108),Z6290,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2981 121),Z7080,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨(R u91 Z1393 91),Z5750,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,(R Z6600 u99 99),Z2392,Z2392⟩,⟨Z3260,(R Z7264 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z759,(R (R Z4773 u8 8) u72 72),Z759,Z759⟩,⟨Z1544,Z5965,Z1544,Z1544⟩,⟨(R Z2646 u99 99),Z6777,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3385,Z7477,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,Z7555,(R u1 Z9 1)⟩,⟨Z793,(R (R Z4832 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1591 91),Z6011,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2667 52),Z6836,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3757,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u88 Z1027 88),Z5186,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6175,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u52 Z2860 52),Z6987,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u91 Z554 91),Z4152,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5468,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2276,Z6358,Z2276,Z2276⟩,⟨(R u121 Z3136 121),Z7158,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,Z4608,Z691,Z691⟩,⟨Z1446,Z5802,Z1446,Z1446⟩,⟨Z2465,Z6706,Z2465,Z2465⟩,⟨Z3281,Z7315,Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7722,Z35⟩,⟨(R Z829 u72 72),(R (R Z4865 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u88 Z1643 88),Z6040,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6882,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3835,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z5320,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u121 Z2096 121),Z6224,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2931 121),Z7034,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4288,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1331,Z5507,Z1331,Z1331⟩,⟨Z2335,Z6510,Z2335,Z2335⟩,⟨Z3187,Z7185,Z3187,Z3187⟩⟩,⟨⟨Z713,Z4680,Z713,Z713⟩,⟨Z1508,Z5854,Z1508,Z1508⟩,⟨(R u104 Z2481 104),Z6731,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3306,Z7385,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R Z7796 u99 99),(R u65 Z69 65)⟩,⟨Z922,(R (R Z4897 u8 8) u72 72),Z922,Z922⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6096,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2788,Z6906,Z2788,Z2788⟩⟩,⟨⟨Z471,Z3938,Z471,Z471⟩,⟨Z1140,Z5372,Z1140,Z1140⟩,⟨(R u108 Z2159 108),Z6270,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2951 57),(R Z7059 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z640,Z4444,Z640,Z640⟩,⟨(R u91 Z1380 91),Z5696,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,(R Z6580 u99 99),Z2368,Z2368⟩,⟨Z3208,Z7213,Z3208,Z3208⟩⟩,⟨⟨Z733,(R (R Z4738 u8 8) u72 72),Z733,Z733⟩,⟨Z1528,(R Z5918 u99 99),Z1528,Z1528⟩,⟨(R Z2589 u116 116),Z6758,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3352,Z7438,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3670,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z971 91),Z5100,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),Z6145,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2827,Z6932,Z2827,Z2827⟩⟩,⟨⟨Z501,(R (R Z4036 u8 8) u72 72),Z501,Z501⟩,⟨(R u85 Z1188 85),Z5410,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2260 108),Z6308,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7089,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z675,Z4548,Z675,Z675⟩,⟨(R u27 Z1398 27),Z5769,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2417,Z6665,Z2417,Z2417⟩,⟨Z3265,Z7282,Z3265,Z3265⟩⟩,⟨⟨Z765,(R (R Z4783 u8 8) u72 72),Z765,Z765⟩,⟨Z1548,Z5969,Z1548,Z1548⟩,⟨(R u52 Z2651 52),(R Z6784 u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3408,Z7482,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3488,Z7560,(R (R u1 Z18 1) u33 33)⟩,⟨Z804,(R (R Z4838 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1598 91),Z6021,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2673 52),(R Z6851 u99 99),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3810,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1077 85),Z5190,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 Z2042 104),Z6180,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2887,(R Z7003 u99 99),Z2887,Z2887⟩⟩,⟨⟨Z560,Z4176,Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5490,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),Z6377,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),Z7164,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z701,Z4624,Z701,Z701⟩,⟨(R u85 Z1475 85),Z5839,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u104 Z2469 104),Z6713,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3285,(R Z7344 u99 99),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3591,Z7730,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u65 Z866 65),(R (R Z4883 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1648,Z6048,Z1648,Z1648⟩,⟨Z2757,Z6886,Z2757,Z2757⟩⟩,⟨⟨Z406,Z3858,Z406,Z406⟩,⟨(R u85 Z1127 85),Z5326,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2109 121),Z6228,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2935 121),Z7038,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z605,Z4304,Z605,Z605⟩,⟨Z1349,Z5606,Z1349,Z1349⟩,⟨Z2342,Z6515,Z2342,Z2342⟩,⟨Z3195,Z7191,Z3195,Z3195⟩⟩,⟨⟨Z717,Z4696,Z717,Z717⟩,⟨Z1513,Z5860,Z1513,Z1513⟩,⟨(R u121 Z2525 121),Z6737,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3315,Z7391,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z7840,(R u1 Z101 1)⟩,⟨Z931,(R (R Z4901 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1788 u33 33),Z6102,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2797,Z6914,Z2797,Z2797⟩⟩,⟨⟨Z480,(R (R Z3988 u8 8) u72 72),Z480,Z480⟩,⟨(R (R Z1170 u21 21) u24 24),Z5379,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R Z2193 u44 44),Z6275,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),Z7066,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,Z4468,Z647,Z647⟩,⟨(R u91 Z1384 91),Z5735,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2377 u102 102),(R Z6584 u99 99),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3219,Z7243,Z3219,Z3219⟩⟩,⟨⟨Z744,(R (R Z4755 u8 8) u72 72),Z744,Z744⟩,⟨Z1534,Z5954,Z1534,Z1534⟩,⟨(R (R Z2593 u98 98) u116 116),Z6763,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3372,Z7443,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3722,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z980 91),Z5154,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),Z6150,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2834,Z6941,Z2834,Z2834⟩⟩,⟨⟨Z508,Z4052,Z508,Z508⟩,⟨(R u88 Z1228 88),Z5415,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2264 108),(R Z6316 u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7094,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z679,Z4564,Z679,Z679⟩,⟨(R u27 Z1402 27),Z5775,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2430,Z6678,Z2430,Z2430⟩,⟨Z3269,Z7290,Z3269,Z3269⟩⟩,⟨⟨Z771,(R (R Z4794 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1554 27),Z5974,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2655 52),Z6791,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3417,Z7516,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R Z7699 u99 99),(R u65 Z23 65)⟩,⟨Z815,(R (R Z4855 u8 8) u72 72),Z815,Z815⟩,⟨(R Z1628 u24 24),Z6028,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u37 Z2708 37),Z6869,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3816,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5262,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z6199 u99 99),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u88 Z2894 88),(R Z7008 u99 99),(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨(R Z588 u44 44),Z4216,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5496,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z6392,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,Z7171,Z3155,Z3155⟩⟩,⟨⟨Z705,Z4648,Z705,Z705⟩,⟨(R u85 Z1487 85),Z5846,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2473 108),Z6717,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3294,Z7351,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3603,(R Z7784 u99 99),(R u1 Z43 1)⟩,⟨Z885,(R (R Z4888 u8 8) u72 72),Z885,Z885⟩,⟨Z1655,Z6078,Z1655,Z1655⟩,⟨Z2771,Z6895,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1131 85),Z5346,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u34 Z2134 34),Z6236,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2939 121),Z7047,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4356,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1354,Z5637,Z1354,Z1354⟩,⟨(R Z2351 u38 38),Z6525,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3200,Z7199,Z3200,Z3200⟩⟩,⟨⟨Z721,Z4712,Z721,Z721⟩,⟨Z1517,Z5864,Z1517,Z1517⟩,⟨(R u52 (R u34 Z2544 34) 52),Z6745,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3321,Z7400,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,Z7847,(R u65 Z116 65)⟩,⟨Z935,Z5068,Z935,Z935⟩,⟨(R u52 Z1828 52),Z6109,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2804 u102 102),Z6918,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z484,(R (R Z4004 u8 8) u72 72),Z484,Z484⟩,⟨(R u88 (R u85 Z1178 85) 88),Z5401,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,⟨(R u108 Z2200 108),Z6285,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2977 121),(R Z7073 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4500,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1389 91),Z5742,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,(R Z6593 u99 99),Z2382,Z2382⟩,⟨Z3246,(R Z7259 u99 99),Z3246,Z3246⟩⟩,⟨⟨Z753,(R (R Z4759 u8 8) u72 72),Z753,Z753⟩,⟨Z1539,Z5958,Z1539,Z1539⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6770 u99 99),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3378,(R Z7459 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3745,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u52 Z999 52),Z5175,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1969 37),Z6161,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2841,(R Z6950 u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z518 27),Z4096,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u88 Z1234 88),Z5437,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 Z2268 108),Z6331,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3094 108),Z7125,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z683,Z4576,Z683,Z683⟩,⟨(R u91 Z1423 91),Z5781,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2434,Z6683,Z2434,Z2434⟩,⟨Z3273,Z7296,Z3273,Z3273⟩⟩,⟨⟨Z775,(R (R Z4803 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1566 27),(R Z5993 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2659 52),Z6800,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3439,Z7521,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R Z7538 u99 99),(R u1 Z5 1)⟩,⟨Z784,(R (R Z4827 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1585 91),Z6008,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2664 52),(R Z6830 u99 99),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3752,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u88 Z1016 88),Z5181,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1974 37),Z6170,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2857,Z6958,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z544 91),Z4124,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5462,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u108 Z2273 108),Z6343,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3112 57),(R Z7142 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z688,Z4596,Z688,Z688⟩,⟨(R u91 Z1428 91),Z5787,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2451,Z6702,Z2451,Z2451⟩,⟨Z3278,Z7305,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z7718,(R u65 Z32 65)⟩,⟨Z826,(R (R Z4862 u8 8) u72 72),Z826,Z826⟩,⟨Z1635,Z6034,Z1635,Z1635⟩,⟨(R u101 Z2738 101),Z6876,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3823,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1114,Z5297,Z1114,Z1114⟩,⟨(R u57 Z2067 57),Z6221,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7028,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u108 Z595 108),Z4272,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1324,Z5503,Z1324,Z1324⟩,⟨Z2325,(R Z6497 u99 99),Z2325,Z2325⟩,⟨Z3174,(R Z7179 u99 99),Z3174,Z3174⟩⟩,⟨⟨Z710,Z4668,Z710,Z710⟩,⟨Z1504,Z5851,Z1504,Z1504⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6728,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3303,(R Z7368 u99 99),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R Z7790 u99 99),(R u65 Z64 65)⟩,⟨Z907,(R (R Z4893 u8 8) u72 72),Z907,Z907⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z6092,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R Z2779 u38 38),Z6901,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R u88 Z1136 88),Z5366,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2150,(R Z6257 u99 99),Z2150,Z2150⟩,⟨(R u121 Z2945 121),Z7053,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,Z4416,Z621,Z621⟩,⟨(R u27 Z1377 27),Z5646,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2359,Z6531,Z2359,Z2359⟩,⟨Z3205,Z7209,Z3205,Z3205⟩⟩,⟨⟨Z728,Z4732,Z728,Z728⟩,⟨Z1525,Z5872,Z1525,Z1525⟩,⟨Z2574,Z6750,Z2574,Z2574⟩,⟨Z3339,Z7409,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨(R u27 Z953 27),Z5085,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u37 Z1881 37),Z6128,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2815,Z6929,Z2815,Z2815⟩⟩,⟨⟨Z497,(R (R Z4024 u8 8) u72 72),Z497,Z497⟩,⟨(R u88 Z1184 88),Z5407,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z2255 108),Z6292,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2982 121),Z7081,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z672,Z4536,Z672,Z672⟩,⟨(R u27 Z1395 27),Z5751,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,Z6656,Z2401,Z2401⟩,⟨Z3262,Z7278,Z3262,Z3262⟩⟩,⟨⟨Z761,(R (R Z4774 u8 8) u72 72),Z761,Z761⟩,⟨Z1545,Z5966,Z1545,Z1545⟩,⟨(R u52 Z2648 52),Z6778,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3386,Z7478,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3472,Z7556,(R u1 Z10 1)⟩,⟨Z796,(R (R Z4834 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1592 91),Z6012,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2668 52),Z6837,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3763,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1029,Z5187,Z1029,Z1029⟩,⟨(R u101 Z1998 101),Z6176,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2861,Z6989,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z555 91),Z4156,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5472,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u37 Z2278 37),Z6360,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3137 121),Z7160,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z698,Z4612,Z698,Z698⟩,⟨Z1447,Z5803,Z1447,Z1447⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6708,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3282,Z7317,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,Z7724,(R u1 Z36 1)⟩,⟨Z830,(R (R Z4866 u8 8) u72 72),Z830,Z830⟩,⟨Z1644,Z6042,Z1644,Z1644⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6883,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3840,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1124 85) 88),Z5321,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨(R u121 Z2100 121),Z6225,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2932 121),Z7035,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z602,Z4292,Z602,Z602⟩,⟨Z1344,Z5508,Z1344,Z1344⟩,⟨Z2336,Z6512,Z2336,Z2336⟩,⟨Z3192,Z7186,Z3192,Z3192⟩⟩,⟨⟨Z714,Z4684,Z714,Z714⟩,⟨Z1510,Z5857,Z1510,Z1510⟩,⟨(R u57 Z2490 57),Z6732,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3308,Z7386,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7834,Z88⟩,⟨Z925,(R (R Z4898 u8 8) u72 72),Z925,Z925⟩,⟨Z1773,Z6098,Z1773,Z1773⟩,⟨Z2790,(R Z6908 u99 99),Z2790,Z2790⟩⟩,⟨⟨Z472,(R (R Z3976 u8 8) u72 72),Z472,Z472⟩,⟨Z1141,Z5376,Z1141,Z1141⟩,⟨Z2162,Z6272,Z2162,Z2162⟩,⟨(R u57 Z2952 57),Z7062,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z642,Z4448,Z642,Z642⟩,⟨(R u91 Z1381 91),Z5710,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,(R Z6581 u99 99),Z2371,Z2371⟩,⟨Z3209,Z7214,Z3209,Z3209⟩⟩,⟨⟨Z738,(R (R Z4745 u8 8) u72 72),Z738,Z738⟩,⟨Z1530,Z5934,Z1530,Z1530⟩,⟨(R (R Z2590 u98 98) u116 116),Z6759,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3353,Z7439,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3713,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z973 91),Z5117,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),Z6146,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2829,Z6935,Z2829,Z2829⟩⟩,⟨⟨Z504,(R (R Z4040 u8 8) u72 72),Z504,Z504⟩,⟨(R u85 Z1189 85),Z5411,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2261 108),(R Z6313 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7090,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z676,Z4552,Z676,Z676⟩,⟨(R u27 Z1399 27),Z5771,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,Z6666,Z2418,Z2418⟩,⟨Z3266,Z7284,Z3266,Z3266⟩⟩,⟨⟨Z766,(R (R Z4786 u8 8) u72 72),Z766,Z766⟩,⟨Z1550,Z5970,Z1550,Z1550⟩,⟨(R u52 Z2652 52),Z6787,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3412,Z7486,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7564,(R u65 Z19 65)⟩,⟨Z806,(R (R Z4847 u8 8) u72 72),Z806,Z806⟩,⟨Z1606,Z6022,Z1606,Z1606⟩,⟨Z2700,(R Z6853 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3811,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5191,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 Z2043 104),Z6189,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u104 Z2888 104),(R Z7004 u99 99),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z565,Z4180,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5491,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),Z6382,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),Z7165,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z702,Z4628,Z702,Z702⟩,⟨Z1476,Z5840,Z1476,Z1476⟩,⟨(R u104 Z2470 104),Z6714,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3291,Z7347,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,Z7731,(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4884 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u88 Z1649 88),Z6058,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2758,Z6887,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z411 1),Z3859,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1128 85),Z5334,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2112,Z6232,Z2112,Z2112⟩,⟨(R u121 Z2936 121),Z7039,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4308,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1350,Z5611,Z1350,Z1350⟩,⟨Z2345,Z6516,Z2345,Z2345⟩,⟨Z3196,(R Z7193 u99 99),Z3196,Z3196⟩⟩,⟨⟨Z718,Z4700,Z718,Z718⟩,⟨Z1514,Z5861,Z1514,Z1514⟩,⟨(R u121 Z2529 121),(R Z6739 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3316,Z7395,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,Z7841,(R u1 Z103 1)⟩,⟨Z932,(R (R Z4902 u8 8) u72 72),Z932,Z932⟩,⟨Z1818,Z6104,Z1818,Z1818⟩,⟨(R Z2800 u102 102),Z6915,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z481,(R (R Z3992 u8 8) u72 72),Z481,Z481⟩,⟨(R u88 (R u85 Z1175 85) 88),Z5380,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R Z2194 u44 44),Z6276,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2974 121),Z7067,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z648,Z4476,Z648,Z648⟩,⟨(R u91 Z1385 91),Z5736,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2379 u102 102),(R Z6590 u99 99),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3233,Z7245,Z3233,Z3233⟩⟩,⟨⟨Z747,(R (R Z4756 u8 8) u72 72),Z747,Z747⟩,⟨Z1535,Z5955,Z1535,Z1535⟩,⟨Z2594,Z6764,Z2594,Z2594⟩,⟨Z3373,(R Z7455 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z187,Z3724,Z187,Z187⟩,⟨(R u91 Z982 91),Z5155,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),Z6152,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,Z6943,Z2837,Z2837⟩⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,⟨(R u88 Z1229 88),Z5417,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2265 108),Z6326,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7119 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z680,Z4568,Z680,Z680⟩,⟨(R u27 Z1404 27),Z5776,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2431,Z6680,Z2431,Z2431⟩,⟨Z3270,Z7291,Z3270,Z3270⟩⟩,⟨⟨Z772,(R (R Z4796 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1558 27),Z5985,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2656 52),Z6792,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3432,Z7517,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R Z7700 u99 99),(R u65 Z25 65)⟩,⟨Z819,(R (R Z4856 u8 8) u72 72),Z819,Z819⟩,⟨(R Z1630 u24 24),Z6029,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u101 Z2729 101),Z6871,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5271,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6209,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7022,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z589 u44 44),Z4220,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5497,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z6393,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,Z7172,Z3158,Z3158⟩⟩,⟨⟨Z706,Z4652,Z706,Z706⟩,⟨(R u85 Z1493 85),Z5847,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2474 108),Z6720,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3295,Z7352,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3604,(R Z7785 u99 99),(R u34 (R u1 Z44 1) 34)⟩,⟨Z894,(R (R Z4889 u8 8) u72 72),Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6080,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2774 u38 38),Z6896,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1132 88),Z5350,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u34 Z2135 34),Z6237,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2940 121),Z7048,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4384,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1355,Z5639,Z1355,Z1355⟩,⟨(R Z2353 u38 38),Z6526,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3201,Z7200,Z3201,Z3201⟩⟩,⟨⟨Z722,Z4716,Z722,Z722⟩,⟨Z1518,Z5865,Z1518,Z1518⟩,⟨(R u52 (R u34 Z2553 34) 52),Z6746,(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3322,(R Z7402 u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z7848,(R u65 Z117 65)⟩,⟨Z936,Z5078,Z936,Z936⟩,⟨(R u52 (R u34 Z1834 34) 52),Z6112,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨(R Z2805 u102 102),Z6921,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z485,(R (R Z4008 u8 8) u72 72),Z485,Z485⟩,⟨(R u88 Z1180 88),Z5402,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2203 108),Z6286,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),Z7076,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4516,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1390 91),Z5747,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2385,(R Z6594 u99 99),Z2385,Z2385⟩,⟨Z3251,(R Z7260 u99 99),Z3251,Z3251⟩⟩,⟨⟨Z754,(R (R Z4762 u8 8) u72 72),Z754,Z754⟩,⟨Z1540,Z5960,Z1540,Z1540⟩,⟨(R Z2642 u116 116),Z6773,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3380,(R Z7460 u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z191,Z3746,Z191,Z191⟩,⟨Z1003,Z5176,Z1003,Z1003⟩,⟨(R u37 Z1970 37),Z6162,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2853,Z6953,Z2853,Z2853⟩⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u88 Z1236 88),Z5441,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2269 108),Z6338,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3097 108),Z7126,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z684,Z4580,Z684,Z684⟩,⟨(R u91 Z1424 91),Z5782,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z6684,Z2435,Z2435⟩,⟨Z3274,(R Z7298 u99 99),Z3274,Z3274⟩⟩,⟨⟨Z776,(R (R Z4807 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1570 27),(R Z5994 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2660 52),Z6801,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3441,(R Z7533 u99 99),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,Z7552,(R u1 Z6 1)⟩,⟨Z787,(R (R Z4829 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1586 91),Z6009,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2665 52),Z6833,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3754,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u88 Z1021 88),Z5183,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6173,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2858,(R Z6983 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z548 91),Z4140,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u88 Z1249 88),Z5463,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 Z2274 108),Z6344,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3118 57),(R Z7143 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z689,Z4600,Z689,Z689⟩,⟨(R u91 Z1429 91),Z5796,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2462 108),Z6704,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3279,Z7309,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,Z7720,(R u65 Z33 65)⟩,⟨(R Z827 u72 72),(R (R Z4863 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u88 Z1640 88),Z6036,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u101 Z2740 101),Z6877,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z326,Z3824,Z326,Z326⟩,⟨Z1115,Z5303,Z1115,Z1115⟩,⟨(R u57 Z2074 57),Z6222,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2929 57),Z7029,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z596,Z4276,Z596,Z596⟩,⟨Z1329,Z5505,Z1329,Z1329⟩,⟨Z2329,(R Z6500 u99 99),Z2329,Z2329⟩,⟨Z3178,Z7182,Z3178,Z3178⟩⟩,⟨⟨Z711,Z4672,Z711,Z711⟩,⟨Z1505,Z5852,Z1505,Z1505⟩,⟨(R u108 (R u104 Z2479 104) 108),Z6729,(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,⟨Z3304,(R Z7369 u99 99),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R Z7794 u99 99),(R u65 Z66 65)⟩,⟨Z908,(R (R Z4894 u8 8) u72 72),Z908,Z908⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6093,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨Z2780,Z6902,Z2780,Z2780⟩⟩,⟨⟨Z463,Z3886,Z463,Z463⟩,⟨(R u88 Z1137 88),Z5367,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z2155 108),(R Z6259 u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2947 57),Z7054,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z622,Z4432,Z622,Z622⟩,⟨(R u91 Z1378 91),Z5651,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2361,Z6532,Z2361,Z2361⟩,⟨Z3206,Z7210,Z3206,Z3206⟩⟩,⟨⟨Z729,(R (R Z4733 u8 8) u72 72),Z729,Z729⟩,⟨Z1526,Z5882,Z1526,Z1526⟩,⟨Z2585,Z6753,Z2585,Z2585⟩,⟨Z3341,Z7410,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z161,Z3666,Z161,Z161⟩,⟨(R u27 Z954 27),Z5089,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),(R Z6133 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2821,Z6930,Z2821,Z2821⟩⟩,⟨⟨Z498,(R (R Z4028 u8 8) u72 72),Z498,Z498⟩,⟨(R u85 Z1186 85),Z5408,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2257 108),Z6294,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7084,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z673,Z4540,Z673,Z673⟩,⟨(R u27 Z1396 27),Z5752,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,Z6662,Z2406,Z2406⟩,⟨Z3263,Z7280,Z3263,Z3263⟩⟩,⟨⟨Z763,(R (R Z4777 u8 8) u72 72),Z763,Z763⟩,⟨Z1546,Z5967,Z1546,Z1546⟩,⟨(R u52 Z2649 52),Z6779,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3390,Z7480,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,Z7558,(R u1 Z12 1)⟩,⟨(R Z799 u8 8),(R (R Z4835 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z6018,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2670 52),Z6838,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3793,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u88 Z1032 88),Z5188,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1999 101),Z6177,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u52 Z2864 52),Z6990,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u91 Z557 91),Z4160,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5488,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u37 Z2285 37),(R Z6365 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3138 121),Z7161,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z699,Z4616,Z699,Z699⟩,⟨(R Z1469 u21 21),Z5804,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2467 108),Z6710,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3283,Z7318,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z7725,(R u1 Z37 1)⟩,⟨(R Z852 u21 21),(R (R Z4867 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u88 Z1646 88),Z6044,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2753,Z6884,Z2753,Z2753⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3841,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1125 85) 88),Z5322,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,⟨(R u121 Z2102 121),Z6226,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),Z7036,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z603,Z4296,Z603,Z603⟩,⟨Z1345,Z5570,Z1345,Z1345⟩,⟨Z2339,Z6513,Z2339,Z2339⟩,⟨Z3193,Z7187,Z3193,Z3193⟩⟩,⟨⟨Z715,Z4688,Z715,Z715⟩,⟨Z1511,Z5858,Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z6733,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3311,Z7389,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,Z7835,(R u1 Z89 1)⟩,⟨Z929,(R (R Z4899 u8 8) u72 72),Z929,Z929⟩,⟨(R Z1786 u33 33),Z6100,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2792,Z6911,Z2792,Z2792⟩⟩,⟨⟨Z475,(R (R Z3980 u8 8) u72 72),Z475,Z475⟩,⟨Z1148,Z5377,Z1148,Z1148⟩,⟨(R Z2168 u98 98),Z6273,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2953 57),Z7063,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z643,Z4456,Z643,Z643⟩,⟨(R u91 Z1382 91),Z5732,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,(R Z6582 u99 99),Z2374,Z2374⟩,⟨Z3210,(R Z7239 u99 99),Z3210,Z3210⟩⟩,⟨⟨Z739,(R (R Z4749 u8 8) u72 72),Z739,Z739⟩,⟨Z1531,Z5946,Z1531,Z1531⟩,⟨(R (R Z2591 u98 98) u116 116),Z6761,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3355,Z7441,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z165,Z3716,Z165,Z165⟩,⟨(R u91 Z977 91),Z5138,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),Z6147,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2830,(R Z6937 u99 99),Z2830,Z2830⟩⟩,⟨⟨Z506,(R (R Z4044 u8 8) u72 72),Z506,Z506⟩,⟨(R u85 Z1190 85),Z5412,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2262 108),(R Z6314 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7092,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z677,Z4556,Z677,Z677⟩,⟨(R u27 Z1400 27),Z5772,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,Z6668,Z2427,Z2427⟩,⟨Z3267,Z7285,Z3267,Z3267⟩⟩,⟨⟨Z768,(R (R Z4789 u8 8) u72 72),Z768,Z768⟩,⟨Z1551,Z5972,Z1551,Z1551⟩,⟨(R u52 Z2653 52),Z6788,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3413,Z7487,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7565,(R u65 Z21 65)⟩,⟨Z810,(R (R Z4852 u8 8) u72 72),Z810,Z810⟩,⟨Z1622,Z6024,Z1622,Z1622⟩,⟨(R u37 Z2703 37),(R Z6854 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3813,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5192,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z2045 104),Z6190,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u88 Z2889 88),(R Z7006 u99 99),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z567,Z4184,Z567,Z567⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5494,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2310 101),Z6389,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3149 121),Z7166,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z703,Z4636,Z703,Z703⟩,⟨(R u85 Z1481 85),Z5841,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2471,Z6715,Z2471,Z2471⟩,⟨Z3292,Z7348,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z7732,(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z4886 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u88 Z1650 88),Z6060,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2760,Z6890,Z2760,Z2760⟩⟩,⟨⟨Z429,Z3861,Z429,Z429⟩,⟨(R u85 Z1129 85),Z5340,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2117,Z6233,Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z7042,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4312,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1351,Z5632,Z1351,Z1351⟩,⟨Z2348,Z6522,Z2348,Z2348⟩,⟨Z3198,Z7196,Z3198,Z3198⟩⟩,⟨⟨Z719,Z4704,Z719,Z719⟩,⟨Z1515,Z5862,Z1515,Z1515⟩,⟨Z2537,Z6742,Z2537,Z2537⟩,⟨Z3317,Z7396,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,Z7842,(R u1 Z104 1)⟩,⟨Z933,(R (R Z4903 u8 8) u72 72),Z933,Z933⟩,⟨(R u52 (R u34 Z1821 34) 52),Z6105,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨(R Z2802 u102 102),Z6916,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z482,(R (R Z3996 u8 8) u72 72),Z482,Z482⟩,⟨(R u88 (R u85 Z1176 85) 88),Z5384,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R Z2195 u44 44),Z6282,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2975 121),Z7068,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z660,Z4480,Z660,Z660⟩,⟨(R u91 Z1387 91),Z5737,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2380 u102 102),(R Z6591 u99 99),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3234,Z7246,Z3234,Z3234⟩⟩,⟨⟨Z751,(R (R Z4757 u8 8) u72 72),Z751,Z751⟩,⟨Z1536,Z5956,Z1536,Z1536⟩,⟨(R u52 Z2597 52),Z6765,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3375,(R Z7456 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3742,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z989,Z5162,Z989,Z989⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6158,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2839,Z6944,Z2839,Z2839⟩⟩,⟨⟨Z510,Z4084,Z510,Z510⟩,⟨(R u88 Z1231 88),Z5425,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u108 Z2266 108),Z6328,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3052,Z7122,Z3052,Z3052⟩⟩,⟨⟨Z681,Z4569,Z681,Z681⟩,⟨(R u91 Z1421 91),Z5779,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2432,Z6681,Z2432,Z2432⟩,⟨Z3271,Z7292,Z3271,Z3271⟩⟩,⟨⟨Z773,(R (R Z4800 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1559 27),Z5986,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2657 52),Z6795,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3433,Z7519,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R Z7702 u99 99),(R u65 Z26 65)⟩,⟨Z822,(R (R Z4857 u8 8) u72 72),Z822,Z822⟩,⟨(R Z1631 u24 24),Z6030,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u101 Z2732 101),Z6872,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3820,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1095,Z5292,Z1095,Z1095⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z6212,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨(R u104 Z2899 104),Z7024,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z590 u44 44),Z4228,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5498,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z6394,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3161,Z7173,Z3161,Z3161⟩⟩,⟨⟨Z707,Z4656,Z707,Z707⟩,⟨Z1496,Z5848,Z1496,Z1496⟩,⟨(R u104 Z2475 104),(R Z6722 u99 99),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3300,(R Z7364 u99 99),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3613,(R Z7786 u99 99),(R u34 (R u1 Z45 1) 34)⟩,⟨Z901,(R (R Z4890 u8 8) u72 72),Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6082,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2776 u38 38),Z6898,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3873,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u88 Z1133 88),Z5352,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2140 u44 44),Z6238,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2941 121),Z7050,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4396,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1356,Z5640,Z1356,Z1356⟩,⟨(R Z2354 u38 38),Z6528,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3202,Z7201,Z3202,Z3202⟩⟩,⟨⟨Z723,Z4720,Z723,Z723⟩,⟨Z1519,Z5869,Z1519,Z1519⟩,⟨(R u52 Z2554 52),Z6747,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3326,Z7405,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,Z7852,(R u65 Z125 65)⟩,⟨(R u27 Z941 27),Z5082,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6113,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2806,(R Z6923 u99 99),Z2806,Z2806⟩⟩,⟨⟨Z488,(R (R Z4012 u8 8) u72 72),Z488,Z488⟩,⟨(R u88 Z1181 88),Z5403,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2222 u99 99),Z6287,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2979 121),Z7077,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4520,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1391 91),Z5748,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,(R Z6596 u99 99),Z2388,Z2388⟩,⟨Z3258,(R Z7262 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z755,(R (R Z4765 u8 8) u72 72),Z755,Z755⟩,⟨Z1542,Z5961,Z1542,Z1542⟩,⟨(R (R Z2644 u99 99) u116 116),Z6774,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3382,Z7474,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3747,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u52 Z1004 52),Z5177,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1971 37),Z6164,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2854,Z6954,Z2854,Z2854⟩⟩,⟨⟨(R u27 Z528 27),Z4108,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u88 Z1240 88),Z5448,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u108 Z2270 108),Z6340,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3100 u116 116),Z7127,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z685,Z4584,Z685,Z685⟩,⟨(R u91 Z1425 91),Z5783,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z6686,Z2438,Z2438⟩,⟨Z3275,Z7301,Z3275,Z3275⟩⟩,⟨⟨Z777,(R (R Z4809 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1571 27),(R Z5996 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2661 52),Z6803,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3443,(R Z7534 u99 99),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3469,Z7554,(R u1 Z8 1)⟩,⟨Z790,(R (R Z4831 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1590 91),Z6010,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2666 52),Z6834,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R u88 Z1026 88),Z5184,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6174,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2859,Z6986,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z550 91),Z4149,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5467,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u108 Z2275 108),Z6357,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3132 121),(R Z7144 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z690,Z4604,Z690,Z690⟩,⟨(R u91 Z1430 91),Z5798,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u104 Z2463 104),Z6705,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3280,(R Z7311 u99 99),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,Z7721,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z828 u72 72),(R (R Z4864 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u88 Z1641 88),Z6038,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6881,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3830,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z5309,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u121 Z2093 121),Z6223,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),Z7030,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4280,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1330,Z5506,Z1330,Z1330⟩,⟨Z2332,Z6509,Z2332,Z2332⟩,⟨Z3180,Z7183,Z3180,Z3180⟩⟩,⟨⟨Z712,Z4676,Z712,Z712⟩,⟨Z1507,Z5853,Z1507,Z1507⟩,⟨(R u108 Z2480 108),Z6730,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3305,Z7383,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z7795 u99 99),(R u65 Z67 65)⟩,⟨Z909,(R (R Z4895 u8 8) u72 72),Z909,Z909⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6094,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2784,Z6903,Z2784,Z2784⟩⟩,⟨⟨Z469,Z3887,Z469,Z469⟩,⟨Z1139,Z5370,Z1139,Z1139⟩,⟨(R u108 Z2156 108),(R Z6260 u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2950 57),Z7057,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z639,Z4436,Z639,Z639⟩,⟨(R u91 Z1379 91),Z5661,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,(R Z6577 u99 99),Z2367,Z2367⟩,⟨Z3207,Z7212,Z3207,Z3207⟩⟩,⟨⟨Z732,(R (R Z4736 u8 8) u72 72),Z732,Z732⟩,⟨Z1527,Z5886,Z1527,Z1527⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6755 u99 99),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3351,(R Z7435 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3668,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z967 91),Z5091,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6136 u99 99),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2824,Z6931,Z2824,Z2824⟩⟩,⟨⟨Z499,(R (R Z4032 u8 8) u72 72),Z499,Z499⟩,⟨(R u85 Z1187 85),Z5409,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2258 108),Z6305,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7086 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z674,Z4544,Z674,Z674⟩,⟨(R u27 Z1397 27),Z5768,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2411,Z6664,Z2411,Z2411⟩,⟨Z3264,Z7281,Z3264,Z3264⟩⟩,⟨⟨Z764,(R (R Z4778 u8 8) u72 72),Z764,Z764⟩,⟨Z1547,Z5968,Z1547,Z1547⟩,⟨(R u52 Z2650 52),Z6782,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3403,Z7481,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3483,Z7559,(R u1 Z15 1)⟩,⟨(R Z801 u8 8),(R (R Z4836 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),Z6020,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2672 52),(R Z6850 u99 99),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3799,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1039 u116 116),Z5189,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z2000 101),Z6178,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u52 Z2870 52),Z6991,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u91 Z558 91),Z4164,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,Z5489,Z1254,Z1254⟩,⟨(R u37 Z2291 37),(R Z6366 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),Z7162,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z700,Z4620,Z700,Z700⟩,⟨Z1470,Z5819,Z1470,Z1470⟩,⟨(R u108 Z2468 108),Z6712,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3284,Z7319,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7726,(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z4874 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u88 Z1647 88),Z6046,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2755,Z6885,Z2755,Z2755⟩⟩,⟨⟨(R Z352 u69 69),Z3854,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1126 85),Z5324,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u121 Z2106 121),Z6227,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z7037,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4300,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1347,Z5602,Z1347,Z1347⟩,⟨Z2341,Z6514,Z2341,Z2341⟩,⟨Z3194,Z7188,Z3194,Z3194⟩⟩,⟨⟨Z716,Z4692,Z716,Z716⟩,⟨Z1512,Z5859,Z1512,Z1512⟩,⟨(R u121 Z2519 121),Z6734,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3314,Z7390,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7836,(R u1 Z92 1)⟩,⟨Z930,(R (R Z4900 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1787 u33 33),Z6101,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2794,Z6912,Z2794,Z2794⟩⟩,⟨⟨Z478,(R (R Z3984 u8 8) u72 72),Z478,Z478⟩,⟨(R (R Z1169 u21 21) u24 24),Z5378,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨Z2170,Z6274,Z2170,Z2170⟩,⟨(R u57 Z2956 57),Z7065,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z644,Z4464,Z644,Z644⟩,⟨(R u91 Z1383 91),Z5734,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2376 u102 102),(R Z6583 u99 99),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3211,Z7242,Z3211,Z3211⟩⟩,⟨⟨Z742,(R (R Z4752 u8 8) u72 72),Z742,Z742⟩,⟨Z1533,Z5953,Z1533,Z1533⟩,⟨(R Z2592 u98 98),Z6762,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3359,Z7442,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3718,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z979 91),Z5153,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),Z6148,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2831,Z6940,Z2831,Z2831⟩⟩,⟨⟨Z507,(R (R Z4048 u8 8) u72 72),Z507,Z507⟩,⟨Z1193,Z5414,Z1193,Z1193⟩,⟨(R u108 Z2263 108),(R Z6315 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7093,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z678,Z4560,Z678,Z678⟩,⟨(R u27 Z1401 27),Z5774,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2429,Z6672,Z2429,Z2429⟩,⟨Z3268,Z7286,Z3268,Z3268⟩⟩,⟨⟨Z770,(R (R Z4793 u8 8) u72 72),Z770,Z770⟩,⟨Z1552,Z5973,Z1552,Z1552⟩,⟨(R u52 Z2654 52),Z6790,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3415,(R Z7513 u99 99),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7566,(R u65 Z22 65)⟩,⟨Z813,(R (R Z4853 u8 8) u72 72),Z813,Z813⟩,⟨(R Z1627 u24 24),Z6026,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u37 Z2706 37),(R Z6855 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3814,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5242,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 Z2054 104),(R Z6197 u99 99),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u104 Z2893 104),(R Z7007 u99 99),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z576,Z4204,Z576,Z576⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5495,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z6390,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),Z7170,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨Z1483,Z5843,Z1483,Z1483⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6716,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3293,Z7350,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3596,(R Z7782 u99 99),(R u34 (R u1 Z42 1) 34)⟩,⟨Z883,(R (R Z4887 u8 8) u72 72),Z883,Z883⟩,⟨(R u88 Z1652 88),(R Z6068 u99 99),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2762,(R Z6892 u99 99),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1130 85),Z5341,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u34 Z2122 34),Z6234,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2938 121),(R Z7044 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z608,Z4344,Z608,Z608⟩,⟨Z1353,Z5633,Z1353,Z1353⟩,⟨(R Z2350 u38 38),Z6524,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3199,Z7197,Z3199,Z3199⟩⟩,⟨⟨Z720,Z4708,Z720,Z720⟩,⟨Z1516,Z5863,Z1516,Z1516⟩,⟨Z2541,Z6743,Z2541,Z2541⟩,⟨Z3319,Z7397,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,Z7846,(R u65 Z115 65)⟩,⟨Z934,Z4946,Z934,Z934⟩,⟨(R u34 Z1822 34),Z6106,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2803 u102 102),Z6917,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z483,(R (R Z4000 u8 8) u72 72),Z483,Z483⟩,⟨(R u88 (R u85 Z1177 85) 88),Z5397,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨(R u108 Z2197 108),Z6284,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),Z7071,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4492,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1388 91),Z5741,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2381 u102 102),(R Z6592 u99 99),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3245,Z7247,Z3245,Z3245⟩⟩,⟨⟨Z752,(R (R Z4758 u8 8) u72 72),Z752,Z752⟩,⟨Z1538,Z5957,Z1538,Z1538⟩,⟨(R u52 Z2600 52),Z6768,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3376,(R Z7458 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3743,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z992,Z5174,Z992,Z992⟩,⟨Z1958,Z6160,Z1958,Z1958⟩,⟨Z2840,Z6945,Z2840,Z2840⟩⟩,⟨⟨Z511,Z4088,Z511,Z511⟩,⟨(R u88 Z1232 88),Z5432,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2267 108),Z6329,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3075 u44 44),Z7123,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z682,Z4572,Z682,Z682⟩,⟨(R u91 Z1422 91),Z5780,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2433,Z6682,Z2433,Z2433⟩,⟨Z3272,Z7293,Z3272,Z3272⟩⟩,⟨⟨Z774,(R (R Z4802 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1565 27),Z5988,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2658 52),(R Z6797 u99 99),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3434,Z7520,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R Z7703 u99 99),(R u65 Z27 65)⟩,⟨(R Z824 u72 72),(R (R Z4858 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1632 u24 24),Z6031,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u101 Z2734 101),Z6873,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3821,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1112,Z5293,Z1112,Z1112⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z6214,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨(R u88 Z2900 88),Z7025,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z592,Z4232,Z592,Z592⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5500,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),Z6395,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3172,Z7174,Z3172,Z3172⟩⟩,⟨⟨Z708,Z4660,Z708,Z708⟩,⟨Z1500,Z5849,Z1500,Z1500⟩,⟨(R u104 Z2476 104),Z6725,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3301,(R Z7365 u99 99),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z7788 u99 99),(R u65 Z62 65)⟩,⟨Z905,(R (R Z4891 u8 8) u72 72),Z905,Z905⟩,⟨(R u34 Z1726 34),Z6084,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R Z2777 u38 38),Z6899,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 Z1134 88),Z5357,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z2144 108),Z6250,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2942 121),Z7051,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z612,Z4400,Z612,Z612⟩,⟨Z1358,Z5641,Z1358,Z1358⟩,⟨(R Z2355 u38 38),Z6529,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3203,Z7204,Z3203,Z3203⟩⟩,⟨⟨Z724,Z4724,Z724,Z724⟩,⟨Z1520,Z5870,Z1520,Z1520⟩,⟨(R u52 (R u34 Z2557 34) 52),Z6748,(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3327,Z7406,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z945 27),Z5083,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z6114,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2811,Z6926,Z2811,Z2811⟩⟩,⟨⟨Z491,(R (R Z4016 u8 8) u72 72),Z491,Z491⟩,⟨(R u88 Z1182 88),Z5404,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z2251 108),Z6288,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2980 121),Z7079,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4528,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1392 91),Z5749,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,(R Z6598 u99 99),Z2389,Z2389⟩,⟨Z3259,(R Z7263 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z758,(R (R Z4766 u8 8) u72 72),Z758,Z758⟩,⟨Z1543,Z5962,Z1543,Z1543⟩,⟨(R (R Z2645 u99 99) u116 116),Z6776,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3384,Z7476,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3749,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u52 Z1005 52),Z5178,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1972 37),Z6165,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2855,Z6956,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z531 27),Z4116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u88 Z1242 88),Z5458,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2271 108),Z6341,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3105,(R Z7139 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z686,Z4588,Z686,Z686⟩,⟨(R u91 Z1426 91),Z5785,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,Z6688,Z2439,Z2439⟩,⟨Z3276,Z7302,Z3276,Z3276⟩⟩,⟨⟨Z778,(R (R Z4810 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1580 91),Z6005,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2662 52),Z6804,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3445,(R Z7536 u99 99),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38420 ok38420)
