import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s36713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 9445723839029763080212) (lf 57349)) (node (lf 55528894308389) (lf 1026927928699289640) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530236715013) (lf 7379472332187444281368) (lf 55530236715013) (lf 55530236715013)) (node (lf 7449927751) (lf 135800021008396) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740061028098481635332) (lf 3539285) (lf 120959567364166) (lf 9740061028098481635332)) (node (lf 130304812884133) (lf 1135006071473012788) (lf 130304812884133) (lf 130304812884133)) (node (lf 1827023) (lf 8412670146501176623132) (lf 1827023) (lf 1827023)) (node (lf 17114718383) (lf 990899682174271556) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321931657363) (lf 92368641548328) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543157) (lf 1135023667417153620) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 9150593959243499175976) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 9445723832432693313544) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 810733704162213916) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021045) (lf 1008893187614048286) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664186910) (lf 9298185929530488422446) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9445881521099734106302) (lf 7305577264003856629774) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1138823) (lf 3375401) (lf 140747824168986) (lf 1138823)) (node (lf 8412490009117514285188) (lf 900827139401121836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 6346436651858344083484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121000009) (lf 1112473780288176148) (lf 8121000009) (lf 8121000009))) (node (node (lf 110512261243017) (lf 3342687) (lf 8781532987974186729532) (lf 110512261243017)) (node (lf 130854635823246) (lf 1135009370007896122) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839167571) (lf 9372062967922403770396) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 5460875831733246869512) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 117657408987222) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 1026943873429831776) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 7822257251347178405932) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372081034554964132026) (lf 1062930883167813644) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121508719730843) (lf 1116978478823964700) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 1116987275252531244) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 9298167921729048674362) (lf 1843297) (lf 1843297)) (node (lf 14167680482238421270592) (lf 120955809267726) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 9445804907121590779930) (lf 1409392645)) (node (lf 15503515783) (lf 864786795295408174) (lf 15503515783) (lf 15503515783)) (node (lf 13490512069) (lf 7822194192156302082076) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 11006271524) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014783430647814) (lf 3359091) (lf 8781713137456840015942) (lf 1216014783430647814)) (node (lf 93091568025198314593337364) (lf 1135012668542779456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 7822284265248361283614) (lf 14295916693) (lf 14295916693)) (node (lf 8121131061) (lf 7305604282303086018568) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 711652313336627224) (lf 10268893333) (lf 10268893333)) (node (lf 1126003273486450842) (lf 1144039662764933220) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070875) (lf 8265096202707324796972) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180253) (lf 12616957964) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592731) (lf 954849991749959710) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 1117002668415320136) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 8486511190180933402696) (lf 6913040483) (lf 6913040483)) (node (lf 17249018049) (lf 9445804900524521013262) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 8191345250811324891172) (lf 2617319431)) (node (lf 1342104577880981538) (lf 864790093830291508) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794255) (lf 8486340029205837201436) (lf 1794255) (lf 1794255)) (node (lf 15906676909) (lf 13288529990) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 1515699) (lf 1135017066589290568) (lf 1515699) (lf 1515699)) (node (lf 52232641372183) (lf 9297933724652820332584) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 130851011411976) (lf 16443416757) (lf 16443416757))) (node (node (lf 120407060603027) (lf 1026927927625547800) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738221912093) (lf 1116976280136253464) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218709) (lf 8412526041208705155118) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513899808129212) (lf 999907975236206604) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509797401) (lf 878296496611885096) (lf 6509797401) (lf 6509797401)) (node (lf 106115624304824) (lf 1144050654458658936) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 9298185957018279116896) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 108861583835156) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 90170288537626) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1116999921246863400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 8265006119719660945432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 974860) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9740205152083657170948) (lf 3490135) (lf 140750776959046) (lf 9740205152083657170948)) (node (lf 129754989961380) (lf 864793392365174842) (lf 129754989961380) (lf 129754989961380)) (node (lf 16040714439) (lf 9371909845535072895004) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 1153057309192093790) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516339658901) (lf 107213927612460) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543145) (lf 1008923977362178134) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 9150611973642008690728) (lf 15101239497) (lf 15101239497)) (node (lf 8523833451) (lf 693632409685573644) (lf 8523833451) (lf 8523833451))) (node (node (lf 1946329101) (lf 864776899690758172) (lf 1946329101) (lf 1946329101)) (node (lf 106115557138605) (lf 774711504548495400) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862871) (lf 9371981913024715604014) (lf 140202833862871) (lf 140202833862871)) (node (lf 2105473) (lf 9445399576558056931342) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3244331) (lf 8781496940485470027802) (lf 1204363)) (node (lf 1368103) (lf 1008913530458210348) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 7379454319987958022172) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621361843396968520) (lf 16577101844) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 7379454317793767399558) (lf 3178861) (lf 9445624786226239815748) (lf 7379454317793767399558)) (node (lf 434227) (lf 900827140743299136) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 7379454321087469649950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 6051198663690790535176) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 125353990381668) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 1117015865977405536) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9371783753541599313964) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 846761396367736844) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120958896808090) (lf 1144000076588236828) (lf 120958896808090) (lf 120958896808090)) (node (lf 1564735) (lf 1116988374764159022) (lf 1564735) (lf 1564735)) (node (lf 8657838173) (lf 9150593972437638709312) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002337) (lf 140747018862606) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 120957285662756) (lf 4630683653)) (node (lf 2751766537) (lf 963865987097739310) (lf 2751766537) (lf 2751766537)) (node (lf 13490512009) (lf 9150359765465805717532) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 891802890870874148) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 3539315) (lf 8781713150650979549278) (lf 96217938927759)) (node (lf 103915996881045) (lf 954873081494143048) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804037) (lf 8486403080700132130846) (lf 14832804037) (lf 14832804037)) (node (lf 7852564565) (lf 90169080578056) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 783709907374686232) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026797) (lf 1135033563021803622) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 8265105209906579554348) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 14898937868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999886538786652302) (lf 1008893187278503966) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325087) (lf 1026937272937513044) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 8486529204579442917448) (lf 15772459235) (lf 15772459235)) (node (lf 3195139) (lf 7231817312605183361044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 108864268189756) (lf 10134560903)) (node (lf 1342130966965370914) (lf 954862086377865268) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925315) (lf 7379562406379015110684) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 16577691740) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 2023609) (lf 1144024269602144328) (lf 2023609) (lf 2023609)) (node (lf 14967038163) (lf 9297996775047603634216) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 7305793433487435923464) (lf 974951) (lf 974951))) (node (node (lf 6862900449933387776138) (lf 1116999920173121560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570810925) (lf 783712106733486108) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520916) (lf 8486367060699206123566) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023595583) (lf 1062970465587003404) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 1297089471254331416) (lf 837761898996252712) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 140750441922744) (lf 6346382606463792283672) (lf 140750441922744) (lf 140750441922744)) (node (lf 125909316706469) (lf 9150621013826612281444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260685) (lf 130851816718356) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548883) (lf 3178785) (lf 8781388854094412939290) (lf 548883)) (node (lf 99517413531813) (lf 1144021519011135528) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 9150611964845915668504) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720617126) (lf 135804450734092) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 110512261111943) (lf 3277149) (lf 140752253354076) (lf 110512261111943)) (node (lf 4228243471) (lf 954870335869190202) (lf 4228243471) (lf 4228243471)) (node (lf 16040714383) (lf 9298167905236374257692) (lf 16040714383) (lf 16040714383)) (node (lf 2105581) (lf 9126903816) (lf 2105581) (lf 2105581))) (node (node (lf 6641530511650192507012) (lf 107214464483380) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639529) (lf 1035945575126450262) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 7379481350381815316524) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 693635708220506124) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361933) (lf 954848892238331932) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472877) (lf 1144006673993547816) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612319) (lf 8265006135112823734324) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808609) (lf 90169483231246) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597587) (lf 3375413) (lf 8707755000186771390490) (lf 1597587)) (node (lf 11342766243) (lf 1116987274916986924) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 8486258964412544385052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 1112510064172433428) (lf 1925227) (lf 1925227))) (node (node (lf 1206988891270258692) (lf 3309933) (lf 8707863109667572662340) (lf 1206988891270258692)) (node (lf 1482931) (lf 1008911878976176192) (lf 1482931) (lf 1482931)) (node (lf 51132995510293) (lf 8264916051025648255006) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 7305577260705321746440) (lf 2056371) (lf 2056371))) (node (node (lf 14429708439) (lf 136349106659448) (lf 14429708439) (lf 14429708439)) (node (lf 67624193450011) (lf 1144037463741677664) (lf 67624193450011) (lf 67624193450011)) (node (lf 8255168603) (lf 9298023798844391161900) (lf 8255168603) (lf 8255168603)) (node (lf 68727329366109) (lf 1062934181702746124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6375596059) (lf 783713205909569566) (lf 6375596059) (lf 6375596059)) (node (lf 8523358271) (lf 1116994971833925690) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490653) (lf 9298276011418640646208) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249067201) (lf 8707745986390446866446) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 140748495257636) (lf 13221568645)) (node (lf 101716168319113) (lf 1035923581135798318) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646729) (lf 8264925057125391384604) (lf 1646729) (lf 1646729)) (node (lf 1639370194860933164) (lf 12617441340) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7600842271574581174410) (lf 3424633) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 6936804533563976614036) (lf 1008916277022687304) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 7084324435803647606824) (lf 14295802005) (lf 14295802005)) (node (lf 16712114405) (lf 8191093033839028895752) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 900803497686532120) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504349) (lf 1135043458626453624) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556701) (lf 9298167914032467279916) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 882808885621522444) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140077751713934) (lf 1035914785042776094) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 1144031962760986710) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 9371981927318366765128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3416479) (lf 8781343814799604269076) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 130854501072956) (lf 11208351879)) (node (lf 7315234853) (lf 1008905279020490804) (lf 7315234853) (lf 7315234853)) (node (lf 1053962173398139018) (lf 9298023790048298139676) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 13503516619794991923246) (lf 15972810803) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46731190542357) (lf 3309953) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564839) (lf 1008922877850550356) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 8412616109902717845544) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 8781532959386884407304) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539877081226) (lf 1144021517937393688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95509714830349899919622172) (lf 954848892573876252) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1135030266232471708) (lf 9150485876150976970798) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 115457138711701987074490430) (lf 1071978764487606284) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 303139) (lf 900827139132686376) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9150287705672744402968) (lf 680003) (lf 680003)) (node (lf 134705543946405) (lf 9127223304) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3326241) (lf 120956614574106) (lf 1138821)) (node (lf 125906229502117) (lf 878304193461829676) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 8264852999531353325596) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040425) (lf 9529876494) (lf 6913040425) (lf 6913040425))) (node (node (lf 110511187370117) (lf 3211615) (lf 130857722298476) (lf 110511187370117)) (node (lf 131404458745999) (lf 1026927929907249210) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101141137) (lf 9371972895929856196636) (lf 15101141137) (lf 15101141137)) (node (lf 1007699) (lf 999873890375270408) (lf 1007699) (lf 1007699))) (node (node (lf 7822230220957683957892) (lf 107215269789760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 1135024766928781398) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 7084360466799689891884) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 882786895388639244) (lf 17114816731) (lf 17114816731))) (node (node (lf 51131384569877) (lf 1026906486276390940) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905971869) (lf 954857688666898476) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 8265006138411358617658) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590849) (lf 8707601871202370748430) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 872488965) (lf 3522869) (lf 9445723842328297963546) (lf 872488965)) (node (lf 11745419427) (lf 1144008872681259052) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 6641602571436743295004) (lf 40136939708425) (lf 40136939708425)) (node (lf 909419) (lf 882803943590625306) (lf 909419) (lf 909419))) (node (node (lf 1206988891270258692) (lf 3285391) (lf 9445804930211334963268) (lf 1206988891270258692)) (node (lf 1482805) (lf 1035933476740448320) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 7379481342685233922078) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 8781316786604770230280) (lf 2007157) (lf 2007157))) (node (node (lf 1677910025) (lf 139647641542782) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393243) (lf 1117018065000661092) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846135515) (lf 8486403088396713525292) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672121417788) (lf 882795691481792524) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915343) (lf 864777999202385950) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 1135012668878323776) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 9298113886230101524552) (lf 1843421) (lf 1843421)) (node (lf 17249050849) (lf 9445624756539425865742) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 882795696851320965) (lf 3195205) (lf 8117450188125295378468) (lf 882795696851320965)) (node (lf 101166412513416) (lf 1135002772938129454) (lf 101166412513416) (lf 101166412513416)) (node (lf 876611) (lf 7084360458003596869660) (lf 876611) (lf 876611)) (node (lf 15906726117) (lf 13154312260) (lf 15906726117) (lf 15906726117))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 1035937874786959432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206549) (lf 8264916056523206393896) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 108860778528776) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404369013426501156891) (lf 963853892469833752) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860061) (lf 1144052856904466556) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441811996) (lf 9371972904725949218860) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104127525053) (lf 999906875724562444) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362330137) (lf 1134993976845107230) (lf 4362330137) (lf 4362330137)) (node (lf 8657575997) (lf 1135030261064368224) (lf 8657575997) (lf 8657575997)) (node (lf 7852630117) (lf 8412724220483030745172) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 8117306064141126238228) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 122058944790596) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 1035926879670681652) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 8486403079600620503068) (lf 7449862223) (lf 7449862223)) (node (lf 17114718443) (lf 17180917879) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980732527781374738436) (lf 85771571781660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023591) (lf 1035944475614822484) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 9371846801737359360040) (lf 16711868629) (lf 16711868629)) (node (lf 17249018101) (lf 8781541966586139164680) (lf 17249018101) (lf 17249018101))) (node (node (lf 4093878299) (lf 878294296783290396) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187741) (lf 1116978479159509020) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701855) (lf 8412724199592309817390) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358756543) (lf 5682263785514463297550) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 963877533915988008) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8412471985918548705304) (lf 1728707) (lf 1728707)) (node (lf 1099004218327990436) (lf 1112510063367127048) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326223) (lf 8707754996888236507156) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 8707863083279293595668) (lf 155653)) (node (lf 55528894341157) (lf 1035920282600914984) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910847266882) (lf 8264916047727113371672) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 61029808136231) (lf 135800692178956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205143286557491204) (lf 3359063) (lf 122059079008326) (lf 9740205143286557491204)) (node (lf 12617883812) (lf 1135014320561684532) (lf 12617883812) (lf 12617883812)) (node (lf 1958095) (lf 9150539909450900865052) (lf 1958095) (lf 1958095)) (node (lf 131407411994799) (lf 1112511168515915868) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516071190675) (lf 92368640958504) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639465) (lf 1144030862913814612) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 9298167911833444024360) (lf 16711868617) (lf 16711868617)) (node (lf 8523849851) (lf 8707863076682223829000) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537051025421) (lf 878300893853155356) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399599773) (lf 1116979578671136798) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664121374) (lf 9371972905825460846638) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099733975230) (lf 8117234003248553295886) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1204359) (lf 3457321) (lf 7231970438291049119770) (lf 1204359)) (node (lf 8412526037914533249156) (lf 954857688331354156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 6420223628153316507676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8120999977) (lf 9932529684) (lf 8120999977) (lf 8120999977))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 9445615774628938547260) (lf 7379382255801213173892)) (node (lf 1071961176664227982) (lf 1135014320964337722) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 9372080982320913285148) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 78074452492296) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 117660831580246) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 1035951068926492768) (lf 12416524441) (lf 12416524441)) (node (lf 1117010369560772760) (lf 8412553061706957799468) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2072701) (lf 1071938082556772364) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 1116999920441557020) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401632412) (lf 1135001673762045996) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329693) (lf 8265042170506912530496) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680481138641207360) (lf 122055320911886) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 103365099356196) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 900815592314437678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 110514274869385) (lf 8264916049926136627228) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943843) (lf 12013830180) (lf 16040943843) (lf 16040943843))) (node (node (lf 1216014783430770703) (lf 3391859) (lf 8707863122861712195676) (lf 1216014783430770703)) (node (lf 93091568007182266614972436) (lf 1135014321366990912) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330785989) (lf 8265006123018195828766) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566565) (lf 8117261021547782684680) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893321) (lf 756688309610414104) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078618) (lf 1117019160754192486) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14698569883) (lf 9150539918246993887276) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180221) (lf 13153894412) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218043535) (lf 954870333990141982) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 1135017066924834888) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 9150593976835685220424) (lf 7181475939) (lf 7181475939)) (node (lf 17248821441) (lf 6051225691885624573972) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 8707854084876131860516) (lf 4764803079)) (node (lf 1342130966160048162) (lf 878307492533633076) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925327) (lf 9150422815860589019164) (lf 1925327) (lf 1925327)) (node (lf 16980484269) (lf 16577511494) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 1135017070347386952) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 9371720700947792756776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 140746616209416) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407194820755) (lf 1035911486507892760) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311917) (lf 711654512695427100) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890928797) (lf 8486313017503677579310) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872510601273245884) (lf 1062958370958917644) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6510092317) (lf 783718703467708456) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 1144052853481914492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930162274341) (lf 9298276029010826690656) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178765) (lf 120956211920916) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 6936714446720102334490) (lf 286727)) (node (lf 99517145063587) (lf 1134999474403246120) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377215173) (lf 8265042148516679974936) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846534) (lf 2023436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 84122371432583) (lf 3178845) (lf 122060555403356) (lf 84122371432583)) (node (lf 129754989961380) (lf 878307492936286266) (lf 129754989961380) (lf 129754989961380)) (node (lf 13893165199) (lf 8412724189696705167388) (lf 13893165199) (lf 13893165199)) (node (lf 17248936173) (lf 666607512983797768) (lf 17248936173) (lf 17248936173))) (node (node (lf 117108525703317) (lf 95667176431662) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543129) (lf 1026938372113596502) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 9150620980841263448104) (lf 16711950549) (lf 16711950549)) (node (lf 8523833403) (lf 9529573388) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878293) (lf 878307490923020316) (lf 4093878293) (lf 4093878293)) (node (lf 106115557138589) (lf 783718703803252776) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025162911) (lf 7084387492795500675124) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023841401) (lf 84671925010446) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335435) (lf 3309867) (lf 8117450182627737239578) (lf 1335435)) (node (lf 3154452519) (lf 1026927928967725100) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 7822176177757792567324) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621361843396968488) (lf 882803943187972116) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 7379454317793767399556) (lf 3195245) (lf 8191345268403510935620) (lf 7379454317793767399556)) (node (lf 483379) (lf 954868683447631936) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 7379472335485979164702) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 81372987424776) (lf 2023603) (lf 2023603))) (node (node (lf 10268893319) (lf 125357412974692) (lf 10268893319) (lf 10268893319)) (node (lf 4228358203) (lf 1135030260728823904) (lf 4228358203) (lf 4228358203)) (node (lf 6376104027) (lf 7379562415175108132908) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492573) (lf 882790193923571724) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120958896808084) (lf 1144021518205829148) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592315) (lf 1144009972528431150) (lf 4362592315) (lf 4362592315)) (node (lf 1585337444088922204) (lf 9298167925027583557696) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304359002305) (lf 7231970431693979353102) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630814725) (lf 3309885) (lf 122056797306916) (lf 4630814725)) (node (lf 3825541129) (lf 1008901983371526190) (lf 3825541129) (lf 3825541129)) (node (lf 1646789) (lf 9297933718055750565916) (lf 1646789) (lf 1646789)) (node (lf 68726792478765) (lf 999889283538378788) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 6420178585566483398790) (lf 3252619) (lf 9445795937305731367006) (lf 6420178585566483398790)) (node (lf 134702859460773) (lf 954873085252239432) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443482325) (lf 9371846796239801221150) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 7231862342004387381256) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393353) (lf 810731505138958360) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026781) (lf 1144040758518464614) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057749) (lf 9150548925446248644652) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 15838576652) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999903581552459926) (lf 1008913529518686238) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 1117009265485086804) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 9150611991234194735176) (lf 15369789603) (lf 15369789603)) (node (lf 3227907) (lf 8117261028144852451348) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 120958896275516) (lf 11208302727)) (node (lf 1417261) (lf 954870335466537012) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 8265006121918684200988) (lf 1925339) (lf 1925339)) (node (lf 69826438324271) (lf 14898937907) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 963886877818667092) (lf 1564851) (lf 1564851)) (node (lf 14430134471) (lf 7379562412976084877352) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 8117450172732132589576) (lf 974935) (lf 974935))) (node (node (lf 8043492070650799079562) (lf 1134990678310223896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 837755302262030364) (lf 68723570810909) (lf 68723570810909)) (node (lf 1008927827197329564) (lf 8265042160611307880494) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138711704186634747998) (lf 1071977664975962124) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1297089473536049180) (lf 864783496760524840) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 140750441906360) (lf 7084252369413516525592) (lf 140750441906360) (lf 140750441906360)) (node (lf 134706081079493) (lf 9372081021903331885156) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293453) (lf 140747421515796) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548899) (lf 3211553) (lf 103364428267546) (lf 548899)) (node (lf 125905692598437) (lf 810742500255236140) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 7084261378811794538524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 135804584968204) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84122371432581) (lf 3293533) (lf 129757271130206) (lf 84122371432581)) (node (lf 7449468943) (lf 963872584167505978) (lf 7449468943) (lf 7449468943)) (node (lf 1695945) (lf 9371954881531346681884) (lf 1695945) (lf 1695945)) (node (lf 17181819116) (lf 846751500762972168) (lf 17181819116) (lf 17181819116))) (node (node (lf 7822122132367603810436) (lf 102264246198330) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639513) (lf 1117010364661170262) (lf 8120639513) (lf 8120639513)) (node (lf 16711852185) (lf 8486285994806401679404) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 738671705165299724) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241624093) (lf 954870333855924252) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472861) (lf 837764098355052588) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699579551) (lf 9298023803242437673012) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808577) (lf 7231862345302922264590) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597603) (lf 3391797) (lf 8191345245313766752282) (lf 1597603)) (node (lf 11745435815) (lf 1116999921515298860) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 9150341751067296202780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 999880487445356564) (lf 7449976939) (lf 7449976939))) (node (node (lf 147336437276676) (lf 3342701) (lf 8781650085962545086532) (lf 147336437276676)) (node (lf 1532083) (lf 1008913531800387648) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879364) (lf 8412490003615593103390) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859795) (lf 8117233999950018412552) (lf 1859795) (lf 1859795))) (node (node (lf 14429642887) (lf 136352529252472) (lf 14429642887) (lf 14429642887)) (node (lf 8254873627) (lf 1035953267949748324) (lf 8254873627) (lf 8254873627)) (node (lf 6376087579) (lf 7896107278036934131756) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 1153006175592333324) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375596055) (lf 810734803673841694) (lf 6375596055) (lf 6375596055)) (node (lf 4228341807) (lf 1135009370343440442) (lf 4228341807) (lf 4228341807)) (node (lf 1843423) (lf 9372062987713613070400) (lf 1843423) (lf 1843423)) (node (lf 141304358772929) (lf 9445615749340171108366) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 7231970443788607258660) (lf 11074183301)) (node (lf 828755251310133384) (lf 1035935128356700206) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 745551) (lf 9150368772665060474908) (lf 745551) (lf 745551)) (node (lf 1639378441399517228) (lf 16577429564) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857885867424759972) (lf 1008916280780783688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 7379472340983537303592) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 8707601867903835865096) (lf 16712114389) (lf 16712114389))) (node (node (lf 50031738724379) (lf 900827138058944536) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860085) (lf 1144050654123114616) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669852) (lf 9371954890327439704108) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527069) (lf 990895278289027084) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2080612377) (lf 1035935127282958366) (lf 2080612377) (lf 2080612377)) (node (lf 9371810785588751483038) (lf 1026943870007279712) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1876069) (lf 9298276015816687157320) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 90169885884436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 140750105870396) (lf 13355835527)) (node (lf 4094009357) (lf 1008913530995081268) (lf 4094009357) (lf 4094009357)) (node (lf 6375989319) (lf 7822320292945868685340) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 15973376110) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46732801155093) (lf 86870747275294) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564823) (lf 1026937272601968724) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 8486403086197690269736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 9445615746041636225032) (lf 2023639) (lf 2023639))) (node (node (lf 1286173) (lf 711654512359882780) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 1008892088102420508) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 9298059828740921819182) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1153043558988234764) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11208532131) (lf 954855489308098600) (lf 11208532131) (lf 11208532131)) (node (lf 811075) (lf 6346391613663047041048) (lf 811075) (lf 811075)) (node (lf 1099008066820260036) (lf 12013600776) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244303) (lf 8117450179329202356244) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 122056126218266) (lf 1204357)) (node (lf 125906229436549) (lf 864785695783780396) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848834) (lf 8412426952121298173980) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016393) (lf 12013649934) (lf 8121016393) (lf 8121016393))) (node (node (lf 92919001391241) (lf 3277151) (lf 140753327095916) (lf 92919001391241)) (node (lf 104465350049934) (lf 1035930178205564986) (lf 104465350049934) (lf 104465350049934)) (node (lf 1646737) (lf 9150620974244193681436) (lf 1646737) (lf 1646737)) (node (lf 111830139851395718072385586) (lf 1062924286097981448) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309060) (lf 109960827592776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 1144031962425442390) (lf 16711622837) (lf 16711622837)) (node (lf 16711753881) (lf 8412526040109193527340) (lf 16711753881) (lf 16711753881)) (node (lf 17114816699) (lf 891794094777597964) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569869) (lf 1026927927893983260) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 963864887921655852) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161129118) (lf 9298023806540972556346) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889394241) (lf 103363622961166) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 8781650062872800903194) (lf 1409359877)) (node (lf 15503515811) (lf 1144021519279570988) (lf 15503515811) (lf 15503515811)) (node (lf 4899528713) (lf 6862963500321660567580) (lf 4899528713) (lf 4899528713)) (node (lf 876643) (lf 990890334647713818) (lf 876643) (lf 876643))) (node (node (lf 1171471) (lf 3309935) (lf 8707854103567829532742) (lf 1171471)) (node (lf 33538930286613) (lf 1035935129564659776) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308438262509764628) (lf 8412499010814847860766) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389599349) (lf 84671522357256) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893641) (lf 139651064135806) (lf 1677893641) (lf 1677893641)) (node (lf 855787295844221082) (lf 1135032459752079460) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853147) (lf 9298059827641410191404) (lf 14832853147) (lf 14832853147)) (node (lf 114852565098911132447113276) (lf 990882084149297164) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87421577519247) (lf 878307491057238046) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341871) (lf 1144019868133081152) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 9371900862525073948744) (lf 17248821469) (lf 17248821469)) (node (lf 17249050817) (lf 8781641049076476379150) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3227973) (lf 8191237164420267802660) (lf 1105927)) (node (lf 101166412497032) (lf 1135014320159031342) (lf 101166412497032) (lf 101166412497032)) (node (lf 876635) (lf 9297969746852769595420) (lf 876635) (lf 876635)) (node (lf 16980484331) (lf 16577495108) (lf 16980484331) (lf 16980484331))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 466967) (lf 1035937878545055816) (lf 466967) (lf 466967)) (node (lf 134704470204565) (lf 8412490009113151242280) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 120955406614536) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426366930962) (lf 1008889888743620632) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977645) (lf 774702708455473176) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890978005) (lf 9298276000423524368428) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513900345131228) (lf 1062957271447273484) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509813785) (lf 1144001176099864606) (lf 6509813785) (lf 6509813785)) (node (lf 11806492703664705601592) (lf 1144037460319125600) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 8486511196778003169364) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 8191093040436098662420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3391829) (lf 129755526299716) (lf 1122313)) (node (lf 59927477723173) (lf 1035935128759353396) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989263) (lf 9150485866255372320796) (lf 6375989263) (lf 6375989263)) (node (lf 17114718439) (lf 17181892736) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371656237074) (lf 107212853870620) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2023575) (lf 1117009265149542484) (lf 2023575) (lf 2023575)) (node (lf 14430150809) (lf 8265096200508301541416) (lf 14430150809) (lf 14430150809)) (node (lf 16712114361) (lf 8191345235418162102280) (lf 16712114361) (lf 16712114361))) (node (node (lf 6241361947) (lf 774704907143184412) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472891) (lf 1134992877669023772) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 8486511175887282241582) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 6051198666989325418510) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 29139809902627) (lf 1008898684836642856) (lf 29139809902627) (lf 29139809902627)) (node (lf 1859779) (lf 9150341748868272947224) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 999873890375589896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227925) (lf 8191345242015231868948) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 8781650059574266019860) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1035935127954047016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953868501719538221060) (lf 8412490000317058220056) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143526599) (lf 417804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9740205152082650513412) (lf 3408215) (lf 129755660517446) (lf 9740205152082650513412)) (node (lf 15839109284) (lf 1144013270727770164) (lf 15839109284) (lf 15839109284)) (node (lf 1695887) (lf 9298113862040845713436) (lf 1695887) (lf 1695887)) (node (lf 140203773485231) (lf 1062971569863491678) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339626131) (lf 107213659177000) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 1144030866671910996) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 9371954888128416448552) (lf 14430052505) (lf 14430052505)) (node (lf 8389615723) (lf 8781650052977196253192) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237069837) (lf 837755301926486044) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021037) (lf 1134993977180651550) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424395685918) (lf 9150620984139798331438) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445881518900173848766) (lf 8707529813608332689422) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335431) (lf 3162411) (lf 8117414153830718210074) (lf 1335431)) (node (lf 8412526040113556504708) (lf 954870334929666092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 6862945485923151052828) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778593321) (lf 12013699092) (lf 6778593321) (lf 6778593321))) (node (node (lf 7379454313395251101828) (lf 3514795) (lf 8781641074365243818044) (lf 7379454313395251101828)) (node (lf 1071961176664227982) (lf 1144021520219095098) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 6346436652957855711262) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 7305550239107557474312) (lf 2007219) (lf 2007219))) (node (node (lf 5838659591) (lf 123154967126112) (lf 5838659591) (lf 5838659591)) (node (lf 16711622825) (lf 1035951072684589152) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253129368) (lf 9150422824656682041388) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889607277) (lf 1153002877057400844) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 103364630364308) (lf 1134992877333479452) (lf 103364630364308) (lf 103364630364308)) (node (lf 9298010295745849426076) (lf 1144008873016803372) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510338141) (lf 8486403099391829803072) (lf 6510338141) (lf 6510338141)) (node (lf 141304359002361) (lf 129751902421006) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 107763145932836) (lf 4630618117)) (node (lf 1384489) (lf 900827139535339566) (lf 1384489) (lf 1384489)) (node (lf 1646791) (lf 8412490002516081475612) (lf 1646791) (lf 1646791)) (node (lf 16846282987) (lf 882803944261713956) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105864873598982) (lf 3424627) (lf 8781650099156684619868) (lf 9961593105864873598982)) (node (lf 103916265447573) (lf 1144019867797536832) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785941) (lf 8412580075608140677150) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 8191047997842755108872) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094446217) (lf 878294296514854936) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 1117019164512288870) (lf 1548349) (lf 1548349)) (node (lf 16846119067) (lf 9298113870836938735660) (lf 16846119067) (lf 16846119067)) (node (lf 139105067049149) (lf 13288128524) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365592719) (lf 963857191004717086) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 1144024266179592264) (lf 17114341567) (lf 17114341567)) (node (lf 7181492323) (lf 9298167929425630068808) (lf 7181492323) (lf 7181492323)) (node (lf 9482770506747171569856) (lf 84672327663636) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 9445795905419894161444) (lf 4764852231)) (node (lf 1342130966965370924) (lf 900818890849321012) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695883) (lf 9297996768450533867548) (lf 1695883) (lf 1695883)) (node (lf 139104127590573) (lf 14764703795) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 1515687) (lf 1144024265844047944) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 8486285992607378423848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 7305757404690416893960) (lf 991351) (lf 991351))) (node (node (lf 120409073901723) (lf 1035935126880305176) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311901) (lf 756690508969213980) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218653) (lf 7379562416274619760686) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089087) (lf 1153030364848504844) (lf 2089087) (lf 2089087))) (node (node (lf 6510092313) (lf 810740301231980584) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231151800) (lf 5829873772398985314328) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497681093) (lf 9372063005305799114848) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195149) (lf 122055723565076) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548871) (lf 3293467) (lf 8117306067439661121562) (lf 548871)) (node (lf 99517413499043) (lf 1135014319756378152) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276696404162) (lf 9371846792941266337816) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720846502) (lf 135802839924748) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 92919001325703) (lf 3195229) (lf 129757136912476) (lf 92919001325703)) (node (lf 1433647) (lf 900822189384204346) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8486511165991677591580) (lf 16040845519) (lf 16040845519)) (node (lf 1958125) (lf 693629111150673928) (lf 1958125) (lf 1958125))) (node (node (lf 99516071190661) (lf 107214061830190) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120705081) (lf 1026938375871692886) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 9298275998224501112872) (lf 15101239449) (lf 15101239449)) (node (lf 8255266875) (lf 882783596853706764) (lf 8255266875) (lf 8255266875))) (node (node (lf 6241361941) (lf 900805696709787676) (lf 6241361941) (lf 6241361941)) (node (lf 139101174472885) (lf 837761899331797032) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 8264979113515059462196) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841377) (lf 7231817309306648477710) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597579) (lf 3326251) (lf 8191237158922709663770) (lf 1597579)) (node (lf 6912548903) (lf 1035922481624170540) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 8264898035527627112476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621351947657871400) (lf 1112496870032703508) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1171595) (lf 3244397) (lf 8707854102468317904964) (lf 1171595)) (node (lf 417827) (lf 954870336271843392) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 7822194193255813709854) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 6936642379230459625480) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 126453502009446) (lf 14429659287) (lf 14429659287)) (node (lf 4094124059) (lf 1135030264486920288) (lf 4094124059) (lf 4094124059)) (node (lf 8255152219) (lf 8412580083304722071596) (lf 8255152219) (lf 8255152219)) (node (lf 70926889492541) (lf 990876586591076364) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1302559) (lf 756691608145297438) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 900818891184865332) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 9371954901322555981888) (lf 15101321437) (lf 15101321437)) (node (lf 17249067257) (lf 7305793436785970806798) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 129753378816036) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 1008913530592428078) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490495625) (lf 9371720694350722990108) (lf 13490495625) (lf 13490495625)) (node (lf 68726792429613) (lf 12616958003) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7600770206283894702214) (lf 3375481) (lf 9445804944504986124382) (lf 7600770206283894702214)) (node (lf 134702859460757) (lf 963880280748900424) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832803989) (lf 9371954882630858309662) (lf 14832803989) (lf 14832803989)) (node (lf 7852433461) (lf 7305649318299359805448) (lf 7852433461) (lf 7852433461))) (node (node (lf 828746454143238280) (lf 864774700667502616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311931) (lf 1144040762276560998) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767837) (lf 9371909854331165917228) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 15972810764) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459918) (lf 1026907585788018718) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 1135023663994601556) (lf 12819226783) (lf 12819226783)) (node (lf 15772475619) (lf 9371972920119112007752) (lf 15772475619) (lf 15772475619)) (node (lf 3252619) (lf 8191048004439824875540) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 122058407919676) (lf 13355786375)) (node (lf 4094009381) (lf 963869285632622644) (lf 4094009381) (lf 4094009381)) (node (lf 1794187) (lf 8412580074508629049372) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 15839158380) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 1466535) (lf 963886881576763476) (lf 1466535) (lf 1466535)) (node (lf 14967038151) (lf 8486367057400671240232) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 8191237149027105013768) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539944263818) (lf 1135014318682636312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570745373) (lf 864776900026302492) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520860) (lf 8412616113201252728878) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138711704186634747966) (lf 1153042459476590604) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1297089473536032792) (lf 878307491728326696) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 565315) (lf 7379400274593406222360) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 9372081032898448162936) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326221) (lf 7231970434992514236436) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 9518817198302440767492) (lf 3244321) (lf 107762474844186) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 878300894926897196) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 7379409283991684235292) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121016421) (lf 129754385448972) (lf 8121016421) (lf 8121016421))) (node (node (lf 92918464454789) (lf 3342685) (lf 130856782774366) (lf 92918464454789)) (node (lf 11142328850567594819598) (lf 1008908580441292858) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695889) (lf 9150611967044938924060) (lf 1695889) (lf 1695889)) (node (lf 1007733) (lf 891787497707765768) (lf 1007733) (lf 1007733))) (node (node (lf 7822230220957885309074) (lf 107214867136570) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 1117010368419266646) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 9150368781461153497132) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 9932275724) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 1008892087766876188) (lf 33537050976269) (lf 33537050976269)) (node (lf 103915996946589) (lf 864785696119324716) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 9371846808334429126708) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023611969) (lf 7305649321597894688782) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 8707854079378573721626) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 1135001673426501676) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 9297915703657241051164) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 10335182874) (lf 893035) (lf 893035))) (node (node (lf 147337511018500) (lf 3211631) (lf 8781713136357328388164) (lf 147337511018500)) (node (lf 1466531) (lf 1026926277485690944) (lf 1466531) (lf 1466531)) (node (lf 12544200348022960848916) (lf 9150359766565317345310) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1859763) (lf 8191020976244990836744) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 138548129915004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 1035953271707844708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967087323) (lf 8265042159511796252716) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419772) (lf 11006148620) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6375596047) (lf 878300893987373086) (lf 6375596047) (lf 6375596047)) (node (lf 4228341791) (lf 1008911879311720512) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 9372081002112122585152) (lf 17248821471) (lf 17248821471)) (node (lf 17249050873) (lf 8707754993589701623822) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 7305757420083579682852) (lf 13221666949)) (node (lf 101166412513444) (lf 1116988374428614702) (lf 101166412513444) (lf 101166412513444)) (node (lf 876623) (lf 9371729701549977747484) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 13153894451) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956873) (lf 3473785) (lf 9731956873) (lf 9731956873)) (node (lf 9002857885867424759956) (lf 1026930675532202056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 7822194198753371848744) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114357) (lf 103363220307976) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404224882845128286226) (lf 954846693215076376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064438813) (lf 1144050657881211000) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441861148) (lf 8486529189186280128556) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 1071960072789655564) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362330141) (lf 1116979578335592478) (lf 4362330141) (lf 4362330141)) (node (lf 1581121) (lf 1035951069262037088) (lf 1581121) (lf 1581121)) (node (lf 6778806341) (lf 9372062992111659581512) (lf 6778806341) (lf 6778806341)) (node (lf 3514795) (lf 6936714443421567451156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 108864805060676) (lf 13355901063)) (node (lf 7315365933) (lf 1026919680415924276) (lf 7315365933) (lf 7315365933)) (node (lf 7449731143) (lf 8265042150715703230492) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 17180917811) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801187861) (lf 83572548526104) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023615) (lf 1026937276360065108) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 9150485872852442087464) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 8117459179931387346952) (lf 2039929) (lf 2039929))) (node (node (lf 1946378261) (lf 878288799225069596) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187765) (lf 1026906486611935260) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701911) (lf 9371846805035894243374) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 1071986461069115404) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15235063971) (lf 954870334661230632) (lf 15235063971) (lf 15235063971)) (node (lf 1614019) (lf 8264852997332330070040) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260004) (lf 16577003528) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260687) (lf 8707745989688981749780) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 129752707727386) (lf 1335429)) (node (lf 6641602578041397330052) (lf 878307491996762156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 9150296715071022415900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016361) (lf 16577052686) (lf 8121016361) (lf 8121016361))) (node (node (lf 110511187435657) (lf 3293535) (lf 140753461313646) (lf 110511187435657)) (node (lf 130854635823270) (lf 1116994971498381370) (lf 130854635823270) (lf 130854635823270)) (node (lf 1843345) (lf 9298194926834138529820) (lf 1843345) (lf 1843345)) (node (lf 2023669) (lf 1071931485486940168) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 109964250185800) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 1144031966183538774) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227720) (lf 9297969755648862617644) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16846250171) (lf 990873288056143884) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 1035913685531148316) (lf 103914386186389) (lf 103914386186389)) (node (lf 7084401006900703232156) (lf 1008900884195442732) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918370892693662) (lf 8486403096093294919738) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926620958785) (lf 107761669537806) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 9445732849527552720922) (lf 2483101701)) (node (lf 11745419399) (lf 878300895061114926) (lf 11745419399) (lf 11745419399)) (node (lf 4899512329) (lf 7084324429206577840156) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 999883785980239898) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750407) (lf 3342703) (lf 8781641079862801956934) (lf 25840603750407)) (node (lf 33538661720085) (lf 1116998270033264704) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832804051) (lf 8486285987109820284958) (lf 14832804051) (lf 14832804051)) (node (lf 8121131109) (lf 6936669400828223897608) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410057) (lf 702645114081869848) (lf 3825410057) (lf 3825410057)) (node (lf 1126004373065261234) (lf 1135032463510175844) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070931) (lf 9371846803936382615596) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792886373586534460) (lf 1062939679260966924) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014032031887) (lf 900806796221415454) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 1008916277358231624) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 9371909869724328706120) (lf 17248821469) (lf 17248821469)) (node (lf 141304224555201) (lf 8781713106670514438158) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 9445615761434799013924) (lf 1006706695)) (node (lf 3959808045) (lf 1144009972192886830) (lf 3959808045) (lf 3959808045)) (node (lf 1486246157188972610) (lf 7084387479601361141788) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906726061) (lf 13288128563) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 516119) (lf 1117002668079775816) (lf 516119) (lf 516119)) (node (lf 9003002017000365523092) (lf 8486276985408123666472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 122054918258696) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008792731) (lf 1008913529116033048) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977629) (lf 900803498022076440) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733455517) (lf 9372062976718496792620) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131196) (lf 1071964470836232204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6510092319) (lf 1144021518340046878) (lf 6510092319) (lf 6510092319)) (node (lf 141300197744829) (lf 1135032460087623780) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315693605) (lf 9298185950421209350228) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 103364025614356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134925950983) (lf 3424597) (lf 130855037943876) (lf 40134925950983)) (node (lf 59926403915789) (lf 1116991672963498036) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 9298059818845317169180) (lf 7449731087) (lf 7449731087)) (node (lf 16040911023) (lf 999902477677985843) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371454885892) (lf 86871083409438) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361316282518) (lf 1117009268907638868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255881) (lf 9298113868637915480104) (lf 15101255881) (lf 15101255881)) (node (lf 17249018041) (lf 8707854069482969071624) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944730714125) (lf 878296495806578716) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665325) (lf 1144000076923781148) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664186958) (lf 8486529190285791756334) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140203773386943) (lf 81373390077966) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29140078370853) (lf 1008913530189774888) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9371702677753190219800) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 135799618306060) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277077) (lf 8707854076080038838292) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 9445732846229017837588) (lf 548869)) (node (lf 88255274414891845003001860) (lf 1116985075893731368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 7379562404179991855128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008828350631) (lf 1466380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9740205152083657170950) (lf 3424599) (lf 130855172161606) (lf 9740205152083657170950)) (node (lf 15839232173) (lf 1144021519816441908) (lf 15839232173) (lf 15839232173)) (node (lf 14966972615) (lf 8265105201110486532124) (lf 14966972615) (lf 14966972615)) (node (lf 140203773255855) (lf 1112518865231642718) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 86321931657349) (lf 94567664803884) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639541) (lf 1008923973604081750) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 8486529186987256873000) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 9445732839631948070920) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569883) (lf 878304192388087836) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021021) (lf 1144001176435408926) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025195679) (lf 9298194936729743179822) (lf 123710025195679) (lf 123710025195679)) (node (lf 9408965512754617893054) (lf 8781316789903305113614) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3195179) (lf 8191201130125690634266) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1008900883859898412) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118210990497927) (lf 7084306414808068325404) (lf 118210990497927) (lf 118210990497927)) (node (lf 8120770601) (lf 9933086740) (lf 8120770601) (lf 8120770601))) (node (node (lf 7379454317793297612932) (lf 3309929) (lf 8117459212916736180292) (lf 7379454317793297612932)) (node (lf 1466419) (lf 900825487919087680) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 6420223629252828135454) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 5682263782215928414216) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 123158389719136) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 1117015862219309152) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867118911640) (lf 9297996777246626889772) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889607261) (lf 10334978060) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 120956816408724) (lf 1135014318951071772) (lf 120956816408724) (lf 120956816408724)) (node (lf 9298023808193998979228) (lf 1008901983707070510) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8657838175) (lf 9371846814931498893376) (lf 8657838175) (lf 8657838175)) (node (lf 17249067261) (lf 130851414065166) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 108862657576996) (lf 2483200005)) (node (lf 2751782921) (lf 954870335063883822) (lf 2751782921) (lf 2751782921)) (node (lf 13490512009) (lf 8486276978811053899804) (lf 13490512009) (lf 13490512009)) (node (lf 1126030764565946594) (lf 1112496871106445348) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 87420906365063) (lf 3506547) (lf 9445732885811436437596) (lf 87420906365063)) (node (lf 101716973625493) (lf 1144021520621748288) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 8265042151815214858270) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 8781343808202534502408) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268876937) (lf 774702708119928856) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026805) (lf 1135033559263707238) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675162) (lf 9371900847131911159852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 14764703756) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 855771350710796430) (lf 963877533244899358) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 1008922874427998292) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 9371954905720602493000) (lf 15504023779) (lf 15504023779)) (node (lf 3162371) (lf 6936669407425293664276) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 107764756545596) (lf 9597689991)) (node (lf 1342130966965354530) (lf 900827139937992756) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794243) (lf 9371783744745506291740) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598572) (lf 14765416540) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 1144024264971190339) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248573974) (lf 7379535391378320605224) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1040503) (lf 8117414143935113560072) (lf 1040503) (lf 1040503))) (node (node (lf 120409073868947) (lf 1116976279800709144) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661785629) (lf 774704907478728732) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053717661) (lf 8412580084404233699374) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023726687) (lf 999920069864292364) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1297071879068287000) (lf 878300894658461736) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 140750441922748) (lf 6198808653873847435288) (lf 140750441922748) (lf 140750441922748)) (node (lf 130307497681061) (lf 9372081019704308629600) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244301) (lf 129752305074196) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3326235) (lf 8191093043734633545754) (lf 286739)) (node (lf 125906229436579) (lf 1144006673658003496) (lf 125906229436579) (lf 125906229436579)) (node (lf 954873085387358340) (lf 9150593950447406153752) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108012517094375590) (lf 120958292295692) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 110511187370119) (lf 3244381) (lf 130856648556636) (lf 110511187370119)) (node (lf 3154436111) (lf 900827140340645946) (lf 3154436111) (lf 3154436111)) (node (lf 14966972559) (lf 9150593952646429409308) (lf 14966972559) (lf 14966972559)) (node (lf 2105583) (lf 738665108095467528) (lf 2105583) (lf 2105583))) (node (node (lf 117110136316053) (lf 98965711314996) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 1035945571368353878) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 9372080988917983051816) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 990869989521211404) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878285) (lf 900827138327379996) (lf 4093878285) (lf 4093878285)) (node (lf 106115557073053) (lf 1026913083681701928) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612375) (lf 9297996781644673400884) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841345) (lf 8707556835206096961550) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335443) (lf 3440943) (lf 8781532969282489057306) (lf 1335443)) (node (lf 6912598055) (lf 1035935128222482476) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 8412471988117571960860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843396739112) (lf 891794094777851924) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 1269899) (lf 3260781) (lf 8781641078763290329156) (lf 1269899)) (node (lf 417811) (lf 963875882702389312) (lf 417811) (lf 417811)) (node (lf 64327672045637) (lf 7895981169550786134046) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056403) (lf 7231790284410349322248) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 126456924602470) (lf 14429642899) (lf 14429642899)) (node (lf 4228341787) (lf 1144037459983581280) (lf 4228341787) (lf 4228341787)) (node (lf 6241869851) (lf 8486367059599694495788) (lf 6241869851) (lf 6241869851)) (node (lf 70926889361469) (lf 999883785980035084) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2080595983) (lf 774706006654812190) (lf 2080595983) (lf 2080595983)) (node (lf 4362592287) (lf 1008908580776837178) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 8486529200181396406336) (lf 15101321437) (lf 15101321437)) (node (lf 17249067233) (lf 8191237152325639897102) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 130852890460196) (lf 11074084997)) (node (lf 92919941079177) (lf 1026927929101942830) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 7379481341585722294300) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399517284) (lf 12617932860) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322458773) (lf 963880284506996808) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 6862963506918730334248) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 8117306057544056471560) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 878307490654584856) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 1135043454868357240) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057693) (lf 8412724198492798189612) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653501) (lf 17180917772) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581552427150) (lf 1026927928028200990) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325167) (lf 1008923973939626070) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 9150620998433449492552) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 8707556838504631844884) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3195211) (lf 129754989428796) (lf 10134610055)) (node (lf 3020201997) (lf 1008905281906409524) (lf 3020201997) (lf 3020201997)) (node (lf 1925259) (lf 9150449837458353291292) (lf 1925259) (lf 1925259)) (node (lf 13503584176538450182222) (lf 16577822828) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466519) (lf 1008922874092453972) (lf 1466519) (lf 1466519)) (node (lf 14967038103) (lf 8265042157312772997160) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 8707745983091911983112) (lf 2089207) (lf 2089207))) (node (node (lf 8043618171440365453450) (lf 1143997877564981272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899919687708) (lf 900805697045331996) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1135028616763703452) (lf 8486403089496225153070) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634616894) (lf 1062971565098647564) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1335331) (lf 900812293779554344) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 8264843990133075312664) (lf 581699) (lf 581699)) (node (lf 130307497435301) (lf 2023475) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162383) (lf 8117414150532183326740) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 108861986488346) (lf 1106053)) (node (lf 99517413499013) (lf 837764098019508268) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 7895918118056491204636) (lf 1630279) (lf 1630279)) (node (lf 6913040457) (lf 135805524606988) (lf 6913040457) (lf 6913040457))) (node (node (lf 92919001325701) (lf 3162463) (lf 140752387571806) (lf 92919001325701)) (node (lf 131403384938639) (lf 1008913531397734458) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843401) (lf 9298185919634883772444) (lf 1843401) (lf 1843401)) (node (lf 958547) (lf 990866690986311688) (lf 958547) (lf 958547))) (node (node (lf 7822230218758660702340) (lf 105562781081664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 1135024763170685014) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 6862999537914772619308) (lf 15101141145) (lf 15101141145)) (node (lf 17114816747) (lf 846758097832804364) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129237020685) (lf 1008913529384468508) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971885) (lf 900814493138354220) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 9298167918430513791028) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590881) (lf 8117306060842591354894) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1089541) (lf 3506485) (lf 8781641055673546145818) (lf 1089541)) (node (lf 15503532199) (lf 1135014320024813612) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 9371702679952213475356) (lf 4899528773) (lf 4899528773)) (node (lf 7449960547) (lf 12013748250) (lf 7449960547) (lf 7449960547))) (node (node (lf 147337511141389) (lf 3260783) (lf 9445795923012080205892) (lf 147337511141389)) (node (lf 1466515) (lf 1026927930309902400) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879316) (lf 9371720695450234617886) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056518695862450) (lf 8707529810309797806088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 138551552508028) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 1117018061242564708) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853203) (lf 8412616112101741101100) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 846766893925957644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6375858207) (lf 837756401438113822) (lf 6375858207) (lf 6375858207)) (node (lf 8523341883) (lf 1116998270368809024) (lf 8523341883) (lf 8523341883)) (node (lf 17248821471) (lf 8265096218100487585864) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751809) (lf 8781541969884674048014) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 8781496945983028166692) (lf 13221798021)) (node (lf 92919873962120) (lf 1116999921649516590) (lf 92919873962120) (lf 92919873962120)) (node (lf 745539) (lf 6862999529118679597084) (lf 745539) (lf 745539)) (node (lf 1639378441399468076) (lf 13154803780) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9731948680) (lf 3539321) (lf 9731948680) (lf 9731948680)) (node (lf 9002839869819446395028) (lf 1026930679290298440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 7895981175048344272936) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 107761266884616) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404368998033204142098) (lf 954870333587488792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860077) (lf 1144052853146370172) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492372788973043740) (lf 9150611975841031946284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664395965) (lf 990899676335603724) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509813789) (lf 1116999920575774750) (lf 6509813789) (lf 6509813789)) (node (lf 8657575999) (lf 1117015862554853472) (lf 8657575999) (lf 8657575999)) (node (lf 59930162520101) (lf 9372081006510169096264) (lf 59930162520101) (lf 59930162520101)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 120959433146436) (lf 13356032135)) (node (lf 7315234829) (lf 1026927929504596020) (lf 7315234829) (lf 7315234829)) (node (lf 5302181903) (lf 8412616103305648078876) (lf 5302181903) (lf 5302181903)) (node (lf 16040943847) (lf 17181335680) (lf 16040943847) (lf 16040943847))) (node (node (lf 83417800140907063963435012) (lf 107212585435160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1368215) (lf 1035944471856726100) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 9298059825442386935848) (lf 14430150857) (lf 14430150857)) (node (lf 13872528070710259515448) (lf 8191246156226359771144) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378253) (lf 756690508633669660) (lf 1946378253) (lf 1946378253)) (node (lf 106115557187757) (lf 1035913685866692636) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690001951) (lf 8265096203806836424750) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 1153051255569743884) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1017911383462019235) (lf 963862688562855976) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630403) (lf 6346436649659320827928) (lf 1630403) (lf 1630403)) (node (lf 1062975421309026468) (lf 891787497708085256) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293455) (lf 8781532965983954173972) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 130852219371546) (lf 1597573)) (node (lf 8412526040113757855906) (lf 900814492802809900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 9371657643955939688476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912811049) (lf 1112518859862933518) (lf 6912811049) (lf 6912811049))) (node (node (lf 110512261177481) (lf 3318163) (lf 8117450201319434911804) (lf 110512261177481)) (node (lf 130853629116558) (lf 1116999922454822970) (lf 130853629116558) (lf 130853629116558)) (node (lf 123159128375440) (lf 9298275991627431346204) (lf 123159128375440) (lf 123159128375440)) (node (lf 2056437) (lf 1152996279987568648) (lf 2056437) (lf 2056437))) (node (node (lf 2080579607) (lf 116561319952468) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 1026943869671735392) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 7084387488397454164012) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846119099) (lf 999880487445102604) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 1035935127148740636) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401697964) (lf 1026915282704957484) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371950412022486253726) (lf 9371846811632964010042) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14167680482238421467232) (lf 108861181181966) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 8781713113267584204826) (lf 4630585349)) (node (lf 15503581351) (lf 837765197531136046) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 7379472334386467536924) (lf 13490512069) (lf 13490512069)) (node (lf 15906726115) (lf 1112511164086730778) (lf 15906726115) (lf 15906726115))) (node (node (lf 1216014782356905990) (lf 3482023) (lf 8781650087062056714310) (lf 1216014782356905990)) (node (lf 93091568025198314593337380) (lf 1116999922857476160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 7379562407478526738462) (lf 14295916741) (lf 14295916741)) (node (lf 8121131093) (lf 7231817306008113594376) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330428896601853558792) (lf 878287699444989976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 1144039659006836836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846151899) (lf 7896161321232462676012) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768221) (lf 1071946878649925644) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218076303) (lf 900827138461597726) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 1035937875122503752) (lf 12953575611) (lf 12953575611)) (node (lf 2105569) (lf 8412724213885960978504) (lf 2105569) (lf 2105569)) (node (lf 17249018081) (lf 9445795893325266255886) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 8191246171619522560036) (lf 1543577607)) (node (lf 3959808035) (lf 878304193998700596) (lf 3959808035) (lf 3959808035)) (node (lf 1695939) (lf 8264979100320919928860) (lf 1695939) (lf 1695939)) (node (lf 16980484325) (lf 13289021510) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570256915) (lf 3391869) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123072213014) (lf 1117002671837872200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 9150359772062875484200) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 129751499767816) (lf 16443547829) (lf 16443547829))) (node (node (lf 120407194837147) (lf 1026904287253135384) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311925) (lf 1008889889079164952) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766813) (lf 7379508373079091216430) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 990900775847247884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362313753) (lf 774711504212951080) (lf 4362313753) (lf 4362313753)) (node (lf 141300197728441) (lf 1135043455203901560) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 9298276022413756923988) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 107762072190996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 140750642741316) (lf 40134926082057)) (node (lf 59927477723149) (lf 1116999922052169780) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695943) (lf 9371846795140289593372) (lf 1695943) (lf 1695943)) (node (lf 17114718415) (lf 1112511166368432188) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840616371656237060) (lf 107212988088350) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 1135023663659057236) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 8412724196293774934056) (lf 16711950551) (lf 16711950551)) (node (lf 1153058410315284664) (lf 8781641045777941495816) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025429) (lf 783712106397941788) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399665309) (lf 963857191340261406) (lf 103916399665309) (lf 103916399665309)) (node (lf 105784551419033653416149022) (lf 9150611976940543574062) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099734106334) (lf 6936642382528994508814) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528357437477) (lf 1026913083346157608) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 7084324427007554584600) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 98416625664012) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 8781641052375011262484) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p36713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x280e00c802d081e00a437686ff06360c9c08b832105ce0b8c05780ad14062aac4a68aa701e6047c03f91711371389e87d81d094070064016840f00521bb437f831b064e045c17382e3015e02b43ca8a03023e389c4e091511605280e1938a030c3e2542713c0af015a047c0798e2715ca276c03f917183a23abc87dc4ed21f5389e38787810f06164c4de861f0cf62742585c0290032045c23680af015a451c2b4811f14922c2c0798e27158227643ca81d10b262d5a713c79b0a96389c5534b0b95fe1e6c5554a4995021e6c53042a192021b4436a82a114da29d4281862514c90a8601586d500321b4411186d30d9e240423680290042292428184ff0a0e029c2b4811705422c2c8accaf30c4a2b22585cb0b0402257c59d8ad501e6152c713c07f1d652c2e585895f0c4a2542585c0f31fb23aa42a5807f15c12a4e4b7878d12d52a3601580210f021e0c340867b09de4562524c6d10d9e1a7c376890116162c5c5248b070f361e345578b1b078a18643c0867b161d29263688b0b04021b4c575802b0daa006411180290042146428a811712b2029c56680f300fe3aa2332c321064e199427c850b13ff2abc4ac81e5160d19964ff8327064219944aa8aeb155613fc0f28aee93ff0c6c19383211296298453684ff03ca29ba332c02900320c6c19381170cca1ba450180f31c4d199619082e505c624040568a8d13fe2abc5498665045645cc52449ff92022a3400c831b0df60c84016802b0a06103c4ff8aa70c4a2ad42e38ad98bf217cc330821c93ff006401083270a06029c27f8901151a27fc50180f300520c6c08b82e705ca0b8c3768465015e02b401691750d5a183c89481d103ca2b448b889c8951b27fc014801906360c9c08b82e705c602bc0568a8d03a22b628bac2e305c202bc1a184ff120227fc50182e5015a079454a86650456292c8b9c67d0549280e193832105c61bb44a6896312b213fc4ad91470f2a25bc387867b0f0127fe11689ff0cca280c549c2e305c202bc54983430e361c5458d878f162d2b66010801912c62c3c4e880f30a06029c56c917180fe458a546c02900320c6c1938117005a00845468963161e03cc28184ed014e103c56c914980fe3abc87dc4371d612a3611689ff0cca280c17382e305c211b423280af015a2a4c1a1871b038e167a501c2e305c202bc28184ff0c3e2b44546879506861c6c57249ff86422abc281861f154d199636682a9064e1bec19082ff005a00641d5834705be20ec3ec883105820afc07981f903fa08044ac894712be140c27f840f228e19942fe4901940e1bb448089fb13fe27ac8a486cf0dfe0c9c0f2894293ff24044fd86ed015e00ac01083210dfe1a7c35286b90da21b3c36986d513fe282c4f989e50f1a0aa450783c50f061e041a185730d0219ec4f48a0304861c1c37485c105fa047427789f7094243ec3d44901893a24028b7c23f0cfa18428b6c6cf0dfd45ae1e2870f22cf459c3c15169872606a28b3c46d08ca02bc056802d0056008400c8597024e071a8b2c6df05ad458e05780ad1d423ad40dc8ea685430064016841112b62bbc58f8a6f15a20ffc10082a0a2c303bc7ea515f8a0e165a8aec1c70b2d456e09a82fca2b3090c17e515783223c428aac17702f63c728a9c0af1d4e05dc74548038faa200a8a8c59303a1453e593846d08ca2af4891879b0dde453a86dc2b321b5453e5a7870f0efe1e041e88596a29b0acc377871b0d6d452e15882d285af0ac416b5149941627ac3cd89faa28f256c4b5879b1299451603f88f4a28741ec3959076a283008400c913f828e029a89ec26f04e23d2a86dc71b21b544ee82682771e6944e613b86350ca53b4e47488829d971c3c3c04e8f9d1e09dc76942a180fe3b2a14fc29f05e20a8289bc0f910ba1ff645c87fca26b14ec0b542d185620b423b1c7630d3e1d82899c2b30e2a0d02898c6ad0be944be159833a8bef1bc411d85cf0c190fae2fb86a10bf90f9e1f582e307cd44b636e85f28f671ecc1e28782a2570c8c12c512989da10b2893d1170bb6229e42f862d0f9f1f3c45348ad915a216e465885a905f0bc41f144e78dd6139a14ac29505be20bc469883ea24b0fdc217512396a62c9c3ca8abc84b708dc308425784ae0b9412d41278252049c2cb846d0069448605680cea23f186c3138a02a23b08fc2e3860ca23727bc30e8ad8945b28b430e89dea1bb02b406680cf014a028c09883cd06464372880c43b220144662c581ca904b2364412511787da176c01f84068f9b02d43f387cd10b6101a88ac5db0ca1444e18a83e4a2231fa4887c8b9112144361f685e3080d20ae3e7882aa21718f4238510980960fb42038209220f217c40fc89f103d209e46d8826a20b0304874d0e9104d440e2a08470a1cb010c87280b4a203018c04250ff863e0fa287ec4e321f71a6c44290f991c2230a431c8d910c543de16f883111d220ea87ac13b03d143ce019801d082143c603280c0820f0f443878106a1df1f8c876c8d90fdd43ae46c8804a1d3236c3f850e79162227c3f550e5840a438e3f3881d91962072870c485019d437e2a586c50e6d1ea625084e2820f1bbc2c687a90f050406080810700694376378823705f9436e1e58342a1b30f2c38d833ea1af124406950d5847e184a869c2370c194346279812d0a4d433e180834707b5) (ReplayFast.packedGroup 6 0x14344b3807f0c3e2d0c37886eb02421b8455e8e7f16a61e3c1d88b4f22de158452a822b061e1d6c32f88218c4a2cda187c6f1061e1ab438a860f153a0b9415582df10761f643ff8821027e093407681f905ad39fe0e8890109ea142456e8465004200b4216861f16861bc473f867b0f021ab43054e7f8de20bc471342a18dc20ac40e88901164e0a8458986f309ee128c56e8e7f157a448c3cd8b4f0e1e1adc30f86251686171c59b4e7f83a20a8458984fb12ce2c9c1698b4f0f1a2d4c1e28a9315e7076c4ea4a93815e02b4098915085a70c5437082b10056006416942a183a22c9c158846d08ca02bc26f82a105ea1a9c37783430b2a2d4c8918a9d0f1a15d45a78e3f071a0cb473f42a183a22c9c37082b1120200ac00c82a1062a2a4c5a9878d169e0b4e1c682d305aa13343b1865f0cc60882549c0ad078a2a4c3c0871b153a29d414f8a5494eb0c5453a83e495270f143408a5522260e241ba8a3104ba2a7253ac38904ba28c2524c61f16850a8626f8abd2246453c33d8b430542259c4ffc5110c3e2b72150c1e5164d07464808465005a008437682a109be07441eb89ff0a1e1b4c285842d14ca1bfc53782e50642187c5308a790f2a184433d8a8493ff0f5c0e882a109be1bb4480846d08ca02bc05689ff14de29d436886ff05c60b9c1908a6114921e5487d8a8494eb0f5c53784df005a00a423684a90dda11bc0158a7515261bfc17082e3064229845248795150a1c3c35b87810cf61742549c6ed0d3e1b3c5248a810f1a2a141e287810cf6186453c49ff87ae137c232802d004214542168a650c3e29e4332862514e9199637686d1228a0b9437f43d78dda1b5418d86fe83a30a8426f86ed12021194016802b0052008400c82b903a21bfc36886d3082a088c1eb85190a2a045c053842d22b219944af89ff15a91996100862512a203cc7e943d780560ae400c86ed03a21bfc36882230da61b3c35c869f12020a841eb866515262bfc579878d16060f143c0867b0c322bda549c90105421bb40e886ff0d721b4436786d300560ae400c82230cca0f5c34f8a9316761e3459f9163878a0fa2549c46d0ad2137c37686251526146c570878d15ca0f148b34a9384020c0c15c80290032045c8b18a93078a1e0430c91718cf6258a8b1c2a90dd6048407982c31fb220c42d187d922c519962368569005a006420a830305720aa4375802915de2c7c59584a104021894568851b022e256c07982c31fb23f5c41887270baa23021ebc30305521bac332917115de2c7c595820106be0afc41987d110021894568851b228e0484079813f07ae280a8b8c6650f362cec0f291470a3618945704ea191c22002332c46d0ad200b400c8415057200a45558ab1156a2b04100854b20b20ffc553851b022e451c0798fd883a3240415c82a10dd6137c376846d08ca02bc056802900320b8417182e706421bec19381d10a2a143c08b86651d422aac558894d0d9a03cc0909171151245cc56290fb15561b34558846d015e15a4560854b1f960cbe1978a02a2e71bac1db8a02a2e302bc1a187150e362b043c68ac49d43137c016802908da12a417382e305c21bac750812103ca2bbc36680f322e61ab48b88a950e2a4534595878f165d45c636686eb22e145ce0578343152a45c61d58a0291831f64460869aa2c7220c3d4515d9da61ffa750c46d08ca02bc056915c8ccb0a8426f846d03a2143c28a832706420b9c171890106061bb423280af015a3a84332915da28e256c3ca896f21f71c3c8ae87828ccb0b8c181866502420aa437580af09421b34079813f0ffe20043ec87d1110620cc43d87a9058212dc1a283470b4644bc54a4ea18dd62aac558894d09421b340798121027e1ffc40087d90fa2220c43d87a90b4612da58dcb0b10012abe17282e30f021ab430641d1864e0c8417282e30542137c376890108ca00b4010842d03a2142c5578b1b0c3e3a8455c91450c4a2ad2750c465004200b421682e51d4243ec8a28b230f2a2d2a8a2c5c70c1d43ee3128b3f0f2a2c7a750c2e51c4e07945914e278cf6184258dcaa703ca2b42557c94d228e256c4a8879512de1c3c3c0867b0c3e258a0e8c2a109be008400c8327014e0c8448082b90052045c28f81d112aa25445368941155e12748a24b0b91c220ca557caaf22c603d449e80af15d716e40d34aaf815e16b40d3893d01ea454a536c2e705c602bc05681c683a30064016840f03a2199455549c18e361e0a332c2e705c602bc05681d9038e27020e8c12109be1194010802d085a0b9c17183030dd602bc05686cd01e6452455386650b6607444de83af14070c0c1548249048e43dc16149598fb220ec16f466582420b9c17186eb015e02b409f8ea11d4e1ffc3ec88830f5215cc0dc81d113790a86376890108ca00b4014802100320a8437f83270636199428584ff0a2a045c2078aeb14da25642168acd014e27fe07991488ccb1bb415086ff064e0c84332850313fd199637682a10dfe1994193832105c624040108019014e280c27c8aaf160e2b343cd8795162e2c6c38787810cf6187c5874a038dda1bfc18d832705ce0b8c05780ad005a00a400c81170a3e103c5018a6f15de256c56880f3023e01fc7578e271391280e37686ff064e147c18d832105ce0b8c05780ad1616280c530894b0f2a047c54291511365)) (q (ReplayFast.packedGroup 6 0x26124a3caf30ace1d143ac8947128627ec0f08976928f257c4a3895b144e26541c8915783be2ac24a3c79d169e0e444bd81e1128d2d3e4a681e113112d1e1c683971677286c3ce8a2692bf11bc016802b04d6257c158838d07022cec5588793165e1bbc35b8b4705ae0b8c3c0867b07d617425a3c02b003208842e3861d16452cee158826b005600643c8879d158a2a2437786b716760b5c11085c70c3a2ae259dc6ef05c61e043408b1384ba29024afc26b0056006410e895f1333188c1f58b1e92bf188c1f5899903c2257a579c46d0ada1f4c56c838b05412b664fd87971415240653787971501208658588ce8fa70cbc595879915610cbe3cb879d15810a8630e862305421e5c58f882116450a8659d8821168d0746057802b003224040e882a114fa0aa4181832f0a922bcc56c85b9164e2c4c2668567099206945a783450d8e1e6c55e838f06f228c410e8a9d03fa1c1c15f88350fa6238c39d86490c9a0fac59b4b13964e259c23680af0052006408b8569034a0e4c8c04ad9865e2bcc23680af22ae2b640d28afb899a43ea56cc32f22ae45ac0e882a114fa2d3c363890106060aa4236834522ce28c40fe82bf106220dc3ec87d5110621fc57d856909962b6257dc549015e02b42d6850d0a2e14040e48afb15ba2c4c4ea86eb0942048c27284370965459e579838f22cd45ae236802d003213242b48517081d459e0e89157169e0cbc55e879b0b722c9a8abc1d1065e2bcc05780ad0aca2c9c8ab8393157a448c0ee89d522b304a41e881c6a2af07441508a7d015e44cc54e9157068e0f9c55e515783a202bc5798901054229f419781a501da159c57d86cd0a920c0c15482c1106e1f5443f84bb096e0ff42508b130a0a45f456e4af3865e0a848aa8af295b3144456c8adca2ab00a400c914f899a0462579c1d113420cbc1508a7d120202bc056915909922bcc59381e103ae078c4b389d5157a39fe0948b438786071a579c465005a008400c850d0a1213d44b380a715ba10b407791488393072417981cc95b3187c3128b43166e20862e38ad8865f07441508a7d015e208419781a7134227fc07789670a1a2c9c05785a922ed27fe057915522cd0cbe41081d1054229f448084d109a60cbc56e915713fe2bcc3658e7f166d27fe48081d1054220841978add22ae11b423280af015a00a400c89a10222143427d8141164e45ac27d850d229e448c33d89ff168545ae8b585950392075c4ea516b8dde45aa8abca7d005200645a786c715e60444286814922ea2c9a579c0ed06060aa405780ad0352042c1a28967058201fc41987d1100204fc08e8121023e2c4c4ea84f5038e2a4c1e19122865f03b4410890103a20a8453e8303055202bc01580290032142428884f7164e259c0888b1303521bac090834515e60e4c1c78379169e28c410e8a9d0d8e07f416088330fa2200409f85a9065e4032579c50909ee2bca410c90103a20a844108a7d06062bec8ab80af0052006408c81a923062d3c1c9839b14620e1c54e81170a0a145c8a791230d02295612e8a54a2af02bc0d389a101ea455c8b3518394fa2bec36682a9015e00a400c9189034e06a40768117068a145c28282c1164e2c4c41b854b09421f5443f84b6904307441508a7d15f61b344808303055202bc016802900322b74207882123062d3c30f8b430de2171c56c869f0d4a46240d381a901da045c8a08149068a0b0441b87d510fe462c2808b270f1a1e6c5a98abd078a2a328c5cadd08ca00b40108b13085a128425c8437087a3b628c4cafb14fa00a400c89a1023203d42a8916695b300ac00c8ad8a30f07a48c2c7e511b6204a8c1c90103a22b7400c802d081e45f641086d71cfd45ee36b865f0be645e6356875a95e72c9c55e9123229e1e6c33d8b4f16861c3c36c875b0cbe186459b4a9387a22a4a187cfc7030a3fba150c1d1015e45e44d08af3034e2bcc0e8917913420c3c56e82a1015e06948b983990716145c2d68b4f157a259c3c78b5322f602bc05683d103992bce0e89179134204244b3917d034616e45938af32303079455e4af3964e0c541f283c315e545f60e8917913420c3c8be8adca2ff1b6c3af517d815e06a41cc838b169e2af43cd8497164d45ee0ec89d490a71f5c429517983a20c3c56e82a115f6240423680af005200640b991790226051c28b8b270ad6153480c81771d2e05e41248f5305923cea8bcc173054211b48a881d1061e2b741508afb015e455c8b39177831205d47965167815e459a8abc0af0a9a2c9c28b896701e245568aa9156a2cf45547e5430f83a20a84480802d003210d4207830f12ce0c648b38b270c4a2cdc36f8e7f169e45d63cd878d157a458c5a9517388da02bc0d381a5073215a28b3d167086a0064010849d0149459e0e880ad01ae24c28acc46d22a316e42b550fb8b7215a273fc61f1686197c53ac5c70be50c3e00c8435004204dc0538137086a149c2dc8019005a103c03f8afb0c4a2cdc36f861f1686171c2fc85f30cbe2d3c1878a75134203c42a88eb294eb02bc0d3430f826e02bc014801902260b242dc81a885430ac40e8890108ca02bc01680210542142427a8add085a187c5a1830f1cfe29d454e83bf067539fe1ba8a9d14eb1bc43128b3722de451452a82f114e90c3e0e88901054213d4589850915ba1194010802d085a) (q (ReplayFast.packedGroup 6 0x2a6e3138aa6945b240405780ad14f2253451689b9151b16cc0e44a79815e069c3c9896f03be26a2480c0af015a16b42b281c912021e4c4b781d913b5240605780ad039226244a681d313710ece15081d107662402528c943005200641c9838d135d28b605781a714a127a65348b1713010ece4f48aa10e1e1bbc1d985ad0aca1dfc33d8a2d22263f640ec8a5183a626224cec61d133928b6516894287671c3c37786f5076626dc2d9877e936f0bcc38786ef08ca00843be867b092e1a34892875b0d461b642798522876727a4550870f0dde27143c087830cf61a042b9858922b60c4c3b08a2d07660aac54481d9136d28b64f581d9135927a6550870f0e461bbc1e287b322c227142d68a51145a3f544f44a518dde1ecc2c49161078a27142b987810cf6456c3b0831307660a9c1548a8d062a29e21d9c6e50c3a294454d8b0f04560ecc16f88410faa22243d4862715ee142488d4e8f91d22332480c2a11d1e16e4480515b9286444e30e89629fb318744e84e8f85423a3c4b58ac103b22a844ec4e8f854207443cc89eb0c4e125c5534b07926a1e6448b490185422404583849d120d2c1e1508b07093a45844854b0785422c1c05680210032126459dc0a701ad2c5e07889fe960f0f144e2825d12252a8605780ad0b1a0722546c6ef005200843c08783151a3f642c6915a938b02bc159871b0685240615080ad0052008400c890107120e3c08889c5129624f44ff80f512aa142405380d711e9271648082a103a200640148389071e04441bb8345078a45844e283e914da2a84579c9b303a62602550c3130dca0aa4360894712fe26144b9822b0766047c16f883b0fb220c41608a2381e6189c4c885091319271600c8029135f04444f28977128f03bc4ff4901878a444c20547618242047c4e2440b850e00ac00c866104460a0a150c1d1005600644a382a1081627ec4ad8a27062226bc58387610fa60f148b08a4b04562404143828307c6198418a822292032cac35d87d30dca0d141c4838f06ee24044ca8a95055203bc1d990f705811d8651389af12b627ec015802900321c3c33187610eb62d1c59d86d714de26540888223163e03bc1008e8e935f45cc5978a2322cd102e150894703a21e5c3c8840b145a26bc8b88a3907222bca516ca0b13be288e1c88a138cc61d8a4d7c40b078a07443cb82a1128e1b940578311135e28d44b5916114b208ac5098a23145a2c5c3ff87d910760b7c1d98aa105660ddc19d4b17815e04fc0f080ed034e2692516c0af054e0aa4155890115420e2419d4a2380fe2b8424d89349427048408f8b17152627624d7c40b078a1bbc38787810542251c0e886f50cf626bc29086d90ebe0e4451649af88160f14377870f0f0219ec150894703a22a4c50989af0db2285e346875a94270f1437782b1062a2a324d7c0290032045c4d787630cc628b24d7c0af16760dec1c88a2312f6285c4d78a1301ea15340a88fca881707443ce87910542251c3e98a1b158a198c387876107362d3a150c1d10542459c2059175958a1e74597440b83a20a843e989470dea45dc4fd86270c4645d45688b1f0a42102c8bd485190a2234646988d0a2ef07443e9870f0f3a3c4e4f586ef0c3a188c55c8ab515df19ec2e3860d05e21e02150c94703a22bbc8b982a10f2e45dc8b9916114b20f9c78989a506f22b6612e8aa085430744577917315b21bd48be86270c4645d45688b1f0a421b7420582a0a2fb45cc8bbc31522c545d637786270c3a188c5688b23163e19ec2e384250c152c1e090811f160e2a4c4e45173a2e22cbc3c58b2aa2e31e5c3c88b56a2c302b48b04fd98056008433d868104853c4e0b98ad907ce09ac0158029003208740888901074a45c478983bf0dde1c6c3c04aef83a2251c1f3826b005600641c9838d043a2bbc7ec9171803200a4088900b22e61e444ad917114dd45ce4b78a8522e303bc0fe8e8ea01726543c889a89fb3006401481110dde0f1438787811fb23c4c30e867b13393f6633d8a798c3a29e2789c1fd0c3a3a3c07791709d1f02bc7ec8fc3030a3c4a577c1d107ce0dec4fd8791141e0f14387900a93330974525494783a21bd423689470ad614844cc81a307ce459c577916712b62ac45978a9303b227224ccc1d1128e11b42b4856b015e26640d28b3b87260e6c59d499983a21bd44a3852108da15a42b580af034a45cc1c983870eb2459c4cc8aef8f3a25345628a931407076c4dc499984d600ac00c821d0dea148429386e513f62bbc4ad8b2f152a29bc55889990d7e2a4c0fe80f30756113c4e48e8f023e280a16cc2b105b1251e0e884bd099a13242658946a2cf1e443c98ab0a2c31a0414f500b93d2283c37787810d023f5612e89e291ab1c3c3ae48bf815e3f54805817d1e6d208e41188bf11a92bce5798a38a2af0ac418a82d4865f45841974af38cc60a1a4a3c46d015e251c0d2856d22662bcc8ab8fc707ce45827e3c0af034a29bc4ad8995152a03bc1a88f1702ee3f1a8abc0af034a0ac416a831522ae45863c8879d158a286c38786630eb92bce057846d034a15b4015801904d62bcc15882d905aa088418a91570f221e74562870f0cbe1d728abc95b22ae2652579c26b015e11b40d2856d226600ac00c821d15e627ec537895b132a07f44af916095e702bc0d2879d07ce2d3a4afc367069e) (ReplayFast.packedGroup 6 0x2a7451883e907822952441c3c307d10cbe236832e9077402c4d044fd8d6e13cc3a285250a3a051c26e432f897a15aa152c3cf0d0208cc152409f865e0f5c08e832f05620c5c36d82d510761c3c44184fd0ebe133429380ad135e027c06b49e5953a2a243ce8a94865f047419789c58dda0c948b649b385e20b8c12c494b88da00a400c89b2865f047441d8883065e11b40148019129626ce2b58119054226544c4879d1341252e41d811d11060cbc4a580ad01ae26be498896f924a1e7448b494b815e00a400c81a5028e045a441c31d078a0f8a41dc3e7106720ec891432f815e0cbc2b381a8865f1b640579133023a00ac00c832f10661c3c3af875d22aa252c54e8a7d13420d4432f8663166e220c518494b8dde252a419c11d1066448c4afc6ed12970c9437f4833823a0c7441988bf8dda1bfa419c31d08da11940578b27153a29f44d08b5306a20f8c1e189d50b3615e40a89026865f1b641f3883b0e1e1d7c8aa832f14de1e74530432f90761c3c3ae80af226600ac00c832f152a265455883470cbe198c1128b1f1066289a197c0af226600ac00c879d065e2624135895f0cbe2ad4441c2251067080c45f44fd88da0ac436d831905aa1d7c084840b821e15aa169ce8f110504760e8840b0f3a1e443b082d3023a13f44198a0f0c4e18743118ae516962cfc2e386d70cbe112c2f944fd929620ea205c76105a60744015801913f625bc27e861d0c462c8c58f85c70dae197c2fa821d0722102a27ec76109fa25be0e882d313f61d8441d870f0dde18743118b2315de2c7a4a5c70f1e2520ee8b39174833306647964839805600648ab82d707120882419c3c521fd1f66016801909f6141420742a1854227fa3b0c1d105a61f4c8b983c521fe0472169c11d03a202bc169876115d51f561e589c48ec302bc05685b30392140428b850d01da04240a387610d7e1b0453447618ec20064016840f0dca02bc3ea89f313de27dc4f289ad0942048c16087d1110a1ea4272843b086e06c475f42c1855202bc419887b058212dc1a2854903511f563b08fd908ca0084016842d0dca0aa441c87d5068a0b0441887d91076189c311911b159a26f456a86f1228a048c8b7822905be0ee452147d5855202bc0d4854912960b0c41b87d510fe12dc31384a11599252e0fc81fd0402189c50f8ad50cc20a2241cc62715911f5e3eb88388ec30c4418389e487670aa416042d3823a145c0e882d322b625da169c2d3023a145c28681d1005200641d98761129604642d985b9093a25ba4c8c6ef0e1e1dfa4b7c6db12aa24e43c98a9b13d52556377870f142e1dfa4a5c0af015a27fc2d681c91296251e4aa89ac8ec30b4c3b0894692ab189c4de494b815e252c78f81771f99252e05780ad036a06c47bc49478b7227fa3b0c3b30052006408e850d023213f61c683e687670b4c08e850d08da15bc0e8811d13fe05241d985170ec213f43cc8a9a8ec3074408e89ff02920ecc0a385170ec23f543c58935128702b406b480191c221ea3b0c11d0292458a1d9ca0b0f321e2c4f59163141d0b4e1d982d312ed0ece08e851703a2456c169c5b9054302bc579411d83a20a841d9811d05a620044a387930f162b045058761128626942368aff0ade2c5a4a1ca0b015e02b40158019034e06944a185ad0ac60e3c54081c915fe28d410e80f313b207f47e181af1ef5251e1698a0f16ae1e645628a2d1606251c07980f1150a250c4d44947941e02bc056802b0032251c0d381a5128616b41c78a850392087451c89db03fa3dec0da8fda928f11b42b789ff1351250e057838b034920060e883b3023a0a8401480191002283c5ab8799158a251c5168942928f00a400c8a2d022d20060e8811d054200a400c87930f162b0450588010ec2045a400c029003220044a1c11312030e2c1f3480194161d8628484fd8c4e2b82169c96b0f1625ba08ec2a103a200a400c890122c2047427e82d3022113f62dc91691296458449e894313fe03d44aa85090c4e254208ec2a10b720a844809161136613f48b4811d128e27a208ec90109fa45a408e82a122c212ac28489af00fe29944a3898c89fb0a844809161005200640888901054200a400c916105a70b4c089411d83a20c4c48082a1005200644009161023a03b40888113027e0e3418a84f507ca0f0c3b0411d854224040e883131002458405780ad22d2264409f811d023e13f45a1897289fb02bc0568021003227fc8a985ad014e072427e876093230a8448081d122c202bc056899114da07241e185ad07ca29445118af3831205d40c68f2c9447288c4c04991932226ce24e88f8932303bc4d9480183a2240415088010fa220cc4c886bf09560c4c014801922c2044c8b484ab0052006408980af015a45c42d681c922262bca4d9c1d3136545c625589e922270aa407982c1068a0f9a4c8c9010542444c4c891618aca45824c8c0290032044c4c8916914d216e44a3516985620e3418a86db05a9444e4d781d112020a842b0911322c302bc8b451138a12444c8adc6271319444e2848561005200641698111128e3f663138a64935f240415080af005200644f9856114a20b4c0d489ae95ef1bc48a24a2d8a123f52480c3b3054207444808a2d161e142457b8793141e3f563138ae495ef2bdc4f54b0f815e00a400c8113022e0e640d44af78a12)))) (q (q (ReplayFast.packedGroup 6 0x245c483c3c307d20b9c0e34333824e278c0568fa911f202bc0e485731cf24084236846513de24e42ca83b10262071c1e483cd1226242c199832d052609743b59073120e239c1ca88e9121e213c8674a278fc602ca511c0b3143f055c50dd0eb0fc525fe4bf80b293c702bc8108f4f08da05cc0be81851fd64244266856a92ff10140e6c7ed109a2182093c0af20423d3c0bb8127035a07343f7909c85370f3414d82f7038d252643388cb0fe5073605680d71f523d3c01580190cd211f4149829f0186292c4bf87f111b61f9450d826b04de09cc828907307260e64520821d03ca026c4a44127815a3ea473c80af204211b423281cd024e072406b85730b2a04c40e383a907920f0c1e687ef213a0a4c52e8a3f14b2292c52087030ede0cb40f288e7129223a404d884f13c60c241ed47ef9e9e00b400c849b0d1a426c13b86350fdd282e0568fa91e9e00b400c845508ee11f4844909d088e1a3484d82770fdf02dc3f5889f11624454328907f0ba610420e6c0af20423d3c23681731415049e54980ad1f5200b40108465024e11dc84484450859049e54981ad039a23643f18126839b02b47d4802d004211943f780bf00ca01748448ee3088e10b2093cf4f015e02b41e88a930faa11bc016802b0032008423281cd038e035c173812707d2286c135827704de09cc84d905120e6199c1cf849b042a029a50dc0b71e9d02c6436886f10e6236446d88b90fc61fc440580c3017e000400480b104ba0552505c56d030a4242150c765015a0a8408e8fa91436282c84e847d0c720a4c33988bb113e1fdc0614a1b815e0a8408e8a0fa04202b40d78fa894170a8408e867b085e27bc55088fc885f3d3c057902102ee02b47d4802d0042119424d868d085e426c844827713ef11dc03280b713e743bc05f42a185420f54016802108ca27bc55089af0a2e140428c842d13ee1194010802d085a246c490892d12621064583908893df02bc016802b0032008423280ad136e07242c983d1038e049c49281e511e926de47e81dd124926be47e81d911e926060a380a285431bbc23680af003200a40568981064a0f5c37f86d30936035c24e809b0ad2147c08b8a930542069c4aa893c906b234c41a499981e60eca421c8e91085261621d908892cf02b406b849d01362c9c0f28966930302b406b849b093a026c2928a9312aa256c4b5c1dd128125560ec81e513911f4659581e512d50b06160809f092e127448d42c1813e16e408e89c5013e0b0424e89308b1306147e442c192aa006404f802905820c34183858922c20f9c1c68119054226022c4c49d122d0b064aa809f023a00a400c82c10a0216248b0831d02260fa41f382a107820efc1c8897a8b13027c16085010de6255408e89c5015e2c3c15081a7131229e438785890f0626dc4c842c192aa04744e2809f0052006424e82c1135e27cc1f3838d13310b0608e809f12aa271421a8523093a1194010802d085a02bc05691610352069c1cd838702820b044c281c7079a282c3c989ef16262a22160c43508ca0084016842d1242283c09180af034e03b40d483990dca2aac53086bf09420b043e888850f5215ec5054985886a1194010802d085a283c4dc497b92fe261412e897a941f1e4c50549af886a1194010802d085a006420789ae941700640168435081e282c4d7c9f722f626ba505c019005a10d4207917b0c422cfa4fbc6ef0cf6096a4d7c61b0c422cca4aac09f0ac2143436c811d13ee12744aa89c50052006449889390f26245c8b083e7071a26bc47c49f78b66027a4f9c91712621e4c49c49ef94361e4c51849e5846e183a4d7c1110541266608c896f854223e24a5cf1902ee3f22197c12309421392152c6ed22d9027e04f811d00560064152831d07220e34197894b0d250cbe04f82a5071a0e4408e831d00560064197894b8cbe089441dc25509fb0bc41f4432f823a0a9404f838d07260e4418e89c508de1194016802b00320fa417883c50782095412c883b0d12089422886d70b8e17cc20784d109920a82152c9af023a271404f846f08ca02b4016802b0042006441986ef0e1e0a943ea89e513ee0b8c17582f105e60f444cc8a0f143e1df44b7839d1296198c14289f30db21d6c12c8213224a104419785d109f925be50f811d013e26bc05689c510660a943ea89e513ee0bc41e88999141e0bcc171870f0736282c36b865f0eb6159c4b789ef0a39287e08e89af138a20cc4fb82f107a2283c5058a178cbe1a4a507c6ef08da119433d8e27132227fe276859693332d1c589879d133127de015802d08da11bc08e809f138a20cc38786ef0f0219ec3c1846513ee165c2748a0f09de26bc4b7866307360a144a5821309f6285c3ce89fe942f2d3c5584a0f8e1e1bbc15886db141e1adc32f85d092df04744e288330cf61f5438789af013e11941ce8a0b0dae197c3ad85670346285c293849b12dd285e1918505029a026c24f4a0f8e1e1bbc15886db07321adc3ad85d10ad6132410a83ea941727fc3ce8ab50c2a2ae24ffcb1f0c2a2c8a4fbc11d138a20cc05780ad1526071c17382f7025214944f7c9f3023926be08e89c5015e02b44d7883313de275454983d1038e0b9c17b81290a4a27ce228825893df04744e28b27135e077455e49eb897a1ada4f4c6d70cbe1d6a4d7c11d138a027c18e837b0722) (ReplayFast.packedGroup 6 0x28e44d242a1920e23f214dc09f0ee20a8414d81d7145a16b449242a18ee2027c0e880b10542250449a83930f560f9a150c09f03a202c48b08934853723e404fc1d10536027c3de86fe813f0a6c0e887bb013e049a14dc1d105360a8424e89410d1e1d82150c29b015a0744058829f14b20a842db85af07ce28b44d2838f06f22b6451a42a1815a0a6c06b81d1003200842288941147e0c7c18e80a6853702c405780ad03920a820e8c0b108da02bc23280ad03a217f40e487790b2a0a6c5608b2b06662d5c3ca88f3024d0a6e2fe80af015a11b40e481d108ca1de42ca8131038e0f241d482f10de60a6c2b9846f0582049c27687d10fb21f4c33486890f6a45144948939122624c435e86e70e161dcc18686f711cf3a3c47347d38fb202bc05685fd039211b40e884650ef216542768131038e0bc437986110fa51f663e889168fa71f4405780ad0bfa072423681d108ca1de42ca84ed05361f4c49c890b125a23d433685050fb2421c48d843720f91f4e0f289248fa302bc05685fd039211b40e884650ef2165427682c1024e04c40e382f10de6035c34784510f6a18443e887d303ca2c9c568861b164522ae46d88aa8fa702b406b87d315ba259c5248a068fa71f4c88d809b12a11f4e88f861b0136258a3e8cabd154e186c55c42c18f120b023bcca0b0bf91bfe16081268bfb17f437f812701621f4c16089d88dff17f409381d108da11942cd8771139226e43ca89da8bfb0744058846d08ca02b42df894d0b361dc44dc89d9136e1ed424d80d70136251c4ea43338fa22b02150c77113b1074605880af015a07443d387af15822cac0ee87d122b227620e8c019004202b40e882a1129a290c54980d70936292c05342a1954212744d7891683a3049c05881d1093a0b0449a41d1824e02c415081d105822b020e8c127015a27bc3ce80d701360742150c12701620b0459540b1815a1c8c487833301621bfc558877913de035c04d85fd13f62b4415087ad0c4e2c9a3bcc0b1121e1bfc55883330e4611b40578465015a2cbc3bc878f039224f409346ff866602bc05686ff0f6239fc3bcc0b1121e11b423289c90b361dc237fc779066502c619980b10dfe1de618f83e9078a290237fc3330162049c3cd878d0ef2243c391846d08ca26e437f915f0ee11de605780ad0252241c0e383d1158902c6199890f0e4611b40578465015a02c40e48129038e1de41e1893d8b2a23ce28387c4816324f447e890f0d221a3c49e83330e4611b40578465015a035c0a380b10b36165c3d884fb137215a40f181a712e502c6056829f136223cc4aa80af0526407c7a69099212a05dc31a853308f602c422e4955866617f44de80ad01ae026c4d6890f0e4611b47d185a50c4a187c7d089cd13a215a48b585c7225917f605685fc927b0ccc487872308da11940ee81d70ee2166c2cb846d015e119405684fb0a0a1ec42b4849f1312069c474c14701ad17f604e80d68667243c391846d015e00642328029015a23a44a681c914da25542ca86f30bfa049c19988330da61b542b48117145a069c4ca878d135117f6391846f08da255448788e9129a02bc05681c908ca165427781c707921c8417882eb09da13a4379802d0056006401080290d221a3c3e286110df213e428186b70ad2103c24f85d1145a035c2fe80a7042a084c08b839f034e3f1c4c481e51279255648788e9129a290c5288a9309361eb4292494d929a2ac44aa895a929b280c4b5894c940707945014a51921e23a4521849b0032008405680d7014e292c5498723024e0a848a38a031561292e292851f0f5a1b4c4af4a4393de245a474c90f0e4623a452189410f621d8651f8127063a1d82521c0af015a07243b888fc928311b40578465015a166c4a0859491d3243c23680af0032008423280ad01ae126c053831d147e29043c4868f0f820a7c292852711d2166c4a0c4ef168523a648780af015a07243b889c91282276c4d889d503c21b9c38183bb0d760c4c37b8973119a233c47488e111ce237c3b785a50e6e0d140d484cd03492906487846d08ca049c483859b0ee227243c689da947f0f143d883e8947315b4516490f8fa6282c4874a3185ca0fa2516c0af109f213c7938a238322406219ac2ab02a20cd2507c2ab0669282e05780ad1519248617382e3038d241e05780ad120d243e24e88fc909f05dc0bd8f468fdf23a447347d38b661dc605780ad0ee2406c0d78fa28ee302bc05681b1036a3e2a37fc7d31579162e29981b902ad0bce17983e886671bfc4194127824e0cca217c0db02ad0a460e680b4824f049c2dc9090824f02bc810852f1e9e061409380ad1f52035c0d7829111b61fc421780010012288a217c0ad1f52282c05f42918a5e06143f2880701660a3e0018156824f02b47d48e791cea02bc21788fd024e1fbc4858291051e0a4c50788f91542072449c85730b161dc449088e711da23a4469884f107e28b40d38a3111ea048416f8313060a24c41eb890e946302bc05681290212071c48783c90786244c8678916945b10bc47e8127015e02b42d681c8941f02bc81081771e9d278e3f8885991b621623f7c42f11fa0a6e05780ad053510be0578a0e8667049c0568fa9015e40847a781af02ee23f419987ef13620a4c84e4333815e40840568fa9035e0a7c33e842e824f02b405781270666)) (q (ReplayFast.packedGroup 6 0x17405f4b23891210b2530c05d0526030250fc48b00e6034a4fdc59b13731c6c1e5833c8b1706e42c589b1801202fa4d7c48b00e603324a3c05d0fc643b4060491b8182002c13148a787da229a3efc4910fbd23c624689b891c3019c86e48df887a246a46dc6f321a123660208a1e91a70fb44fd4839862a20e2465c43d224d1f361f687cc919312344d8432f8dd60cba463c487225110161f6840488130fb4204440387da100a203c3ed080d138e37584e28f531bac3d446f78dca1bda272c6eb09c91dbe373876e8ed71b9c3b547738dce1dca3b6c6e70ed9108e1f7842288370fbc20d442187de108220fc3ef083d0afe15482be85870aa4161441d87de1072462c3ab219d229615989ae90fb123c5304855891a251a424c855109121c64698870907b234c41e484d91a621f2416c84d1059203e426880e8ff321343fc486d91b621b200ac8db0029206e46d881a91132294444487f914a21fa461c8e11185227e47088de908b23844224897913e23c2425c89f10951f2e46587ca90cf232c433483f91b220fa3e3c8d90f8d21d646c88968d37232434d4873918e1a6a438c8c50d351176439845c90df21c422e486d90de1172420c87508b920fe436845c85bf210416f483d907e0b7a3e4c83d05bd00563e480148f971f2c00a47c78f8e005258fc0af015a0722557c3ed087a176c01f8aae962f11dc8784b1380a2104237fc3f50dfd279637889e4961f1bbc765459d87ea1672583c6f122dd1ece37787b2960702bc89a4aff8de2447212dc6f104b505b6057816c82d302bc0b4416f815e05ba0b8c0af02e12bce21e911688670fdc219442b87ee10aa065c0ad01952bbe05690d681a702b4069477f8dde1dfa1a1c2b306850d0615983408f0f1bbc3c347818dde1e020b5c0af02d512a61fc84a88f0b1bbc3c240eb856e03aa16ac2b105a9183e378860e95d71bc486a46138de2184a305c6f10c152b9637890d28c1b1bc430646118de21842218c3f7086110b61fb842c8ba30fec2e8440d87ea103220ac3f50829104e1fa841288230fd420841f7856a07da068c0ad01a1033605680cc95b302b487044f38de613ca498c3f515b1033e24880ce8d571aac49849d5890a2752570c7b5138904763c4811c917312ac2b546738ce6160c45bc8b7113722e444d4a1f82fa036c50f80b895bb21643ee4ad980ae13542f8841495ab12242384a958a722a5255cc3ed157127fe24389fe95a3176c5644acd88c215aa45dc89f11752b2631a82770fa12b163b3867283f707ec07b440f80a20fd4264844f081d2b060298220957309dc4fd47cd808a09f42f187cc80d301a455c4abd84ee02d255cc06b05f92ad613b80b895631c8c2948568955f101c555c8ad0ca11f8642687e091631f9405940ab81661fac44f88b104ee195a054c0a9002e02aa553c3f50992015c2074aa18e66155254ec063121d089e16f869b21f220f210fc227003a087a067c0ad00e20a5c0674a9b83760bf254ac5370d6d201e46d8806952700bc08b4a8d87ea103a530c0ad0a8206fc5304a8995123ca40bd8f52951305dc0c89024950b1f743f2c8db0fc92a061fc847094fb0fd402b841094f3427c39590a294df14ec238493d815e24f2534c2b321b129965598ac70f222afa448c89111722172530c16b0046033252eca5d1ece061c7974a5d8306066c8194a598e321d8252ac7330ca5245e01c891694a3343468187911a1d0cfe15983c9067d292e0c7817903263cb2524cbbb176a1e445db4a438b521552520c2b3067d28e635b89c907f611c251ac2e5053928b625186b69187230c34d4a0b82b6003c1334a07804a0882501c5d30ca127ee02285db0f9927be3bd86b68113009c23840878112000404349db87ea276c2b441ed8fd2205c0f649db89aa130c4e640fd81fa1fee46587fa900b201446c8856910f234c44349d984660a7219ec2b306792756056806701aa03324e8c80511b2204240cc84d1031273623889c98c8a190c35b49bd937a02d24e0c3f500a2113c208487b9d4221ea4dec7eb113e22c488a49b98a6a251c46a859a936f00c423849b18efa166a4d7c715067926b623889a987f61ada4d2c451093d262618f83e092ff168c2aa4973858e045a4b5c453085d259e194826492c710d424f495b8f760f9a3f6c84d0fd925560c180b692a313242b548179172205a446c8db1119251e29a87770b62166a4a0c0af01c644d249ec0e30a8205aa49cc039016924d637986ef0b2924c617686b50c1924b637786fd155d24a612880a6923700fc2f08249114f229c203491781661f8c3f288d911b620143ee815700120212489c2b90445243e01c8084921705dc3e980db143d202e45c880a920f1bf429248f391e602d247ec73304fe066c32990e7016d23e615b82b5006923d605988f3a1ce194a43bc89f1162194a3efc67d22411f66022897e8fa701040c480b28fa3010405c90e70ca11ef644f88b08b3b015c20945998b3a11842cc478388c611ac2cb47798cfe19e423847718dde0f2c4e047618dde1e0a37fc051089e104a2fec32504b11196158810906320b5214dc2b305350cee0f890e48667178410442a190ee117214dc3c90675074646587de81630b2412b409f8162027c49a829b03a20e4c23283e685370a6c04f81d106660a84232c7bb03a10cce48780b108da) (q (ReplayFast.packedGroup 6 0x141c2164b1b85862c6c09f528787ae0872942c67d250708fc306528184660952389c54102d908e601a88f904720bf2388c7110e2611c293fc3bb0ed949f600b80250449495602185dd24a9283e3858a0ea4f71b142a88736a4f30e2c1f2527780e6122c8904dcf8e061db24ccc6c506160d7c4cc4dcb8f4e0f3c3408b0e9b931de43c04cf58732119219fc15d067d33ce6e48cf519e618546784dc99b96188c30e8dc89b97373c30c8dcaa4eb1c3c3b0497f8a5625fa939c535091a11c2938c04324df09f405a526d800202ca92fc3ef24bd18b631687cf10d1496e2dd925a8f071e0c2ca83d10f01483e9078b368eef11ac2b545b18b621dda8c6c03b231949ae01c9269832202ca3bbc48d0eed3f567ea87da82a7209c3f2863504ee21b405b80b502a6001413352678f961f9a932c6410c7e135426186b6a4c743bc878401581b60052930c1af017d497e5a1863310dd0cee137833aa4bb018c8dfc039237d496e3a68568a4b3123c2cb52579156194292ac65121ce02d2929c52f10d9437606d90dca4a3010405a4929828a24a2927c47b036a030a914c3f72451493601180a6a49715040e749138ba6244a4f1c03f08ee10e459389e3080d24f60df893ca45b1b7c916524983e20812923c0e105f92d2e5a58840a3a30a348e85245a2be15fa520c7151481441e8838204a48700d40828224a2b311d48ac52418046045a91fc009010148f62e386b6a47714fc29e9204a47314fc23852378096178c204523580ca11dc05f486f90ce21ba919c85915e548c6278842c8c97192c2aa522f91421fe48d2522d8432452a915c57f09be10b2914c4891399098e31a8262a44f05bc452816a91c3122c036912511c210b2912c06d07ee112446352238e5616a42ac5221a1da487e1498b16a43b21d4445521990ba21843fe87e1243203e256ec04900c610e456e521b8ada15ac36c87110d6d48660048082a42f036c8e152158e36484e1e58780a42301740248adda31a2b7488b520f879205ba88bc049222d483631c8670a41701dc306842aa41306d42d291aea40f15142a192058bca17ac35b520380c600ec21d918d24031f6c8ffc863168547f686991a50ff222528fdc0c323f319c48fbc8bb0fed47d601d805d231a1f743ed880721da25aa7e3c441151900561f78065035e00547e341f78476173c0fb51f38b5a15a28f8c6330ca147be2968a0ea3b301441fa8b13151a179486c91d921ad050e0a5814305f947b63f287d2935b1d048b889aca3d71fb43e951e98dae17d28f2c7eb0f7a47928f3c479107d479631a9114a3c70c6416a5173a2e602e28f0c3ff156d477e01780d904460ae407b4297852e0a6417e51dd898a45c28edc5350b5a15aa869c5a521a547662a28470a3af067c071816ea3ab11c40b7871d0679474e3ee87e5166547460d680d283f707ec04051cf8072064405991cd8fce216c57951cb841e00d28e4c63304ee19428e3c14d238b0b8c0e551c3836214cc0ab51c18b7615a20fdc1fb0f8d46fe0c49127231925ce0a48972a37b01bc03882fc953706f454d51bb90fe21ca8dcd17108e1138e25084e3096e200444244d189a22a328dbc52f035e055c4e881e89f9b14bc0d78fcd02ad46d601282229e27272478951b38292050417e4ad587ee2b528d8c1ad017d46be8d291ad83d2205c3fa51aba1da469289fc04d227d46a603b82fca34b11ec8d2496b835e25ac05f51a781b603e28d2c1b5017d468e07191a1809a13340a38112a33f13a4254519d8312466e21b9190a333019423b81af02ee465e05f90ef0165465631e8f13815e3c4a452c3c91149464e1249100a32301142ed918fa2e602ca8c6c13b01052b5631e8ad4a31707345a951898ffa1fa28c1c1b911b1460618e8254a2fb02bc071811122ef082c01a441b88ea180420d5175816a45ce0e68406a2e3190431f86b6a2df1b7c16c516d84de389a8b5c26f16ad389e31c81f11c4d459e54a86b70c8211c28b0c6211865457e4368898a2b70fd423851598c7221b28a3c43d228d455e0178220a2ab17bc53e4ac1899210324a4cac105a9046e23b86010526107c4a48b16822b046c00d8114a2a7002c8725147807209248138add121d44a62f685e7225145162a186b695031d4c3a08a9515021ada89ac053044200bc0895129952a15b42b5874113d5449e54280b2a247065c25887d8a23f10dc88d511da1de2c5a48dc7eb0fc620ac876891aa2371784203511789621012889c7e30171105602b85ef0829440e87780b88f0f0f2c38d8786a1f3171c30650f188fa29825a1c47516854386405845ca1bb14cc150880f02ad4366320863f21af12fc26786b6a1ab14bc0ad50d38a56154a868c861219f1fb405950a390c6215a813c5e1087a101a458c8b110c9402e25580f89ef3216c7bc4fc39f863f627bcc0491ef13f6e03680a28eef1ddc2ca4fd981b606040ab4fd5a1da02fa7e6c80b0fea02fa7e3c7f1017d3f0e4028b529ef3176c5a94f13891a440a765c44f15193afe03680349d431cac3294e8f89da10aa73fc88b0aa5389e14982629a1f14ac1504d0d83e600d25abc197008202e22f8c5e90be21ada5a9c4b108112d3e36885c70be92d2e45d8670968f43ac2978157002220fa5a1c601083d2cfe45d8868966f038c0b54b33807202ca597c635107d2cae29988d8964f) (ReplayFast.packedGroup 6 0xd29dfc05d23494ef62958554a77711c44d4c3f91351473601f8277239a02d29dcc5b30a3d4ede30c841ea42f05d490b51a782ea469a102c081001608124e6c3f50986156c4e653b58ba629f29d9c0b5235746ac3f153b180e611025dfc601177d4ebe1f7852b08e620fa9d6c58d0ec1497e21d925ea757174c20644d180aa112c26853a988f648aa883d107080d4d460da847b0b4a14ac9a840bf88f602fa9d3c52b23cd4e9621d8b42a35f06d48d752a180ce2754950880c9a1b038c0b4468787ee01dc68646858d0a1a1c23853a38e0e1cda544c6cb0765292e5258a88a74315dc991539f81ea1534982539d8dc2043c8f147358c9a1cd241cc6e1021e20e29cdc36904060afa9ccc4cd05a94e5e40f87eb01694e562898110a7271b1c1d953918d820afa9c7c6db22954e3608481a4a63f1b0498f538b879e1e129c4c78f270f1c0c3b75139878e0d0a4f9c7bd227120964f98b3284cb1c0c1d888310fae1fbc472876f0b4a1cda130c82521d60994130845b001e056a9c2c89f119d49be022926f039a48da871d0e304114e0e1e79274a7031d442b6470b8e161dba8e9c03900ba474c042537f862e1b7c10a82d6963f10ec405494d963e25329bec31b05a94dee18d86d522954de60e88080a6ef00340604925924e249401a52a1879a4a829bac4cd0a3d26060268980916f1b444af46758cea22dc2be5351a6a215fa9b9c38f07cd4dc60c880b6a6df1d5c35b53678a6a12049b3536d80fe076c6d15309866e0a7202fc05f26114dae02f813901014da60398034a6cf16bc2cd52e988f64ba287ac18d21e94d962458073135e10b40d684df0afd4d8e18c82d09253013c4944e8f890e3a3a98ac4ed26294d860328b42a69314bc9a4535f88d200d29aec1470151119636a84649fab3f54041535ba4c624e23fac47d036a1d9c3fa91a4940f005c5035359804a17dc8925193807a464a45ec475083d20b6338882d11794d5e23f844726ab01b489253538b8e182a9a8c8a10ff202fa9a7c7eb105645b29a6c26f11b1480623f933a913709bc05a480d80ce2b623fac7f70fea22ec44d85830b0a116c26f866f0bfe10aa22cc06308764804880445788ae004422c9349065a20349a5c82b04cd4d26196818702b54d1e164821ca68b067449e5111a22202da98bc639262d4a662f685e70d6d18be37a83d70c5e18a412285d3043d19ce0669121035a0a34339510d8e6618cc47a49b7892201cc3029124908302bc2a28339136d202e23b929888bb18d413a832d08ba2104405882b02b6003c94951098096443442f882b0f7a178c0f882710c6a4424949865505720ca439183a4a5eb16cc97a53438a5e05ec0ab5341832616942958aa0a56f0114202522b8a5621d487685a5234a06d402d922aa533218c8768065253202fc26f92b6a67f11ac32d856ea67b11fc2dc933b888a127a20fc063083d4ce62d7849ea66f197c2f285eb152a15a245cc17311714cd63ac81a4a6671c5c6e4533190be1ef4327532f8322466a996c6a109b94cae87b8998a6530644867c555219e2252993c6b30d42171c20884dc88830fdc22088c6a64b286c05952af80e61a5e1fb88c689774abc05b44b589761a5c25a532382461ea2990c54b0d8a12ea3b5c7030ed54c7e18386f6a35301d48d4531d81360c8c0a6531b88fe12042795319837e05c298bc7670cdd4c5629a84870b294c4e0c1858aa623112c206530f88a2051c2935307888a4c1a986c8db0a394c2e031843901054c260308958803b00bc00e81169527014c5498224a60f13b428e5305894212da97ec3c325f94c0e2e08226a60305dc94552ff80e6122c21652fd863e0f9297dcb7925f32dd43118b64936f26dc0b752f78882103297ac481093d4bce41082c2a5e31f9c42d90278096409a977c053022e4bb60178222a5d711dc94c52e983722c9a973c18f01652f4e5b78b7107fe2dd25decbbd178e0ffc5e952e5834604528a7c6bf0ded3e662b086d90eb53e4e2c68d1f87a21e1261dcc3b1f26176c7cc4c3b8bc217747d8436786c20d9c1aa8d8a987330ec68c8c39068e30f268ccc3b06960d4468c4d1785620adc8a74c3b9876345c1ae8d1e9a4f349c698c27704ea3d02693d2d11e9534769728d311a3a0d1c69352e5a5ca347c1a98d18a5cb0d341af8d16a5c715dc27152d5821e4b52970c04501694b7e3a88570a5bb215c202458ba1d643b423d858aa5b701740328e94a31f01148c752d9825e00d246fc3ed11bd4b5e3f480b8a5ab1b8416b427b84f63d02969c27f04fa410a968d06f04f24132967c89f11d54b363eb869aa59715d43d440c580ca11dc06252c990862372963c04505221012962c06500ba3b62961c05d010909ee13d8f34a58301d489252bf80a60442923c053022a044c1589246a57b13cc2128526a5770fdc91288c700e6035a4f9c05d13e54ae60df89d4a56f06b42cb52b59362055a959c1850a5e055a958c19725224abe8888552a55b14bc2aa52ab89f210b2954c065083d4a9e1e6829ca3eb05d48fa52a58e2a0cfa951c04524d14a8605180a50466050a94fd10f0ab14a76242849ea5371d9c2c1529980ca10727ecc52f1fb1155e4488556901f203c44a52979122154a0a2c145252b0b1408852938c6a099a948c041032e02ca947c06308394a360c2928b808a02ca944c449014e))))) (q (q (q (ReplayFast.packedGroup 6 0x445a402c183032a3a9a277c0b9039a10120e1c04503060cb494a80b8828309bc1399056826b445c4028fd881c301bc0e184ef01c2050409a48e18bc207c4883482d8de210ca40ec19121a51f6623a928e86df14cc41f42af8a5618e48f342ad8276463400480f6854f1f9c0e887e310c611cc9db8a9c84d314cc0d88158817b0adc159816e80fb011403e826b016a1fac415826b105a09a203ec0bd00fa386207ec023019901f6153807d008a39340c780b30fd620ac42590d501fa174c3ec918e854f01f473282a707fa39349cb819b25461fac415884b1c5e390402990d501fa174c8c7843527de10f472e88e11be103f615582a90cce1a44391836f1ce901f607e807d1039081e3ac81a10a7639aa03ec7590ba60a9c6f7807d1c8217b42f38a95040e38d40bb82af231e06b421e89d51be1081e3ac8e7080fb0ab4154804507da286c71a8177055e02cc933918f035a1fac4ea881f1be201f41034a1b855a0aa402293d50956102442f881f04de082240ec0fd0ba60ab4154804507da399450d939703224a8c071819d24ce463c3f587e7103e216c20484ab23e6081c40e8e40a3e710d402d824500fa44fc6f84e71834239ae2dc856c91c303544704bad81c6067440ec0530592046207ed39b0eb2199c346846b1ce2207472080fd0fb310d421e8df101aa4f6207ec3ed01fa38d40bb82af0fb206c425591f31cd503f615481a127aa15b42558497093a03f41648baca7370fb47328a1b272e4a8c0c8819d127a1f8c3f48e6b221e14ac2d285550e46199c346863123ce39c28a2c5452289435631890d4a72f388c9f08e64943738d450d8e6481fb388c0c480fca72311ac3335389803e00cc10e42af855e0aac0228177264a05529b6c0e302e14d2e2318666a2971b7c8a553178de604c417e5307873e05741d3436f87b20dba40ec2ad0552011413785e1103a20b2562c479158920a621b8406903b20a440e8208a5cf0b2410f51078096441a132c78d04c94b560ec936ca21b09fc8864b1b860a2c6a00ac477002925ae0ba896a9f9b05ec7e64fc380923f0a8bec05322f946de0bd91b6a5531b349cf4d1988f24c5a1b3c3671a314a260369288a30714cc8c1525584fa495222bc6c32735004e0098456a4f316cc983495584fe25520a2c04d0289468e18a9278a23f012c88f512387da448a5a9c04916a5467e18393909c930ec49c44cf588ee4aa2385c3b70e15283e1db8a0e955714f48cf480d9556101a3e5c48f038a0f3c069466b81aa203227ec31925a90cce36d8cf4817b02f402283ed1be201743e582698d1a39c205ec0bd04d20a041998e4084d309a405e866b0eb201141fe83ed0d1a1a4473887cb00ca39749ab84470bee4fac2e3860d1c920b940d1934709fa17e416683a684d302f43358759008a0fb433386310c7a39c43e580651cba09a42ff9356905b0aac156863904cd09a623e82ab055a0a4c41682688f9711f414987ca8f8f2f845dd879917c502f633587c71cba393405e80451c6a02bc29d827315aa468a4a4c949043d4a6e21b8b428f970abc15687cb0fe6030294ac7eb0c724d2a3e3ce4d008a0fb415782ad00ca1f1a717c5e11c5d1f1e3e387e325cd468e05a8e710fd618e441590d49c5f011413c8e2f0169435615582ad04e6099a73ec19f2345392e09481ce817b05dc1f682af05560ab4933928b0fd61f8c41590eb02aa056c05e845b04d119ae3358e6481fb011415782a901fa4a2a724ce2300da11fc21684df0d1a1a447388e750fa611f43f18875244a39ac71ec1b50b4e1d9c2c24e33862a0fa2199c045055a0aa41378333008a4e5a717c7eb103e4f8a32ac8a90ca9231e295857e8cd7231c738847d07da19ac7358e2f07da48940c8926700ca3972335c52b254616940da87e321da21d441f80c30cd6160a717c8c71ce201141f682af055a37c402e87cb0fe643c26fdc5a3253537de0a49294918f120c1f6819124ce4a2c02d806500ba1f8c6fd8df7088a231a6fdc45109064f841f6819124ce016c032928b0fc637ec8c785e11c5e1fa48878a1b1c6538be72493f11c7937ee0c8928b0fd2443c3f5881f0fc60fb4933805d00ca016c50d93e1090610d46fd8e2f118e38cc7248e3da44a4ea47254e339c4644fc72e8e3501c602bc0a3804f07ee489401a820b022e12ac8698e6a9c5f011415682a90bc209e41044dfb886a064494587e307da499c02e806500b6120c71788c79bee0fdc46393a91bf538be21a819125161f8c1f6926700ca016c50d93e1090638bc0a38e5d009a029c24183f727b6489430493a9009a38f473e80e3033a051486a4e2f9c5e48949d48e32a51b1b7c2f950d5a2fa095250dc185251a286c86a53f18892392286ac2af05564352933c2af055a0114933928aa7df10dc72a53ed809a0fdc05780e326b200d29f5c5c715c94fa63fe87e90fa54f9e3f192a2a7cb112489f53e1808a0abc154929109624f829a3c053268d462e022918b25214f8e15682a9008608229f0c19701fb03f43f348b9a56e22e494553df87da1f629eec13b01ed25060cf8940a7b711fc9aa53d98b724a729ebc53523e54f5629d81a10add4f4e22692f4a543035495053d180a2113454684ab279f169429592b0a79b10dc8c753cb831246429e4c47f08594f1e30082931add4f162438470a787207441453c18206) (ReplayFast.packedGroup 6 0x1d4c4d654b581d252d2a16c319285952260df80d28f074e94a44926a89d3118c2d684e90f0547ae39585a90ab247ac44a52598a8206fc92c4aab81d22aaaa73c7e310c64e9603193a4a99306c490b8533299153961948170a99706c459553ab91763462871c27d057b49443f387fb0312010c15e94cb01fe003c25593ab21c5538e21c925ca9c3038ca0154df8a5e05ec521525f80c611d492f54dd807a092422c54db80c64a6c851d0a315e522f621b8ab88c5b18b445e54d98e2e172432354d7a2e2528222ec3f500a223e2009c52f00261172a6ac4512541534e5a3888aa9a3014422692a0a99f09c413b8f38a99b28541008a2aa8271774a0954cb808e062c15e80f684130af410450e3832a0af487180b8a90b09d4a424e018c7250da6ffce011bfe0bf2a64c8071132160aa63cd5519b618746ab502582fa4092a62c45128b552a60c894a8a98711449ec4fcb8de61482187c30f0306066c7e551a1834646827e7c17703123f3aa60c1911ff5496e266925aa97f04a40e554bd8eb25172a09c27d0c661f429b7c18915913af63a8945c8e8b1d149b742678592099a756c19102ee3b0a402c8051d7a05f4756426780a6504a0aac15502b2003c22d8266a97701748c641c1888a1504a558697038246a2925d24b02dd52e61ca8116a96f11542d787e310ae22e2a5ac4bd095152ce5b2861916ed26c60d789b12685504e20384050ba612aca0954b1899a4b7a8a8c4cd22a1418e2f09062a95f0de40b853c980da111c9e45471830a162a505c06d0892029c4af852688ab12042d7947088a7114c22a8a0aa95b1cbc4bf548ba9161482a33c63928cd52ae2d989fe9fab11ec7ea54a982ee40d2a53c1af26854036137900ca94b09bc83154a3828e4e5aa50c7590ccd37be3ac8deea7cb01b49f2549f8792073a7bfc189031e3dfaa4ed37b022d512615b9448966f067459b5467808a519aa4dc2b1056a0872a4cc48f037e03329aec45126b9525e22892f4a92b12ac9eb48d9835e2362a49c19103123aca773c18f03223b9aa48c5b30b2d523e1fd85cd08e122964a09107114a4e7aa1cc2b12871514e09d9452a91b1a1c54d5453810e514c156548b89be1082a44c8630fc5521e3f7876ea90b0cb4949800f02a9520e094814ca90306248c74bd78eca29243c9879517ad444e157819b222551fe2229124839b2d5c0e68b52958b0a4c562547d88f620faa3dc3d7044510c60368430a8f31abc3ad54778e8a1d5c54a86b7097a13ac56684a9004610b2a3ac6330c9d51ce0b991909fab01747ea52bf85924afc9a354718a6a202aa37c6330e5a065447a480d8bb62032a36c277127151ae8d48696a8d318cc557546788fa246e149891b016944360cd910c84c30cb40c18261222551963f288591171518e0a484d30a4d51862b489eb899627aaa2fc19114871cac5214c0b808a15a42b684ab02e613ba5aecb5d093a302aa2ec53b034215b2a2dc04d254151666f8807307ee02b402688f925414e5e1649396a73f067c9cf539b88f24e6a9dec5a5277938be2a08e2ea8af068c2b85455833e24f2a29c2450572087a96fc1a325bd44563199114905301142ed8828a8a313342dd92bca89f065c39588f4a89b10e454e497380a625ca1b7c47306dd4c960bb93252885512e1fd81f5006951261588116a88f08fc30854458a7605c2a21c1772385510636b85faa87f128c279543d828e4fdaa1dc147099a149aa1cc31505f93f0e2978fc2a51f01cc245912524ee08fc947543788f20dbaa1ac4d3059e045a407d433101e3f62a19c52f096206042a942c7858e0452a18c6f30dde16623e5c7cb0e321e02587c7ab161d50be14283a6a85b4e7416a86db0ae150ae3768524a853092492454278c664e9a919d2330fb94afe01792bea43318cc23a883ea1fb12bc25690fca22f00fc09d91170962063490c54258f860f9aa11c3c50f0950860418085026e091497740e5898203929fbc4cd27ed507e42b8af2a53f4a7c42e541d8e3a0d02a0dc179065a09a2072c0e5155550660fa85d0a397472c2b554178e9215a28ddc4a123764c12a0ac6330ca5504e08c802f0449504602d9120a81f0e54111540d87860e3c1f04263904e098aa05c2b1056a088aa04c5db12550b461088317072a0b4288dc04b2235501e15882b50d4a1ad42f98222a80b094412782fca80706740b7540182520bf29ffc1a30ad54ff6410931e901b18cc40643c7878e0a729fdc5930f894fe6017821ca7ef0b249724df1891637c207ec48f037e03f40b8442f82ea10ba9f8c52f27e14fd62cf85010b354fce40f820583a208129f8c17b0aa54fbe14c81c515dd4f8e071819d02254f869d793db91164d0273fc52b0b4a06342588e7ea73f14ec2b7539b836214cc2bf50e18a66438490b445d82f21172422c8450f914db60c6936ca72f038c0ce92bea6db12c486952a78a7605b2922c52b0b4a491294bc54126d94a5690d8470a51f26bc9539276a3e706840b651e787860f828ebd1570ad61d5c54a51cba2ae1d2454a51578ada15c42658a94a20f14ec8eb50d58b52415e1ec81ea9d4f02b4033804f11f139c60c4817703223f2a735c21b2395399600d91569cbb0ac415a82249c8305c415b80e922e138d629781850aa938be0df8aef004605c26f8c6f10de601cc2194defa67e199a50dc4b1252e)) (q (ReplayFast.packedGroup 6 0x132483f4047981641fc020818904fa438c92888f520e61f443f387230ba61feca2e840d204212ac8d3400b89361254605907f154e13242079051081a3d3c77180d7008e174c09d8985213a1a3484d824904fa439400587d2930b302c83f840f1dc639dc0938e7b0cd22614264840d07ea547497f86930b8e13ac2f59166aaaf10f488b5453888a4222605cc0b21223d3caab912298173d3c0c480492b163b8ca71813b2aae4224059918f237e1f9c2e9800900ba07443fd93dd1f52021c245820120a2514c6059577212d302e13583f7024e4c94810853b0b72302c238865d0e4618c447a909aab173d3cac790970312012405987e321da43ac90b902129863ea4ac591a500ca4222ac7cf4f2aae48948448535298652dc7d45557ab22555c84b92252b1d56467a795912122565625893ceab233d3c02495912042564e06d9324ab233d3caab94c31f52562cac7c4372111563626593d6ab1701240c480b30fd622ec29d812707ee11fc912935708e2425c2ff86770c6211ec84e9589852619c2aabc43d1dc5050e05480a500d6050a9ccd22521112bbe14c8aeea71f01ec06b513d8dba1374359912ca2770c5c9c7473d8466555a39cc7390d2a1cf26c5c31b2731354e1e181ce9a9b08449bd4d4986d20d5c6c5446388c2118c3904cb1a27a44ea657ccaf1a9232c42bd8d52995f35346578575196d35362bb85791a99363e1a4836306b6363aac3c2e505ee13440a65573a5a23d02aaac3f50bca459a221c051088601b40534fef832206247f7552d84e655caa89c7932aa954061a99500a3ff10dc8ff54638df6518a1b7c3ef06dd50d60299434a8b3111ca2c515987de4562a83c3212a59483e071920ea96b015ca8946cd80ae541a161c6cd0585150e2a194b4a7575414a68467388f219ca8eac0af23a919d623c8674a487014c92151df8036477a90dc46b243521be31c886f274921a69d28601275621a24a8c5b909a206944a855858e2e11c23efd51d00e61f7aac1c44b154d560633d85948feb169c3fa53758b724dd2abfc4bf099e110474780770b8e43e486b853f24514de6ab4951c80171f9c0059378aafb111ca2d526da30a4a2a915d22b26a21f8c936498188922602abdc47b21da20fc00691a4aaf314ac93585a50fc621d49b2521987de4862abbc445255d55d60c2847d035e2d1c3f192690002000c7e6557384ee41baab8c6b30be955be27a92fea44348843f1556d84fa18cca915563aac6215a26bc4d72ad701547e355698cfa2bfa48dc2771235559e2dc853b099215a4225840d0dae2a9c057915b0cbe54e2ab2c0650fa61f8cab1c86325352c0e29d9563160605baab1c47f015e0fdc29d8471004603a489285cd0b72486a581c47f01ce02bc1fb853b08e2558c58191250b9a16e42b584a324352c0e01180731605558e07392ff085a008c581d49f1605039e03a80e7085a04c4581536190161f8a59fd361167e5586300863308ea19c2aafc68f053d503ea078220aabb1a041e78780a2f31b5c8bc85faa5a7006c01180a4a5a34b4c968555baa420a72aacc3cd0545555e1e69316aaab1e2c3c88daaaaa709f482250d1808a43442045551aa9e3ce683d85dd1e71553e2ed85e11e7955360c69208aa9701dca7951ed836a02fc8f687f0aa93169c3b38b811a3e2f6aaa3c53b28c9551626685b92a8714ec0cf856a8d071a0c11f94f2a9870354a615541903a06448fe8895000254fe3f69268a8071514a01553d827646baa9dc27f032a1f42a9cc5c90be94f162a080af07ee4f12932d26522b5476605791d8a70301141f6852f27014ffe2d793fea70320fc3f19380aa6f005c03b90f9082154d62269338878f52640df80fd00e20f1c068533989024ce2a99c1bf0b3554c62d785350eb2068c2b645cf8476173c307552f835e48d2a96c7c1117d0b0e18280f3058531768338279208930e62f789c086cf30e41b38c5d18ae0d2462c4c5d86b60d3c62e552b80a60b24112412b825204ac0664f299ea63c5c0c08f28aa531e2c5dc552797ae2f6aa92c63f0ba14aae28792aa84c7098c3f855238e5623caa90d121079a03328dac04f236a029a9c0c185016504be253812f01d5054e2dd9380817f017405f40078fca2af40038152aa3f019c17682eb1d4e0a7422f9120aa3b01cc2459124811302b4248808915dd546e2668114aa3309246f95369815a0ad415b83f726d1545e31e9272aa2b17847215513856a0ac42f78222aa2322fc293550f84de390aa82c0ad2a095436363950b84ca0afa604c1751c71075e0eb81db03a631aa0ebcc0903ae2faa104c1f1008e0822a84c27328cd541e15a82b10bde0892009c27500253afe15a82b707ee3afaa24c4cd289103f62a080fcaa0b019c22e550398e20d4c62e41c38342070aa24c04d028e5122a80c6c7274553fe13b8e6ca693036c7e641c38a7602f2007c04504e602e40e187e3001e43ac9a4511384e6444a8e1c177238553f60c78177204553ee02280b90fd61ef488a54f9902207a28e1d0eb286e00448e1540381c60ce4a0154f789562eb2a7ac625159153ce2e6860ca9e307a44638875102134662ff8d18a9df06347ab54b589d652d28ffc80d222a00048ff88a8a9db096c9a985f7044153a605694e8a9d705dc81554e78072539c55e54e9891e26b629a85ad126a14d426680e527ae) (q (ReplayFast.packedGroup 6 0x6d423d91a5246a030c00490692886404c29d8ad5052641c2073c04520da2c0c835809f0bb6039c3f587e30fce1ef487690eb10b6102425585b929863e6c8d280091562510c3189013181714ec2634ab1aaf62ac432740e7a0da2c0c835844708fe394c72787d31fba55f4073930120252c0e23f85db008a394c727845124d21f8c3f3885b10522d4c8348fdd2afa26c69d48f9a83db49ac0c881ec930b084489d46bd8d7a1bda118c231006925ce38b877e921f068c6f748b187da0aba450c78f03d521ce0568491221521c682482491db5200e2df92008c8f17cc34f86468e831a7c898463d9b2e0d1c6d5463b8d661ab42a345c5807a50a2263c3f708fe11c20b8c2f105c6094a023c3f5247646e2005c4c72122011c00594c31dc5049e3a0865b0ea64eea005c17120fe17148448439098e4244093909700163fac02385af0a6a3d3c73b84cd29d215aca39909a8b8b049c84b9577008f131c8488127212e16bc29a8f4f02e241fc7d4804701ae4ce421a94b724024222023c127212e4e642639091008e3d3a263c127212e131c844844525761712301c43d27bd17162639089024e425c2d984812675131e09390970b66131c7d48f4f032205c483f804500163fac73b8e7b01661f8c3f3886303a2216c21b911f080e101482884ab00a61384a6a8ee289c3174c031890f0106508430c813707ae522a263c127212e12047a7817120fe01140058feb098e1f8c87685b3233248d481081ad09b7150494b8b3713f5131e7a7819102e24a2c83f41b3807222c467a4055890201541fa8a8d0822131c26d89c9247217c20acc63d091a456a093c1592112111423f81b32122002c7f58e771cf6049c771806d2afa10b47d48f4f09be135e23d8297832248aa093c00b1fd6134483f8127213606cc84891cf1e9d049e14b90211cf605648448e7700163fac26b8fa92afa3b8c0d9909109a241fc7a7803f24d64c943f380d910b639ec73b800b1fd655f477184d120fe10f403984452a3a049c88d905100a6512c343868d0c190a5e73d8159211239dc0058feb09ae3ea4abe8ee300e611fc0d9909101c63d3c93587e70fd2216c887881d095613840698e7b1cee002c7f5957d1dc601cc23f8127088a1344216951d20fe13c411f843d22364144029944b12e60a5c30644e182b2422426b8fa9036642447a78e7b1cee002c7f5957d1dc649ac3f4910f103a12ac3f3885b01c6049c268907f087a446c828805312e6523226bc159211211fc0d9909107ee002c7f5812708f6135c771804d00da111c21684df0b4a06d446388991142201c3fc89b12042038c01a868d26b1135e7a78159211211140ac908908fe06cc84881fba7521f8c93541b383f64274270800b1fd6056484484d720fe049c0d990210a762b547a78ab9213506ce270800b1fd6056484484d720fe3d3c0bb91910365039e4a09107033e039ca4f44e180163fac0ac908909ae41fc73b8e7b086a10f4771945b1cfa3ea47a79021044f05dc11341fb83f63d3a113c58b0fc64c020fdce7b1cee002c7f5857302b242240fd82272042135c83f83ed260238043f14227833e2c0a0fdc15928a506de0d88177230e4c020acc1591e9d06ce346909a82e3002c2688fea82b30564848800b1fd6134483f804508e639e473a819125461f8c3f387e910c621d49d781d1102e443c9de881d0d8a1c142568171035a06d40db81b31f52275477180630872107ca268083027a1714116822682e31c142d2852b08e6002c73c8e75118e160c0f481eb09c20ec4185863b10e621c4461880311da1f2409f8dcf0872180c20f415980163fac268907f008a39e473a8549099a16e4aa190210a66011c771843902ee4c040d8932527be463c3f180df0d9212dc875836f10f205642e1870d1181011e2dc800b1fd61334aa1902109a241fc02294c323323ea2005c17121223d3c0058c0b20fe07ec99c9535086a10fc0238ee283f7302c83f844b212e05c4848898502e242447a7800b1dc61f4c3f190ed277e4f647d44171981641fc7658ee300a207ec2269097151a12ac0b84ecb981641fc0058ecb212e438e22592f49d973d3c93587e9221e205c3f190ed0016302c83f85a5103a4efc87a84ab1f5206b42258485019a005c5464ac180a23b2a0fdcc0b20fe002c9e94171a79e3d3a005cc0b20fe112c0058ac11dc604ec01d9091031a302c83f90e31e9e4a443f187e70fd243ac0e887fb221e05c4546805720a2439481080db242e425cabb908907de018c0fd50e5981641fc005909115823b8c01d813b21c63d3c94887e70ff61fa48878171151a005c2068817090a0fd409390e5212e169487a81ad01a6454c9bc9088a2a710ec92e50e5890a16cc2a081bf08e2166c06987172ab905c6242818d181641fc1fa8e77024e39ec25584bf099e434c07c91a7212e036481085b30a823c4c0df84710b3605c438b9212a1c7002c06b8ac1a122302c83f83f51cee049c73d8051089a270406a8a8d1e9e3ea425586dd252255043f1909721da12042d984bf2afe4224a979235204206b42a08f1323b2166ca6c8470930b302c207907e808f4974844400b981641fc24d800b1582127424d8c0b20fe39dc73d85d3130a2a3402880571e9e3b8c828813b21c6427402393372135011e3198046a1c71a3484d8249237e09f48a949859816) (ReplayFast.packedGroup 6 0x21b63258b730a962dc2325cb7b179a15345ec458b9e9209fc84944e19886312c2a58c40852f141489284f2846b39ac8a54231821a4f02073c2350461037611980c92ab1030e40587da80ab26b42709067018641ac02a93d901ba3b5414b8f4081bb138483380e720d210e406e44e18896030c835840f1daa132402a8aa7081a3d0482193390b724f64836849f1f3611849df85690fe2197c3f2927120dd039e061906b00aa4cf206fc175035e162ca7c40c3935a030c836805525e9030e06f8ed50b4a14ac0618f9b08f6039c83483ef00ca13848378f41032246943f887e5111a21b4325937089c301542708ab081bf030c7cd93bf01be1fc2061c0c320da14ac4d68f4103222ef476a926b0fd2443c663906f148641cc02a85bf2539331e06189ad1e822ef476a926b0fc6218c83680550d1a41c423c93a52af241a25dec0c3135a41b47298e4f29a24a84a2d9067006e013c7ee904309624db4447885b0bc210224d6c9ad08a23b52537c7df251d030e0618f408b0b1a0414e41358c8a11c2061c0c30b0a419a061ce531c9e29bc0618ed513aa4ae40d69013026a53147ee4a6f9ca6393c21a843d1daa275495092b928b606b402790131fba410c297934c903354fc44a4585a1c6015602a8f408aff4db40c68895103207a202ac57f00aa41a406a80e680ab15fc02a80d51f35015602a9067008a16148358065254646643f1901321da469483684810b6622762a08437101501562688f410b0a41ac2bf805520e229bc61c906f0c6627042e981911fba54b43e840558b0a41ac44e8f9b0afe01442268a8d095655048368a6f187241bc0c8809f1ca6393c02a868f1fba47ac8394b2b831a47f2537d043013e22747cd857f00a216148358e531c9e06440219269138211343f587e90ba62a343de910f09561b74aa0906d090229bc25f804694df1614835906f2ae6488c839868f23e241c244ec0d50aff22748338a6f20d210fc06b92ff09be3b547a080390b0a41ac93487e9102e064426892af1fba41b409d85a50afe07a45de907094df3b547a0889d20ce018c2688fdd087646fa4a8c72b12fd227644e8f408b0b3d044a8840f0b09254606b889d20ce254468c906c92a3121444e90671ca6393c22584c9154e1344ab3840d1fba404c4a881b10a7214dc59592052ae5227676a843d0185161683380d5052f3e6c02280e720d2466403290131cfa3f743e987e321da4694836843708a9039e073829720d5039e222933d25763e6c44e8ed5081e3d0483380e720de1a4434690730b0a41c244ed38f26790a5e7cd87f520da0a5c26f889c852f11ec222847f052e3d0244ed06d088a11fc216806d1daa07ec7a047f5888a4aec97a4585888a11fc23e83f700da4d5c912842d0bfe41b47a084df036a1d9c04f85a70fea16140008009113222743f28807117649a4a21866f20d6404c3188a6e977b1114a8e81ad0cfa287a2bfc44515aa3e6ca8e85ff0a56169423c8f4124d61fac3f188bb10ea15fc2be81ad0ece287c839828d0d2241bc319867095ab01749a849ad935a112c83349ad886a037248bc7f9277d16060da8fd489c33d04270833120cd1386028844d151a12aca4b840f20d65504836433180ca10dc08d42ad808a4eca06ecf410187030c83482ad20da26b4835819106620372156c0c320d20ab47ee84e12026245c0b981910b0241ac43289b18b72551a48bd28b054e463a156d4e305591606061906900c6451c821805308e6107c270901301c600fc2c087dd153a020c30c8137231e044c0c884cd20d51606061906910b22bcc56a906e89c305dc980918f054e0ab6061906881bf1f949358f4081bb0f9c8398191008a4a8c8c7912327be1f8c3f38fdd0956218c0e8885b01ba41a406f84511daa409c153904320da16cc27040df81ba41a40c893df25461f9c0e887e310c643b425591231fba463c2e980450b52152406f8ed500c62a7404182ad054e41b2156c5b3177a31d496a80d7035206fc66340df9ca6393ca2d81471f3648d497581b509be4ee483640dda2463f7495187e31ca6393c23f80c3088a3b54912945b136241b2061c445018641ac0c893df231e12ac2e9833120e603742d485b325762ef206ed07324d61fa488788170fc621d48768191088a11fc83693bf0b4a14ac9de8f9b00e6547497f85ff09be037c15691d101b90cc63488cf4855b06449de852b0b4a41cc1f3945f1b4641bc346878f0cea41c206fc44525fe137c0c8906d277a14ac2d285bf20e603740d6849d135d03760f5878f0b01030e0618fdd088a00fc7288e4d0a9216e499e84cd2576550c836901302ee06c42999301264a4f7c8c789170fc61f9c00480df01ba1b2487581d1010612dc134813d10f2175412388c106622562061c445007e027c88b91bf031204ec3e9906b00b600249ef918f0fc61f9c2dc86970956174c87581d10ff641b404382ad2886091415c82012026410c29d821f098e15a4061826b0c621c8c479906e935b10e44d690671a3314d4240956712a126b64d6906f1a323f747a08b031f3651548098177233526b624089ad1a323f724d6c09f1c9e26b268cc0632406463483887dd0d1a2164579906e99eb46448374b038a6a52da56ad3a515631a3483840c38fc6030c7cd87eb1176027c56a9071088a1a44a8e8d1920e5030e87590ed013e)))) (q (q (ReplayFast.packedGroup 6 0x1e4129809d01360e2c6cb8c2882fb01e41c68389133a094c6cb817d01360274633868d29e6199a0bec079071a0e244ce8cff01be0ac418c934b272205f417cc3c3262e16540e5417d80f20e341ba838b0712267467f825301be365c21484a928720f740a38e7105f20284282817d16fe3cba254c6f316fe384c74181851c7d037e03c838d0712146418c83750716267467f82530a1a16849c8934b026e051c28b85010dfe109417a83c302da27542cf868d093a199ca79863f0c824d5c06f825517a1037e15882cb0d6e12a406c80df1ce22de45ba861516ed037e06f8f091e223cbc796857f1e55037e57b8f671e3a037c7874af7a36e05ec5e98f0c884b0c641ac42f980f20e341c48d9704a60dd41c5899d272205b417c8493084a013c52e808d041600d453ac12f01d6129428e4a5d809e281c0524425863213f412a8a5c84a7267403c8319029a0b24129838d0712043c16681030562365c21282f527221a3433394f322e2319c28284a894bb192c0be8c1b201a3cb24cec2f1084908e6038823893373a44436c2491e69192e325886c82fb266c4ce817d25f12686087814c82fb05f40c281811e4905f67b6817d200126764ce89a102a22dcc3cb8b7a93432ecc3cb8bae933b2e043cb8b8493372de45d88151170526363cb8b7885f311bc333423985e20be411c49779ece05dc819449388d2199a11cc0ad04724482214d34b2722166a213c1972522462407f442586321a441f440b1a242026c05843598f860fa2058c079063202c40a64335992e32042a58c8a80f30c6403c82f107c106661da8334830f15e41de9386812f0d649d140799b2e06649c68c89030e01e418c82552256025c04680a1042a082c11a83570c42268c4d0803486af266c04f8034846b26344c7803480f306649c6818700f20c3c63b849b25f501e60cc938d12b64e74a1285711912061c5de83c305ea393467f8bc7063248b453a8425085208d404784930936034403c84271862378452e861d18c232741ab8c46846b0c6436f914b04364e7415882352896119c23485051a1510a64d0899d12ed109636f82b115ee171c87c83f70852109433b823508da342a53ac3190dbe452c10d8199271a061c9ce8a8d183a29d487c868b07cd2dc65b886bf16f1032e03380ca98ab2dec5be878b16f1314662a8c530f2231426f0cc63193e0d5c6244ddd8d7e1b1464f4dd98fde1c2a67dc6210c4a3402663c62319f13256188914e98671e5c3c68ca098530c3c63b4c1d985230ca187c30f0c4a4582187cc950c4e30ba0cccbbd07862f1c9ce830f08d605b419983e72382066260dcb97174218845cf430fa73a0c3c1999425179e06622bfc1b50afd2f463078c66979f14ec2b4430fa84a2f3c18c8bc7177a0f0c68682d50dbe1b540c38cff061e162c98e8cc717a215e460acc15183a188460d4cc7994231fc3108c988b172dcc5b1857916f90c3e5e78bc7177a0f0c0b6846102d2008c18c8d0d05aa1b7c35080e926c645a4389818720da33ec14b858b061e0a1c1f3868b0c1931de6638c768b170c64108866704b2162c04d8b6699f70c6416a86d5273a14725e7cbc7177a0f0c18c8d0d05aa1b7c350936322d2061c5e7866704220f9c0a6868b013a112430994b316e92f466478c8b0c4630b25e7cbc7177a0f0c18c8d0d029a0c6468682d50dbe0284143830e830f50940b98bbd07862f1c9ce83e7030e343452587bb0ae12ac6236856a91b7236c2a6854f1bb9236e6ec85511bc10d563088c66830f0f9c5de83c319fe2f1c8b4831905aa1b540a686a10d464e741aa809d0a3a061c46d868f0c1a4d5a0c3c173285a061a1aac173285a0d540c3c713030d0d569ce864b06320b5435086a302e650b46f5816902da008c23083550d16183414b8b7f20da063c7b34355850e0d5402a464b82e62ac43254b8799f615446814b7f979e2f445c3857516fd2f462bb857917a1393618c83c107c1098613982609c030f0c0e5423d878208f4a1c4c898632040c6444ca38f22328a648cc8f19221e2c6494cf3863233ca6f5c173285a061a187cd0d02d239949b141f383e608820c3c1871bd60c3c0cb90249bd7061c7944de988fa246e319891a9bb719345bd43559bb62ecc1aa8ba29bb70db41ac8b929b5715ec9914c7b98fe1e2c63d4bcf97b62f3c2bd8b80886310c421684890bed29e66d58a7920dd36ae397872d215936766398c7d0a9631d26cbc7c107ad34661fa85f298f30f0c64d4c318b3226b48364c299852186c3138c30985330a430e8c7899cf367430e8ce69a1712a439086b69a130fd4683c65f0be533fe37783c5287133d63c887971bd5208e67f86271b7d0936188824d10461bda64dcc1f038d30ce63d8c330c3e326a679c109029933a637f814c833304240d54195835651140d24187832a066478881871e3906660bf8198832b06541874c258f16341252eca5d184a30d41ab8c2094bb166452e8caf06da0d546744cc79852188c63d4c6798ce33ca644c2d50d4603aa643c5db1ead319e63386170c4a18846854c6798ce186c30f8d0898cf341c3138de898bf355c66d86271a6d310662f8c630f22319a60fd24b02d1305e11d824104612f1e1df8bbd86320f82558c5510a9e2f1a553c5510a9e376a4d6c9ad154e321c2bd8c92954f15e42bb8c88935b306460b8575183d) (ReplayFast.packedGroup 6 0x13867a3843184de4122213cead1d2d104e1e28760866b023436f9506841706347a3418180ca4a6a0beca2529de3c6206fce7111b63cb40ba8f1c81333cac7ab81811e31023604c85130132043c18c808d029902c67a7872b1e950236058807907160e2404c84fd066a043c370817d071a14342888a5d12de02342528b1309b90236046820b009e037c49288fb0a9e24da129c04f04a502c60be80b108621bfc19a8079071202642888c1a86b31e5c5ce43358132043c255817d026e0cd47a38fe3057201040c493e901fd0cd603c83890132043c98e84fd0632053404981f3140e20e4732944b013a143427d84ab07160dd409b833518f24bfc5e8433599fe0e2c15c8599066a06344d684271e910cd62cc8f151fca06444d642f982f606347e440c789c2367204cc2f90afe01e41c5838d0132127419a409986b2043403c82c90132104c06380b11e7202c4063807906b20b24aa742f98afe02641ac810d082601e41648103018e02c41c4838b06ea0e3418c82b1153625f411c8af716d60be45e9864d02f63cc257bcf2b1eb605ec6ed8b6a953701e41c5857f071a2dd45e4855117b925f670b8e030bc6383211ccd0d29c231e454d846108ce08e22bfc0c7086305f47a3442592fa42b21acc17d018e3d1c18c8079018e0d642188ce90afe2bdc395842507ba002a57bc38b071a3d0c78a84b1031a321246dc18d02f63c42270c4e10aa215346e244e19b72153c6db443186b2031c04c817d016201e41c58319029a33a446d843086b30c640a68093263a01e41c4835915ee2e0a1acc359063233a4063809902fa02c403c838b08633da47ad8f21096206346408b8718e50d6618c814d0116024c674931d018e02640be80b100f20e241c5838d09c20d6417883dd07ae32c411081f5170a14042188bd0970b3d1c7a185db06690d662708319029a024c98e809902fa01e41c4838b071a2e0c63383590de250e40f98b85066a162c32686250c46374a5c2c271209125f62ee905889c30c64674931d018e02640be80b100f20e241c58375071a13844be4b838dda1b545c1943889c301e4063817d07120e2c1c687c309c23d1a4bec31907ae0fa41e1897d02d23994aa88c5e92fb2ebc24e83e9078a0f0c6148c87177925de6f1854d1bbd16769c293a2818f02640be80b100f20e241c5831912ee16745c280c7263a33a44be8c29176628960c881891fe525f61c4838b071a30a424e84e11449031e2ce8977013205f4058807907160dd4086810305922f044be8c2929523434a708c79018e10a40fb8c669783026c12b4bbd9a46355c6a78cf51966054481c497d863201e41c6837507160e2404c89770b3a2e14086841318522ebc0be8e6918ce12744be83e907863434a758bb391a6176c6ab862719b525f604c810d0826040c5c2817d00f20e241c58375071a0f7434794390bee090421494e112fa027c60b4baf893a13825c2c0b100f22e141648cb0970b02644bb859d170a01e41c58bae884f01042134bafa63a30a25c2c1911709167603c838b0b3a25dc04c819116de2dd43108b7896d72e8c5b385511731032e1e183c1019516764bb809900f20e241c58c1b0b3a2e145ba459d80f20e341c4809912ee306c0be80b116d62f045e58bdf07fe19342ce4b6b80f20e2404c89771836188403c838b071a2f0c5b7864d16d52e1e3108c828b3b42b42ce94a4970b09dc5b5c17d016201e40c48ffd05925292512c1891ff9267638381992592025a4bec4e1144225f45158a2507fe53aa4bbc07916d60c640a682c90a0e14640be80b107120e2c1ba838d170a0f0c1e283dd1a1a166465884e1195e25dc4ce4b8586321f041f44b8383e60b5a5b5c6d50dda026403c83890632051c16b804f11b6026c0f9943915ef0f741eb499d89c2310c6258c4d0f1a431a46dc3190daa051c16b86ed00f20e241588a5d07ae0f74a0240998a360262254cb9b17462e4c5ce859f09522e9446e85751bb11cd6468884d192a4c1412b8cd6813301e41c6817d01620e2c04c88db0a2e1cd204cc0990a2e05f4058807907120e2c1c683190592053467480a1013a1124110864b0b9e423483b8f470bb609dca6348db8a2e236c4ce40998632043404c814c933b145c225907b20ee177419a48db886a178419a908d0f9a3d1a39ad049209a0cd422585db20891bfe13b908c8aff0e2c1c6864a866b236c19a44e189c21bfc2bf8d508dff15442a78d408b171bfc2c5854f0a9630aa37fccfd1a06153461a459f8f2e1e346ae458b970e30b22bfc54d1a8912a65d18b9317421aec9d1446f88de4d7a214c46d08ce00d217ccbcd17ba0ffc5e1417d8b7205f20b8c17107d105f603c838b071a0c642b8810f029a01e41c5838d0ae213f41c4804f02fa094e12781f282fb01e41c5838d0ae213f4027810f071213ec25e85130a22094c230846d08ce14ec07580df02f9094e03c838b071a15b20beca07289610b45e840df809e02348bb40b180f20e241c5838d272202c46f7850d0ad902c606f817d05620c6403c838d06ea0e2c1c4899d19fe4e449a594e102de05b401183c3262e50e42ca869d039e0b5c73283e901621a2c14e417d81be0ac418c8079071a0dd41c58389133a33fc9c8934b068a0be40be825316c6162c5bd8b6b16ea2d9c5be8b730e0e0ed4361878d0e6a4b3c3b7425382fa)) (q (ReplayFast.packedGroup 6 0x9643468e6d1c0e37cc49c87eb0fce1ef442d8af31cae18d492a86511c86174c063c0572815027617682e1056a0ac43468e6d1c0e18d492a8e43013a37cc12c8039155e02d472b87eb00ae1ef45018222813b39b435a86a52a0a035475385f32812395a04bc5b9093d023e30d8b38811b10fc53740798b260f4409887610d5e13ca034c3b9023e2562023c5eb008d005618c8079071a0e2c1c4808d0dbe0cd40a7801500d2023c0a6810f0592025c0b884d10bf2171c24d80c709c221c466e8cd30c36337a04bc31900f2023436f8335029e023c00a814d021e0b2404b80d7015a0f7412f943900e208c42e584d10bf1025e379849b0a39023e03c83890716005418c814d021a0b24081810f01da01a40a7833506ea0e34158864b1cd208e42708b9916ce2e8c5c98ba1011e1afc213809711c6213439a84b50a0a10f45cb408f97460d645d04069802a053c03c838b071a0c644d08570802b053c19a808d00f20e2c1ba838d002a20ec034809d013e023a04ec21505921e2436f83450062119c0a9897b02de037c4b789931346269c4c389791bba32542a5859c811f01a403c883b0592023410d820f042a053c19a838b071a00d404786f10d5203ac04e851128ba03a40658e3103123072074c6f11bfa38440c68c1c81971bc40c88c1c813b1bcc28e809d0ae2192c734408f90760234107821b00d200d42288079002a0f7418c838d06ea0e2c0468335029e20ec16480690436083c10a86df0562029453a80e9011e1ab40a180d52abd023e53a80e9014a0f7435b854502da035404781cf08c61a442ca85f309f62a32047c0e90d6e15143ba81cf02d9022e13b8f4280d30c6403c883b0592023410d8215002a0f740a7833507160dd41c682b10046023c045806700d2307c37880cb1839097e1fa83fb0bf1031e2c580c7183a189c30f8aa712ed093602282910811050e36f82b1247a20e200ac1430116027418c801500f220ec164814f066a023436f838b06ea0e3415883e905ea0f0c126825f0ae2147406f84a702da1c4c24a8545052d097e252857f01d5093610d820f02d210a42b680de8287005403c883b05921c2c0a78335011a0e241c58375071a0d14158814305ea0f0c1e2824d004605a406f85490ae244a427d825f109212a212fc59916fe3d22126c21b08a202920a1c31907d1032e06f85710a2202940a1806b11ba1c1a00ac31900f220ec164808d04361c2c0a7833507160dd412684fb0a22211406580a525a631e4035806d02d233fc2cc89ad07d20f04005901b21063d247f28fa318823144020825f0029211618c807910760b24126808d0436083c0a786df07160e340458845085225ec04f8e6a92f70fe41fa856d09b925be4cb89951cd521161ba82c90dbe0e2c15884a501d60fa42bfc2f507864a9c0b684dd0a8a17c2126c31900f220ec164814f066a023436f838907160dd41c682b1049a0ed404e808b0a3a1bcc1f483c3078a25ec2bf812f094e1c4c0b6854526360a5e91e82968aff086c10786df056239ac23784290afd093618c83b500f220ec0fc870b00f6053c19a838b071a0932065c0cb07d109365b48b6516f62dc45bc8b7304561e5c126483b811a0c640a3916490730ac4a1c806904851bfe1da8a3f0d26120c34446e58cb254e22bfc7211351053e18c808d0b7e053c10a883a829f16fc03c838b06ea0c6437f851710720c6403c850d0b7e1bfc08682c906ea023442286e50afe053c36f8a8d0bf20fa41e185c70b721384313861d0322339c66481511e4d23760bb81891c41236e2a094e0909309dc7e74845829e16fc03c837506320ed424e8b8d04ba2e2a37fc3190b7e15fc03c838b06ea053428b85b90dfd1c1e6ff81751bf91bfe38380de8dcb1b940a7833500f20dd424e86fe9073220c6864707910605a424e92d28dff2ea412e8bb08dcb0c642df83b48aff0c642df83b500f20e2c2bf8c230dca145c62746e580f20e2c19a862718a515fe0a785bf066a01e41c58375071a0c6428b83e9078a002c2bf86e5186a1e2c61b46e58dca189c63d46e58c4e31f22bfc25d18c5053e2df833500f20e241c5838d0632053c6258c4907d20f14626878b00150ed61e083e8829f0cd403c8389071a053c6708d5b0c4e145c69d414f866a01e41c4857f029e0ed42808d4a876b0cd403c8389063216fc1ba8d250e0e28fc1a288831aba32d40cc8847110e36aa0a7c57f00f20e241ba8319029e333c1da8a3f1a510ed603c850d071a0d143c587030dfd053e2bf86c50aa201e41c48375068a0c6438383b5147e338c3c5883924f6237442187ef029d0ed638382ab0dca1b142a8807907120d141888845076a0664423884911ca025c3c5862711b633fc2808229107a048c28b8d3291b701e41c485171a7921162df850d00f20e241c68345063225bc42288da92df16fc18c916291b7220c65b48458e0e1e2c37fc8db24f515fe286833500f20e241ba838d068a33546a18d2106221c1c4228d470f1625bc37f857f108d2116286807906ea0e2469082ab066a350c37285bf068a0c6467f8501110608a469f8cad076a0664091884492df143403c83750712348419a8d430d760e3404b88db91c615fe468857e9073333c4ce8ca48e1702340a3937e8dff05ec507457f8622145c37b86bf0d76189c6dc414f941e1c2c0a785731c01) (q (ReplayFast.packedGroup 6 0x139a254d5851b91104e8de80d281130f143d883e9063a164c87f849b0cfe163c254841328461c5c34087790112009c00f8b3a8b1f0f143d889cd13b60e3c1c890ff0b260fa418e8321093619fc33c858f093a149233cc67908d24cca33cc49b0e12009c00f8679014e1a7c06b955d01121e0233fc0210032029c4a14679893a126c3848031003e149c088897a8b27276c1c783770f620f141f482e714da164c33c867f1936354c01885910e1119fe2c98681078a1ec41f48a6d063a0b9c87f89db07220e3c1bb89cd0cfe1d842c8858d1c5e25e43bd4175929606240ba49798cf61de42b68031003e044406f899f0c3a25e23bdc3c50f62276c1c790ff07d20b9c2c9867f0ec216342c88a6d06421de44b489a303c22ca20bac1751e5519fe33f86790ef621040e54593878a1ec41f4832121fe276c1c8838f139a508c3c08f9314a616442c9869f0062007c5014a538e2e1c641e287b107d229b4384942294831ba411780689473234498f4a03822225ec29049db8f620f9a4e6c31507120f8a4d6c6f1047e0bf24d0c92123cd26760c681931e2d173e2e7860f07f600d24cac44b2539131626284d9147125f62f0904c8e0b012c3824409824210224bbc4f32636166a4b7c6f328552526230849e879b08cc1e649478502535a47cc5390e2215ba477c63511e5238e224860526a923863088b0704822b6225ed15723ae12f43a248a7a8ee455a261c4c3152a4a52437c6f30de210aa426cde51bce1e646d6484981ea0eca422c323064a149241dc39f1a3a015241cd4b90225056691d81589067489c89947f78eaa0a042494775850254aa3b6c623157d1d563a1875513511cde22d864e8e6b1b6c16a47058bc2492234dc6c30e0a170c34d47338a5651f2389c54102d51c2e3199254821b43c43fb88bb0c720a4c23e810d0ce11c2624084708e0f0e3c1f246cd8c022f5229ec4810a7a11c235ac44b22a91a6634c8ca10f2a323a34cc7930f3a324a34ac43f22a9192ea9081ca8c6f0bc40e58a1e8c5b130caaa45cb80ee1824892459d8922158c2ae856713b5135626a89cc8b171ccc867457f85520ebc87b84a4896f1fbc38488c10c6e1db2169c6bf1b560b4c37b44b5864222fa254c3c514b110262ba8e490812139a1e6c3cd28011296363835f057d0c6e18d86d512924dea24ac53f0b29109e34a8699096d102644488ee87bb1b549be429b82ba0a6a1dcc6d506360b5a099c13325b10e1e090813e86b3048425080f309ca457409f4335870e2902177c6c5076620dc3eb887f11ca12dc34c873685db044c08b82c903510ade21c841e854318e423a82a0856b0bb417582e105de37fc0bd8e0e852f06440bb8e3a85234ea43f1425f8c6611f4150423984de519a118c26f11c1086e15982b70a824c6205fd0ef017d083e3b394c882070bb41708259280d0246048826b041e381ca87827305da0bac17082b305620154348810304b2087c32f83e9073d040e107868d0d56381c048826b2a1e1b3472b8045009e4d5ca4d8e5d1cbe040c12285d3086e229a107ce0729fe0242086c03f087a43c43f887f310b20744086840682db0fbc23a886e828745b487490f0818f251c49c409d83621d9c2d38ccc8123027406380911c0d031e31c8e728123024404e82ed05d6031c14e866a818f37cc063809d01220bb417086ab04b2050c721951902da05c6222951c82db39cc72f8103087618b20a9c43f2a39050e73981431cda2abc3288e571152015c4319369274a397a0a1c039296a395c21e9174818f024404e86a505da0bac17085d3018e39b434886ab117e050c12c8c670936054c721940b002e0a7456c41538ba6319c2f0844b1cad050e06a95052a3e545472b40c78ba60bb417085dd0bb6390c72b89c104b2031a048c09d1ce6386c0488df326b6381a086c6192585024604e810d013a050c70d809105da0bac1518e731cda18cc35593571cbe040c59f956119ca189492b88b48287027417682eb05461ac435282e10d221aac3c0800b117e04340a1849709362e9c5d487911755053e87391f081230b84176825908a20242081ce730c02397a048c09105da027417582a30206043673982931c35040e17082ed04aa027435586a502061a4c086814f1a2235c46b7821302a5053e0a7816d0c3634541098d7e82db344c1098d7c829f185c3108d84821b0d140fc82b305621f043da87ad0f7e0e7c109814f021a185c6b18d691b12361c6bd83010d96542a086cd671b0235e46c1810d1ac1053e6af8d651aea35cc6b5810d86025432081c69112be050a048c09d0d560b84176825926ae09540818c39012204320a1c143029e34446b8866102a718546b6414f8c2e186c68a86611afd050e6b78d131b0a19843108d7c821b0bb417582a31ce6386c72b8e5f086e4f1a048c2e105d6040c34883e30d4a257c358809d0f020bb412a86ab04b24d5c02782a3092e0244739800b1c36397c41986010526294c47c4103813a1aac17082ed04b24d5c12a82eb0546040c1098e731c36397c30082931a25040e04e82e105da09643559357138239cc72b8e6d23fe397a074c93b01971e4c499409d813a1a3434780cb1c36002c7368e070c6a4954721804f1cda027c75f8e5f020618d407441038082011471284d11cad03a647991990e5a1cac71b80550386399a065c2e105da) (ReplayFast.packedGroup 6 0xfec55382290cf2250c5bf4a3185e228c25bfc00b168a2d24313879715b62dc624b8b248cf308a4553800b0cf22d145208b49140a1e2c18e8a3f169919e61fd83f70cf2182a59dc3fb07ee2cd44f28a008cf30fec1fb89e50cf62824506878b142108a600583fb07ee19e430589e50c1e19ec33282e505e20a9445f822907d22b0c4f68ab7158e18943c68aa90a2a2aca114c3d7003e00cc111800b07ea2cec1148b3d208a0804541422980161e6c3c78b31168214543128228967728343c78a108cf30f5c3768091154e0fd4019801f14f619e4331865f138a1b3c3aa8221145e281416881fd16762aea33cc3d7154e29ec00583f5003e00c41fb8b490d8e19e45a6878d164a1464285851509fe259408b8af915b62c4418280f31fe210ec18c4679954e2d242348b71157619e43338089125d2dc61eb8a7b00160fd400f80310f362c9428c850b12ca045c57c80f31fbd2dae377870f13512da655f8615156d2d9e24b808e894b0c042524a6d967a185c571468988d2117c1f2831d076a1a22047ca6d011e2b5a536c61714d92cfe565861715e92cee1ad9052962703cc7eb4af7893612745738a0d14121e5c4fe4ae78c3a187c56f4aaf84ba2a7a553c68d1509296e52d8a20953731747a14a8995be2b8c3c58ae8950b0fd41fb907d0c0241d2529ca5314192226444890494eb18047ae4a6f87f60fd4019801f250e1b442fc4a6d8c2a2b7a383c033003e1c1a52ec25d14ad1a9617086a5117d29065208b4894b728cc30d8a2e94a727b43cc8a0894832d143cc8aba94072d4430e8a0c93b72b7c30e8ada933f2aa456f879915c526760d69196930b29cc3ca8a8692f301fc4b6494b836a465a4a1c68d0c1523963f88807104e52120aac32d02a92376a1991a703b63f62444c61d12652216233845f27e921fe03282ac90f72a1454e483393ca27b21b5c4670062262c1b58833158520e648c849b15510b6637082d8906f478455647b78c322b6a1a4c349143a0d3c531434986920d1c50a47a9a3a606cc3bdc619231d085e36b85f2826b123c056853f02690836106821700690bce17382f28e77540c1a3835f18c91ce626492f68e0f22dc94346fba48244fa2c4c1890b123fca1bfc37f031e064c0c58f1c8d7b12c494f8b528aaf155c5a9469b8dda147233fc8dd1c19153e08b883926f513968d587d288af198c3da8762879b0c8c1e644278e1e1b3c3d2875c85bb15d43f78ed3270e0b7496543e5863a28fa1d4c6d10be5082e1058f14870f296c3cc8a5686ff3fbc4ce8f5286c315042479532867f0de419f432f87860f04068431989420e1c43d84b885df1aec3cb86f685a31edc25a42bb8452541a0aec15d068508a636a8d950da636ec3678dd70df21bec15d82d11b4e08a41a283531b3e0efc1f242d18daa365415d8c0d060a1b4c6dd80f305521b446e686cf1bae07641af8999106220dc3eb8ed310fe0cbc27f8dc70a961e6c17742bb8a32371c1688ccb057607746d342bb8da636ec36a8d9505a2332c3678dd70df214646e3854b0a0e36f435c836125c603d463f93a1110a2c2c2bb85990da2373418c8d750576115c9b98d3c85770aec836937306fd0b4637c86fb05a2220c6d342d18da636ec16881290d9e375c36a8d950da23734180835f094a2a2410080ed19f24c745e242d18252141c6de84a10d9e375c28c8dc70a961bec3688dcd0daa365435c86a50dda20dc3eb887f11ca4aa42598c7f05a20ea46ba89ad079a374430c8cf887530ea4168c6f90daa36543678dd707860f246d38d9f05a254021d4c6fb0df21b446e686d51b2a1b3c6eb83a91b4e0d7c16885db0e710ea697e870706ff0de43bd8d3c84530c646ba86d51b2a0aa43688dcd1bae1b1460680f3060a0ecc41888370fae3b4c43f88e504520cbc27f8dc70a964c8421385db0e750cbe60686c509562b9c6de851f0dd6128409087a909ca4c142d0869b08e614ac8af858284533b4c36a8d95060a0aa43508a4103b637446e384ff1b7a1bac1978069082e08a43074361823e048c60685071b790c661e0832107d10b461938519054a371c3cd8dd6843315943dc8a12821337546d383a91b2a1af418c83611a7a08641a2922d1b9a0dfc6eb836518fe04241688cc686ff0c641a2922d1b9a250c663421986c234f41d48d950d7a0c646ea821912860e5c4448cf884330d8469e8dd50752365410c88cf113e369c6e3879d1bae1f1435d907306fa0e546cf8c7f0a9e4e8a1b0c6bd1baa0ea46ca821911ae214c6d38dc70f3a0c341b0867f0f8a41cc0f18c7f06fe367c1d583da8cff0ccc33f436186c60d846eb833318fd1af66e386bd1b4d08666d38dc704321af60f28c0c8433369c1868dc70f3a453c6dd939d0d7a33e410c8d3d0c46373418686f70d7618746eb8dd1070255a46cf825d1ae91af66d3830d0f3a453c6dd810f26fe1af46e643a99baa371c6d3879d263e369c6e383a90cff078c63f43a991ae214c6ea81e5181a252c3ce830d0cfe07741ed88c51aea332c1d48d9f025205740e380c91789252e1a2835d06be0d1c63f8dd71b3e4a940ee8cca8433453c3118dbb1b9a086427e433582ba0f2419a4943872e261214dc3830535222691686231b991dee12e8d9e8cff0eb41ed46798da2541a2c9c5350ad9163e360879127fa0eca273c6d309690b7e37582df1112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc00f83f704462794457498f9316224c1c484670066007c4c785690da6362c4af8222931f0fd4005808913162b0c016907b0e5a0e241ab801f0062158c55683d70a32298c4a78117154d262e449838906ae02242b28ab301122adc019801f13162afc4e2947a931702240058791158e0b2c457c6151575224e1c4802d07f60fd410b802d07ea119c1fd912d21f50e261ab8089005a0fd4019801f071221dc561876307320e6c4c5808910ee2b0c0168763073628741cc8a6307ea45e44498ab687130e2443bc00b005a0fd48a1438986ae00b41fa8033003e0e2443b876307320e6c457898ba2f60892457c02d0ec60e6c00583f5153628cc3ce8a29093a242243bc38906ae0224016800b07ea2dc45a8907b10ee260c4c5826b03f20fd4019801f07b21bc41ca8383281e2a0c55185d3233e0eac32b8831115e210c88790771e86155471a91ee93172d441fd83f7042627944c3cb3d0c2a29024c1c00b16a22dc45968979001602241fd83f713ca290424b861b133d25e601683fb07ea00cc00f8221251a087243bc02d07ea1c1c54d8a368e0f00b414246cb872a153e1ec805487130d5c1c4870710ee153c1ca937a8a9f21dc54186cb0a9e257a49fc0f308323fc22a7c02d0bf62cf41fa801f00621b4c580897912da24fc2a780f30bba3fd24bcc3fb07ee146c4f28ae312eb185c5a446cb950600b42fd8b3d0d960fd4506820120b225d400585190b522cb24bac3f507f225b449f84f90da6137458c80ed0242143c4bc8b1a927f25b41fa801f00622c042a78b128bf70fec1fa85fa90ef00b41fd83f5075200cc00f83d704460fec1fb89e5169229b424d89368e0f00cc00f88770e0e0f5c112487787120e7651b802d073917ee36885fa873b0fd454d438986ae00b41fa8033003e1d8c367875b0e2a0e641cd838910ee08941ce893f153628aa49fc399073600cc00f86cf10ee08941fa893f1536285249fc399073600cc00f86cf10ee08941a283f506021b2c5c9889314322b844f08b8520b20afc31a88310ca6210c4578a0f221e4ab2449c3f50406411243bc3fb1a310e76367802d0eb61c3c1ab8763073628ec01983f5003e41ec5709287299d0e26367802d0eb600cc3b1839b07321c3c00583f5003e16843ca898514762b849438a1103fa41121abc089005a002c4c5838906ae268c1ce879b0f2a269c4d585178d9e1c3c3ad439d86ae268c1ce83d713050e764cb835713460e24044802d08d20fd400f83f908be00c415c8517127e04444ba89a70ec61b3c26e875b1326210438a80f3073a3fd47f98fc904d614bc2aa88930c6a21da4bac2b906ae268c1c48089131600b400583fb07ea0fe4391878f14f226ac1d0907b229a1cac3698ff301e6264a28bc3570a32268a1abc3890112262c0058033003e009c01887990f3a1e4c4d389971356041c38789e912ea0d5c0ec893f0a2e18844c743898112262c005846707f60fd41fc802708be00c41c48bb313461e743c9899713561bbc6e581070e1e0244069816b12ea1d144d48a690db6261c4c18347204606bc7d54bb38112262c1c4802d00160fec1fc86ed0b72265c3ca89ab071702443a284268713002c233856d134e15bc3cc850b134505d671587448117269c4d18797132d022601683f520f602241f38175071e022a0bac02d07ea41ec1c5808907ce002c0ba808b811624220bac46700620e241bb839102de0fd400f8031126624dc47d878b02ea24ec088831f147d2ec62c68770975f0fd40ba4bab87ea05d45d4c01f00620444286811887170c8415283e707160e3c1fa84b50da6119c2b7808900620ddc0b7801f07ae046404c88fa871712d436883d7005a0fd4019801f044a0e2c54dd4cf20f50e2e044890885970fec1fb8a9a81130f9c016846907f60fdc044838f07260e2c16589e5063a1bfa165c02d05964e245c9849b174e2ea44f0864d14012ea61fa8b8520892e9e5068ae30c4a2cf25c9c3f520f50b2e1fd83f50066007c1f585f305960872044c089174e00b400583f520f61a4c24d849d01162e4c5144ba787ae0c8415283a5077e0fa25c9ca2107f60fdc5198a5b0f22189c4f2867b142102260058391172612740444b93893a00c4233837702de0e441c4800b003e15b45c681110232144c87f83c517152e361fa80988113265c4d380890f1a26aa2c4c08b20f502662c4809897172e2c5c68b310f162cb25c6c7910f2e2d625c5cb5116aa1e345944aeb87f60fdc33e8aea970f05448114b85a99a07f40ff8a7692f325e45714b8396fe2d643ca8b2c96ff1e6c3c78b3096e31e6c3ce8b5087c70f8c5a8879d16592a9e0798fec95032d543c78b508fef41f41498f9c8de30f6483346798f2e2aca1f1c7990f362ca2114c72125321fda016c3fb07ee2a9c11486790cc6197c37883e3005a188c310882f95b627944f846f187f60fd4019801f07ee2d1459c8a3313ca282411081ff208900b633c865f0cc60244553846907f600cc00f802d08be0fdc1f186230de21bbc3878a810eaa45fc112882f153719ec305482f87ea2a6c51746f18122002c5bf87930f2220cc5b883fb07ee1bc4307875505ca20ba5bfc3fb07ee2d344f28a1090670fec1fb883315750f8e32f809100160fec1fb8b350de2182c307867b0eaa0b941788b4107c61e4c55b49438c4a189c59c467987ee) (ReplayFast.packedGroup 6 0x2240be84b3040205cc01683f5003e00c455f8ac70f162b0c38a83811f32298c08c8aad06a203d43b189e9070a22bc55b8357143912ce2598a6482fb022400583fb07f245342fd817d07c62afc33c8ac282fb08040b9802d08ce0fd400f803107021b6408c856b02f917ee100817302d6436a2ebca8b02e6119c1fa8151205615bc0e9850d129d05ae233803102de2ec40b5456595021e643c98b58872f00c4100817308ce00b41c0816f175d0e26016838104020224005803102e6119c0b783f50aca0e241cb82c9153628721c4c3f50712063c0bc8f2a87130fd41c490228acb0fd43c986f105621b6c5b583f5072e0b2454d8a3a8ac70464266836a87971bbc387809113510dae1008173003e00c408c86d9011200b4005875b17521c3c259899715650d460058089040202f40b983f507962b1c3c88ab30ac22ab407a81751fda0d441b58a8a817b05cc23383f5017a302471543cb8e1e1bbc0b9846707f60fd41fc80310e8a26a436c8aad0ad603d40838fed02d60d445348a8a8753002c1fd83f507f21e4c1d486d909ba158425986ef0e1e02444f543a984020fd41d4817c85f30fd417c8ff2875308040b9800b08ce0fd42b583a907960f647f643cb82e6119c1fa80310716041c0b58a690796158c52f80f51521158e1a58b86879726d407a89c287530fec1fc817507161bbc048874487172c1407a8a8682eb0fec1fa83f91c5a05d2078c00b0402022455f82710ac22bf40b9802d08ce0fec1fa83f900620ac41c0816f153e0d2c1c583a912d203c471687451fd90ea636d82b107f60fd41fc91e30cfe1d121c0c6db0e2a0e043ae438b87ea0e1c378438982ee3d421c3c3f5072e0b241c5428995fa05cc00f803114fe046407a8288844b2bf40168763040205cc1fa8033003e00c43ad89e90db62ce453f811901ea0a241c2822514660d5e1018fd685130fd47f9817308ce00c40b782f884e305cc23383f5003e00c42598b290dde1c3c04889a90db21b6c2b5811915fa29fc2a6821181ea3fca100c27104020a241c48357011200b400583fb07ea08442f9869f0dae0f8c1d48a810596557452083870ac6294c1098a3304ba2a7c4dc83cb03420d0a2b1c49715cd0ea601683f5001609c410883fb0be61b5c14483e30f32127449b4211842209c4100828907120d5c044800b07f600cc00f83f7044627941d48799130e1e741fd83f713ca15943588892875308441008033003e0894144835700160fd41d4839b0de10ea61fd83f70402007c1088033044627941388b450512002c5b383e2872b0fec1fa928c8423002c1ab8289042208041fa8979072a1bc2108c02d07ea002c138835707120a242b1907b0402085410889830f322ce43268a32873b0fec1fa83a884e309c4144876d001509c61388357040200b41fd83f50066007c1d4940e84e3175c2fd838884030e241ab820104e24dec0d183b884e30804144838906ae00b400582710f32158c365839c8ac7002c2b283990dc509c6100828907120d5c016800b0ac609c42b286e38db62354259456387ea0e541c5ca9b146509c6005802d07ea41ec5a8872d20a60a141388a32840300b41fa838b04021c9483d856316a219341428a328ac708041c585d30e4a0d5c1c4800b05120f8c2b186e301120fec1fc87990f262d648a6876d0e0e0e7a3b6c3f50de11c96005828904020d5c1c4856509661bbc1fd83f507f202443a286f08d63185459244b389662cc43c98b2889671e743ca8b5484030a241c48357005a002c25985650d9e08042eb842712be27f43ca8a108baf1bb41c483fb07f21a943a2420189661b3c1ab83890aca0e2c2e98289005a002c1fa82010d6239143ae839b1709080636786ed07f60fd41fc87451352109c38a89850402414c1a38a970f2a2a92259c38b0ba612cc2eb8ba70bae2b8c1fd83f713ca25d22ebc38908ce143c28a856889670e2c14483890016119c25985d716fe15a430c86250596143c56d45d7805a0fd483d838b0c9a14542eb82851441175e312838a89670e2c361828900161e6c1c4854906ae00b41fa907b0e4a17ec4f389fd0552158c27f89f513f21bac25084b310f2220446087d70bae12922fdc46713250e2e144838906ae00b400583fb07ea007c01883f707161db44c585fb167a29dc500879b164227942b1851509fe2cd428c8af515ae2c344b08117127d262e1fa83eb167a1e6459c438b87f60fd42b2838b2882224e590879d16710e2e1fd83f90dda17ec590879507162d023b6c289071215241ab802d00161db459e8a770f321e6c3638b391642158c27f8af5161a1284259828511022e143eb84a48edb00b41fa83ea851300b41fa889307d602241fd83f7156e262c561828913da27945708b6915750a260448ab713162b0c01683f520f60244449838906ae0fec1fc82890736263c3a28b851c8d0a26044876d07ea224c044898b15860d5c1c485651566269c531820120a600b4367875d0e2a2a2c1448348934f0224016800b0db64dec3ae8abf0e1e265e3c88ac6931700b41fa907b0112193450e870711270d5c0198893003e262ca078089156e0e24016846707ea41ec4c78225073622bc55f899392be1b4c87d498f87320e54561864d1439262e0448893156e00b41fa898b158641ec3268a1d131e2afc45782110c4627b2457cab707f6)) (q (ReplayFast.packedGroup 6 0xc405e80990a361454287896d0a062cb41eb8b010ad22c642ca8a83022e15d407985a91ff502660b580bd01322b8a05ec16b012202f43b2800b0f1a0844590850b051214640b58a770a2a142c00f8031022e142c57a896101e60c1456b802d09fe2c341388b3b083210f41ac427187ea007c01383f7048a029c8a442118e06002c3c686e7005a1b0c138851b0a2a143c4ae850307ae2bc4584821114e509c6005878d017a09c416182df09ce2bc216fc50b07f60fdc31289f513ca185c57c42c395a6142c56542718e06002c3c686e7005a0ffc1388ad285131bb42348467003e00c428c86d513521c841df83752346044c1ee4271805a0ffc361851907ae13fc4a98a67159e0846250811f855217842ea92cd058502f63b28079005a002c138850b155a05ac28a8ab707fe2aa203cc02d00160f5403c87650f1e09c42b285150a1605ac5718b0107fe2cf203cc079017a2d4400583d5023e267c108862714a508465a8800b133e0fec1fb89e50403186c520411f817a002c24b83e2817b05ac03c8b3d005a02f4596851515c60ffc2858b00817b01e404c8ae30a3607944b64099967a00b421a83ff16021b4c4af8ba680f3002c3cd80bd00f202645c1955d0d3e257c100409980f202f4016850b02d61454575817509fe0f3c340955d1f261e1434f87010e3615cc28c895f013203d41d7821113ea2be44ab8aed023e2a42108c3ff14022cd44b08b0d1532047e184822d0242106415582de813327c45658ad712a62b3c5478adb061208b436281210dd6128415583ab260501e605e802d023e01e42858099042214540b58174842300b47c9851502d608444f88ad70cf61eda108c67b04220ffc117ca01044b187c59a4211967e2be204cc02d116e14540ba80990d3e257a0bacae916820ffc582407980161e6c01683fb07ee2e0c5268079075a2c243758175116e0f5c4af89e5164229cc3698b2505520c04578822f07fe2b4c28d895d02424caa0bac00b04022e0a08fc0bd00161e6c08f8b83149a272c0ba820184222c840b5c16b040108464fe82cb0c322c920bac3ad00161e6c01683fb07ee22dc1eb895f13ca2c8453986d3164a0aa41808af10dd208bc1ff8ad30a3608944ae411f817a0f5401683fb07ee14540ba826b06c60804249850b04220f5c4f2851905121934837839f023e0ffc58285b30ee1047e52289bf15b6299c4a986e9045e0c04101811f0afd0a2657a8a4f139e2cd453b8961075a1ba411782a9060208964cc811f21ed08460ba826b017a080424983630a2a0f54016851907ae142c108864d20de0e7c11283ff160a127497a8770844b2ba44f882cb0f6d08464e781d912c1080645b8a6e82eb02f428a8175093a24720bac50b005a1274484891f07fe24ac0b5c6610739041e52783ff148d03d64e783ff138503c61fd83f7105d02f6005879901e2002a04cc3d1275902261ff8b20805b002c1fa802d011208040b9809902d6041c10880bd044a09c483d80f516b21cac7f9850b071503d600580bd01ea08043c781750132002c0b580bd0112146413840f5840205cc04c80bd042208940838089005a002c1fa8ac314c641ec3958ff301de03d44a78513155909c65c18ac715861e3455940bd84220264376820102e6119c1fd83f507f200c43678271017a26a43a2871502de0a240c48f5102fe3caa144cfed1f92060c78c427181321b3c108820102e600b4234845f0ec61d6c4208b8c8423041c04c820102e6007c018821082d702641eb8099040205cc00f803102d608469ca811882d70224138816b14c62b0c04c820102e600b400583fb07ea0fe41128a79074245343698aad0aa20842138c0990d9e05f63528b6a82d70264100817308ce05f4289856f10ee08040b9801f020e00c404c817d0a260464233856f07ea2a0c58080f51fe61534596816b05f105f60be820102e6026443b822588ce15b4285856e82fb08040bac1df12d9041e1eb809980160d44144809901e30f8c24e893281330d44100817505122a7c1a58099006205cc233816f00160fd4138817d020e275c0a88e3916d603c436d822485130d4404c835705120ea415886db16d50d5e1a8800b0f320264018820102e6119c0ba816f011200b41f182cb1482185459e839517550d4604c8031040205cc233817502de0224016800b07f60fd455f8351158641ec165872b0f2e290455985d713760f442c687610d3e17cc5b4435181122afc04c8201051202f45b586d7156e188c30a8832851308040b9801f00620e242b14099806208040b9846702ea05bc044800b07ea0a2455f8ac70f162b0c1ab835106d602621a8c08905120d5c5318abf00162b1c3c58ac3096608040b9801f0062158408c835086af002c0448289157e2b1c3c58ac307120e5a144c00b011212cc2b282890b720d5c1b583a886af00c4100817308ce05d40b783f507120262144c00b0aca02242598031040205cc233817502de00b41fa8a9f069602440be80f1044a0e1c04c422582e60fd41fc82890db22ea426e40f1840205cc1fd83f5003e0fe401880f10ac21d1453f811915fa03d4716417d840205cc01683f5003e00c43b180f10ac229fc08c8afd01ea3fb20bac20102e60224016800b07ea007c018817d09660d5c2b2871507023e6408c83a915fa29fc07a835d044a05d47f643578016) (q (ReplayFast.packedGroup 6 0x78c49242e182de2464050879505bf0f2c49d4297806600c400f8027124a028423383fb07f2117c5b586b7127624d4189906c82df028416f891f0db2139c47d83ab06f60e4448a890902de0e3c14b83e907820974486429787220e34174831d0eaa4e24658416f89ce00c423380a106f605bc17082eb07d21d4414b43ab87f60fe41f3851b07c21adc17083aa87c30ba417a83e08a37119c01887150e7e05bc52545058d9e2daa281c39307cd0f9608583e489cf02841c9895a87cb1b641f244198db22daa1f2c3f507f2159c26e42df87ca028420c84e705bd13a6367893289cf028438786ef048a0fec1fc80910cf61adc49786cf1111106649d80a107f60fd420c84938dae341a20cc4ab071e106449381d312660f94311892a83a700b40b5851503a5106600580a10f220b44499438f8f760282189c38f06250f96255890507ca028416f893b0f762b8450b800b005a24cc0e98791092e249a1f2c90501420fec1fb89e50f761a221edc14104da3cfa1d7c27300a90eb61e1812919350eae17583e0872f15cc2ba839f162102861fd83f7126e022c348868f0c1624bc05089050c3222241ce892a871f15cc2ba839f12450e26022917286b31b041d443138af223fa10ad19f1042453a050c937011616fc22f849f08a20854050808b0d22022c3c483fb07ee2794497891911ee0c743e087b104b20e3c499893b04660c4c37b8703072e243210ac0a108be127c04584670066007c013803108a226cc10a87ad0a0617f42ca82f7046644840e788f7124a076c47f421581161a441c783fb07ee279412b81f906b224bc4888933042a1854495435981161e2418084a51616233c1c440a188be127c04586910646146c050838f04ae44ac0fc82f7029a03b41d5851101161e24019801f004e00c4492891f06b224cc186914e86b323344678ed310020d621d5c08b0f1224cc1d48911002a24621d4c30725e64c7a1cfc3f907ee04c4279439791ce0e121c7c3fb07ea1ae435d86c30be62ce21c5c3130ded0e2637b8932870f023c59d8adb0c422d121c2c66d24fd0de6019801f004e00c448c892503ca23da1baccb112110dae03c83f907ee04c427985b527f501e603c808b158501a6045806916b10d662888505123e248c2a593a1260a23fc076948286af15dc58e435187560d341ed42bf8a6e0afa1a5c03f26150b763c682dc856b0fe429e4297852e0ad2150c3ef05410c561b18d48861314d49ff421180820842182c045080d061e3c681868607122447142198736086217fc47f28fd0b4636782d085f312242e542df878a2c3a045c72301150b0e2d294f0857f1abc27442bb8082513a153c43b054d0aa61f692668513113c8ec400f8306003a138c03b27b9084613f946e82a311ac72040bd83264352045c27102a2002c05e821117160f94045867b05122bdc5a2408b801602f41088b8b02a20f1451f82e50b0a022c1f283fb07ee4854309821305131e5c4fe861d164909c600580bd042200cc00f8027006224cc3cb89248117054400580bd04222e2c1e28467003e00c49b989cd147e0f9c045856d063e0ddc088816f01bd084e54f8a5d1465084624b80bd02a201a400583fb07ee08441f289e516aa2a2430d8b4c842302f410882cb042628244f882298c362812109c2cb13b60b2c313861f1689084605e806900162d545448627142106660e9802c817b066428a80bc84032e1450089e70406278205ec1990a160544034802d07ee080410882bb02ea2c1454388b70cca13fc28c8a11169a2c744b88303017908060a88199096a1a7c2d987b283a724ac48e83ff123d02260448af083330544034800b08ce007c22f80310332074c15c81fd16620aec28d850f12e2140c2b48b05022e03cc2ca854b0b4e3fea0fec321147d074e0a8832103a601a41eb8a8683a728fc0a8419982a201a425a843502d60c8401686d3147e05d20a8c06900f22b1c0a8816b05962adc55d861700f220e20a8c079157e002c0348ac70f2e2acc24b899f05960802091c62513d903be1fa83f90da6137204cc66104260faa034c07900161d9404c8b8b04521e2c55f827100161e2c03483bf14fe00cc00f803107ce0fa41bb8379063a0c7c51989a3141208744b4811103fa03bc7e9406980161e2c53f87030dce119c1fd803107ee2a7c1db83e705120e3c4d1816f00d2282418e89e50d120ed41f48b4514ae0f0c33689d702a2407a034c2f306a61b1c15483030586295c115806907d20f0c4eb8199108e20d441e81d31092048c4b48afd09f62c52034c2a905c60c7c4b480ef272620c403482bf12b10b0e181835305520f0457583b5168a0c7c116896901de4e4c418884312b2066415fc12113ae446458a428980161e2c54f82f314fe0d4c1db86c705521c0c37383f907ee28cc15f8a5707822bac1da8b4505ca0bfc18e831f05120a745048969106219a411687ef0ee625642b9812109e62c5215fc00b0f162abc519428985fe0c7415f81fd141109c604c8079001608a43c58abf12020c54005878b13460fa417983c3002a275c0e98968845309c403c8ac3051228c4114428984e22d2404c8a02845301e45618765012211a423383f9063a095437f83e907ce0bd41df822884e301e456183fb07ee28c430742118a160ac414440bd80fe10641ac40998eca002c233801f08be) (ReplayFast.packedGroup 6 0x7c03480790d1e182c050849b002a009c11783ff0c4a27d2013c0a10936007c034807907f60fd401386f90d2217ca034c06903fa00ca034c01f00d2042c3e08026803f007c019c0a10936009a018c3fb07ea085a00fc2d1011e1ed4005801f01ea1bb405083fb07f2024424d849d15c205ac3a280150062144c27c80ef01da00cc5a08625142100ce3738033152e2acc584895d13fa0aac1db807f0616048409f87ff12b208ac1168a4d15d62c92019c3750f2a048a018c0310029007e3da80f10ec6002c21380f50e4616e40858ae102d600540ae83750802022c019801f04460a1c0be80cb25a223bc837408b81e21d8c085846700660f7418d808b22a105f6019801f04460a1c10080cb1e6d0576085801502d62b844fe8625164104a61cb8b2481e31a440508129093603c2094c033003e0fdc37680f50216005404886630cbe2b8416883d70eaa4a1c10080cb086e4152085c49b014103d615987150dda1b3c4d440cb86922a2c1ad8a5e811f1b3c3d2817c8063022401888368117009c047816b0115023e1cd856708ad022e01386cf01222dac10c8069001600540ba80890f2a140c41b40318f2a05d2013c3fb07ea023c249809101e2023c04580a108ce0fec1fa8033003e0fe4013803107ee03d424e868f0d221f142f983eb225a182c1ca869d2712149c28e831f025a25dc1e1940d13120bf408c8377048603241fc803107ee1f0c1d680cb110a4c3207ac0f10d220fd4047809907f60fdc078878901160284233801f07f200c41ca83eb0be644b40fc869f093a1f14293851d063e026c096912b029a25dc11980ed02320cfc1098359142a28f412e8a5e81e3023c04580690dae0a5a047c01507f60fdc4a1808f070e2cec4f28621141103a60748b3106ae2772074c0e9139615d44e340e98af215ec58440dd85a6255a065c46701e9022e00a809101961ec404580e9059605745a4861b16a1032e048801501e21ebc03c841902ba037406540f58dba25ea078c01501e22afc165861b157503c600a8187002a02440cc800b0f4e077407a89d706d603c41fd83f50d2244b428e40f181ea00540ee89d703ca25a409481e3134602840788b3902164c743128a0881eb00540488199001603d41fd83f503a61a4489641d3802a037631380dc81eb0054048819903ba002c3d382cb0a3a0dac30d89d281e30054048819900161e9c0ee80f101e906661f18b6b08321b5c44983ff15e21e7457e418796520b2c30d8b2482bb1b5c5b540e9802a250c06ec2cb070d00560748ad3002a2aa406e8adf0f3a002c0b787a715c62aa456f830d0f3a00cc00f80270062078c0ee8235137e0f4417788d710a60d44547871b02b905be5548ad301ba2b7c3ce800b061a00cc00f802700621f140f181dd03ca08d44df895306660cd453382eb151e214446240dd9552043c06e8ae8821f02443d6850500f103c61b5851c81bb1e540058033003e009c01887b515c603741a2836306ca0d7c1a68a21046a299c547846512a6076c14d89be81bb1e5400587b515c60374475889f0e06437c56581e50a26254a06ece49030e15cc2ba89bf073e2b3a00ac0e9002a03741e287ab21fe02445b586d90d9e149a06ec01501d22b4c57487bb00161e441688ade802b2b8c04587b115c6022c074801513e203c406e8ada81e303c4571808b0f822ba45698acf0aea2b8c381808b0f122b7c1888aeb05de291446683bb290d03c65718ae90e06022c3c48ad301e22b6c3e08adf06222bac1778a45119a0eec3f7876f030e15cc1cf89be81e32b8c04580dd8f822b9a00acae315d21c0c045878901d22b4c122831d01221f040788adf0d76037400a88cd0fde0e140c38a450e7a26fa00ad31f0716299c4a9812d0029037656f86bb01161e24567857501ba23b4468888705de4c7c1c582db011e299c4a992cb26fe043c56540dd8e06022c3c480a1070a05bc3b58a45137e19a406e416f877a15ec9c340e9893a0282065c2df15f90286101816f0332032c48f809101421b645b5837b040603a400541998a16074a065c37b0406002c0cc816b019506660b784970956080c0cc42df95be0ffc59c40cb8196028436b82de85a7254c1ff8960852f0fec684420382de1ee4050416f82de2464019801f004e00c4492820301420b843ce84e88407080c05083130ace247c1fd83f900161d2439f837912220c0414b8347122a0acc19a914d0d6e23fc49d86f30dda248c1698932852f0284101873f0e921d4414b43138406028423388fb0ad61b64189800b0ea21cfc1bc891106ba0a5e048829686b70d6c50c43798142080c39f87490ea20fec1fc82b10d6e0ba439a8379099a1bb47e5437988ce0ccc2054375956e1e545a042eb87ca4c7c37b86bf14d5080e10182eb06270b8449342eb80160bac05087b512650bae101831305d6002a189c6f506250bae05082eb02de0de41f28333124e24643c480a1061a077448f8911229e23fc35f88cf066a2c2c48a83470766467c07681f903560e6c3a783748407028436782031266249c005816f0f3a2462101c2eb0406028436d8910840702843a581ab0d9e24cc07680a10e8e1d2c3c486d70d7205bc98f83a9060e233c0fc8b0b05160ecc1018a2b06b62ada101c20312110dee0b78918862705bc05083cb09650bae0b78033003e009c018891911f6)))) (q (q (ReplayFast.packedGroup 6 0x179c17a44a7899a515a249c04911b9124637591ba85db014c17641278122049a238c6eb21f911a621d87a888cf1b9c25b43dd860204141ee41099b86368c3c9810888cb34bc30c8cd088c701541398f4488bf129c0994457960e319a227cdc71b8a1e2c6e14133826613ca221c4431f5e06bc8164443836a06c47c6416f837e05ba20cc48905f2104e43783fe881729245eb95270f3a2f82204cb7b16e61e6c5b64401931a2dea1ffd1a924620bf21fdc01b27f10fe65b68b790f262df2097c12f00690d3639d8c5718b60d3462c40f58f8e03d4a948bb687ef29446128d0087eb0f44047411f895e12b408f43e5808a13ba1f1cc911866328c64f43e189a604520dec1bd15dd0f6642695131bc61e3c6d4435f8de620b21a9c3530c7a36821a9c3d906be0d4c6cc43d99b1a0d346c8434f89824a6218ac3d91a3a0c546c9834f1b350f661ea8d8f1a390f2e2f0815c878b1c7c19e43c382760174aa643bf832601521b8c3d124e902f639780bd07b206b4a728370877b06d40c7838a876f01740194291852249a21d9c64b01990eb620790808757204c408880721da4ad21d4c44916450e9e0368980873f01341ba439d84de3d120aecb53112205721cbc4b10aad0e3e0cb838e872b01442278358871f168c2958a1a81cf039c12a438d8a76084a1c5c5a720ad0e1e2d487270aa90e1630c842086fb01040c4910323490dee21b912286f30a041648a9286ef16a49584375815e038c01a436b815e481c0ba4365849241321b1c6d903f21d7a1aec1e517ed06160c28eba86b744743e94359897e2a321abc191031e42921a8d55b22410d2639f91c0867f13648ee43358eb2068c14082c9074a0e9c1df834286670a04a50431b8e62176432743138bbe12bc20143118956147a186c53524c90c0600d92ec8557190415542f58c7e50620eac72b0f3e1e8430a81d5046a193a177c0990b9d0bae902840c85c3080c16093d685bf3d1c2078f4285b740547ef8ed71cfa41da169d4bd00a90b460cd94ac859727240ba42c78a5205d2159c2c7248d09b6246826c855714fc0ba429b891e522214bc28125cd09b629f864502e909961f382431b45097631f82008487153c00542418a6a123c0ba41c785f60bd40e3943084771d4cac6423588b6290a117c45b0ca508b6071920f03ad08ae09d85808453006c926420d8672118a00ac015041904d600a8134844b005447c4219802a12a210ac0150e1104ce00a813281cf00540734213802a21ca104c0152329080e00a9516840300548b341fd802a1a120fcc0150e21078e00a927283af00548ea41d3802a490a0ccc0151e25061e00a917c82fb00543bc4175802a11c2080c015020100d600a803482df1504a57871282d709b4713415d8962154a09fc71f068104a600a8931092202b42088a8d0bd2167426a84c2824709b410441218a6a16c208cc19b1541043e65f8cc507fe3302085c1d703ba07640ea8bee820f1b7451640ffa7924d5c4e08ac127d613ec22140fb8a5e242a07ac78f0f262f7a078c573036a5522077c0ff000603ea074c06508ee3f34001919881bb137c9e440cb914a1d649cf40a1802a4854a8b87708133005411d82410069023e00a8a592b0a1d82045c1cb082502260bb8a2280f311fc21f842d2a6e10aa034c44525fd00c6124904a805b04642888110802b042c00a802d0d1e2a141fa8015005a1a4403c83fb07ee1a3c3058069048a0e1c1f581f90132296c896839500621e245a48b4514f62be41838369042901e61fd83f7002a00b4347860b0142127434887c1021e0e740b780790c4a089203cc015005a1a3c5428015005a1ed423484670f82043c04886ed00f2022c36a89a90e42023c348839d07f60fdc347860b07ea41ec5028b350c9a28bc1be8d4c80f3005401687c10d220e74050849d021e05bc044808f06be01e2047c015005a1a441ce87b507f60fdc347860b14da2d22045c0a1093a005401687c1021e05bc348839d07f60fdc347860b14ee185c53d40899066185c55b4079802a00b43478a850d8e005401687c1021e0fec1fb868f0c16028424e816f0d220e7404783f520f62c944198b3504ca1774252406980d201e43138ae7168901e61148a0880d30054016878907ee27c456f8ae70c462b6c56b8aeb05964d4c5228ae90cd21a2c1dd8031072a2b8c5338dcf147223b2019c039004f06444a5401f8de61a6a00ac01f00d201e41fd83f700661efc06580890a1e0054347860b004e27f430f8b24804f032c01383fb07ee007c034807900660224287868f0c160054117812303ca022a044c01f00d201e401987bf0116009c04440cb8116007c034807900661efc01380cb0113042c00a883703ca0222065c3fb07ee2794045801f00d201e401987bf021e009c28784f9002a10dc04780cb16922aec59284091621032e00a84370116007c034807900661efc0138a6d0c2e2c8455b84091619023e5a086171699022e00f806900f200cc01380a107f60fdc24d868f002a182c045851312c2185c4b2408b811e022c1fd83f7003e01a403c868f0c16028424d801500661efc087802708ce117c0ba80dd013617f428382330b2a041c21b8ef91dee19b409480e8811f028424d843d0029022e1fd83f7003e01a403c868f0c16028424d80150066022c28989450c3e2592045c3fb07ee) (ReplayFast.packedGroup 6 0x76e377815d03b61c2484241db82ba46743e987e3008a466424181db0b660f941bd889d20690f9621b8b0283b70194272909282bb1bbc78a80490e3a120c0ae8f631ed211dc03284b116564d247b78f310b66150421b83e482bb012438e84830e3e12c40c6815d0b661a3c0ed87031ec9076e0c684b10bb610dc0ed8b5310ae217488792230ade3cca37ec6fd0a4d1c7e7af80650bb610dc203885721da218ca9791a5246a4bac7968f67035a137c2a094908e3b3c547a58f45009201942ed8437080e215c8768455234a3d2238dc445275107360e68eda8e2b035c99e4713a096089c804415d82ba3d1a387c5a700151bfe0da92448ddf1bfc3878ed71dbe3aac37785db0aca462c76d4565888a1592377ceab09123b7422280bb01ae4cf43778eda8e1f1bfc38785892792489426f9357088e122483c8fdf09ae460c83b90150cee08b2387c6ff0e1e1c4691293c909be4d5c22384892126135c113908d203a19dc357470fa792489426f8489088e1c3c37584d71fc91c3e91293570e123f8c7f282270cee1abc7e2470983122b42383c5db21a11c0e9118f79111d1c0674789492b011bfe37f8e908acb1a5c29a8565004205f237fc6ff1e86111c2448701244a3c843778f6e8e0348940aec5491e923c5410585db0a5616940ae46ff9e963d0c9128f150c6a0fb49ab8f491e8e11ec87086770de71abc79346f19122488a377d3a91cfd1bae2ed918a827f507409f81748dd31a8ca3c46e7835a0552371c27711e51b5631a82772a45193e395864e8d97035c99c422d815e14ec0ba419f833e08b2363d037233242f22fcc0d716c5077e36b85c70bf1042e0858be503be304a19fc019014d032e29d80af02ea0cfc06546c3888e3f6a0f2d03f216a089c86441df826e07940ef46c1a082433411390b88d6306bc0da903a870308b41f389a110a908b6241822c8387126c24b8b80833f120c29d81c3033e0e0435846bf8c6a182a0efcbf51986077c60c46af815e302a2b7c5411015131633b9356870316bc49a4339a5b63a34749856f1d29067e24180af0a76067c0718941220e483c0eb81cf0672392c17d84c50d5e04549cf85bd07011ac62d78483015e1ac22b7c4770add1ae60188edc8d6309b4357c53b015e1314aa146a59606425234dc0392331171613785c48d13013c23f844700da04ba342c47f088e01b49f6468382ee06247e2467f8a920644105466d8cda089c2a743e398aa12741f146798472412233ad019044e422a336c2392011037606e8f448ccb00147f3427984f201522c6c4810b19153e2a7904a8cab001483d437d84fa0df2060c14f016d001623e82931bd209dc00280010181194e11c90ac8c9b4514263464b96c2127460745f18be229f2322d2031ec518f62a089fb252d18768d68b268c372d7424b849b16bd185624082b5008d184e0bd81af29a64fc2305d2530fe249822fec0652ac516ee9c08eba83ab16a40ea44e7833a139a2a6c47d0a9903c63c480f08307010cab64155830605520b5c5bb02d500be014802e817b064c05e40f18cd203c2094c0570251124e25884928bf7046c85345e988fa246c84245df83f21d6a15ec9910efe1c642b4427f8c6609fc52a40c78526031a13cc27905790bde17b860d2581100e2ed88ab10b2100ca3a45d98b7a3af22ebd1f72ac1173e0da85ce8807100c39194948b9f06bc79745938b5e164a08dc0650235121e243853502e9172e348866f0ece002a2dac1af232d0e56802918b218905160a280e683b712c40ed416b8996505a091c16b2786048a106c39505121d0c10645b1aa564fac9a3451b8a3602da2cecb4f2579163e31a8ea08b1b15040ba458585020b522c0c02300b646c438943ff82ee3aea19bc69700ee005c011848710de236c0ce83371bee0ffa116c53b033e08b22bfc8b11cfd15ee0c18eba82ff2014746817f1d1515e631a8b2f0ca9114e044928a865b18e486e4275865a09d4229457787c21ada1bac05306e9098e31c8ac48183098c060456f82f206bc47292608acf05dc59945658b5a4c522b1cec9082b12ac20a456193662762175c64121b20baa2abc1431fa515563b386748aa31524a49454da1da0a4c9bb82ae81f706bc07d453d8e3a15321e2c5eb0a790cf619e871d078914f68b8836a8a3b09fc29e411984fe0462245c4ed0b6a14721d9c48b00e613c427683b28a9f010c9a7889a8a9b1c7c0ba41db81b60124297817b02ba2d4c7e181db226d139e2738b368a7b23f422d81188a7317848c5400f801e0152296d33116a5146e4f987ea88374894842412f885a4d6409743978bb60e5a1f2c80b25b90f8616683e0824b10dc94d841b07ca049423840c58ff20312287c9d121e9141642b9236875301b41d44503965e215a277d4fd016d13a698987e312a9139e9078e4b272d13662938525094604ca26ac47b076d130e11b85fc8233066c888811889771a8cab8443382ea1a0c21944b78a5606442d284ba896700e4994445f88f6009a017c02f08bd12be2dd94b0872b0e5490289c0868b142c28a840c82830d140a08f5482ab09cc0aa43c191624f9a1dac3b5078228d2254c9730efe1c640ba43db877a063c93640bf817e24e21e2c3c5225e02bc0ba43878a5a0e1a1a2c34507b50c1e183858e88bf006c22f43498a720d22083c6f3020d02863ea80a085eb)) (q (ReplayFast.packedGroup 6 0x45c57d817301b214a40ab9014833f043c06180e706061224224886f075213ac0cf84df244a075400e42758892489473e81d5a0ee06ce26b9078833f16e4a248745094d043e00e80e7021e067a0a2c0e3015e01340a2419f8d1a1c42087c0c3003a039c08783a7091211249aa85ff27ca091417c886f0606051c0488677093a067c22980890fd6176c3e790d10c5612ac37a930e833f02bc0718175228a518ca1a8254821f02ec1d484eb27ca1224224886f26aa0c0c0a3804d244a133473e85b928921a3c987867d0cf6072413a83d7116e2b8419283e704ee546c08b8afb08324b840b980d90a520f4c3f1832921d6056c121810f036a406a073c68f0d1a075483d801d01ce067c83a8ed7001641dc21d926b032216a401c872b0fd606cc8e990cf0f7a186439b419f83aa41d400e868d03aa039c06180bb033e3b5c34d901481cf030c00e868d03aa41ec34780bb054a0a2c2289075028e0134005809f01d206442d480e30a3a01540ce939707c237dc1f59553117e039c142830f187d0a2e0ea868d0d1e02ec06182a520ed07560ea801d0d1a030c145838121090a2e346908501761a3434782a508a2051c0268045051616cc24e80a300b6420c22f9080854b0a9401743079486116c32741d58906007434683b7068e16cc0ea84691dbe0c1c8464469886e20a48cd88570ade02221a3c01d0d1a030c23488bd068d11a605d80d709061a340cf85b9093e10d455c8455a03a089c84943b7803a030c1db80bb01861a3434782a50b66114400e8045001622f48468437233206442d48c75203a067413242a58b6611442668e7d27ae0c24a1d82a50d9e248447843b78d1e00bc346806508ee011445e908d004e424a017c451028e013426685b928764dd41eb802f022d09b68d0826c8703473476c434788ee0ce6849908d076e3b7a188d0811db213548414307832211a2145c5db028e013484092a303221f8c86890eb0956149c1eb811701b2038ca539016828b06749cb814481d34054074907684f7420480b9471210509d60d184a71a2e1d12136c147009a16b4266949d287505f60b984ab21a1044e2818f48820719241428f451e6a10e4884401d9e861a3400e404b8d1e002a00ec113018602ec00e807b01ae040c0258f4b017601ec06b81c11e8a05f418841c18b6612342cc417d899a0c24347838104860a1c6988b94820701ecaa783eb04ae21b45c7404b822612342d98541126a007403d80c300a6040c0e0843d1e8a3d2c2a0848d0e6100767a5811304ea030c00e83eb0b66553c0be8e91244a1234347845100963d1400585a9086e36fa025cf3b00961c7a0bec09f0b66123407680bb0a6a133457d83090d1e04fc136817d0eba0e0413d828b1a461b3c36d8d2d1a36353c6ac8d57068e0c1a00ec11304ea030c00e8e91244a3d14188c3ed08ee01947a386bf1e4d00762d98535099a159457d83090d1e0a1c19c8053028e4c3c57083d7003a4a1a13ac113091a030c05d8541033e09d474d8f690b6648942288f63086e202c34788571eee446c2d48f3d2946099213ac0bb0186044c2d982752a9e0fac188827b05161a3c1f382431a590c460ce8285196231146a781e1173e23a460242758226030c7488091091a15042d9893501c603940a38310802709d40094311a86a06620e0c5410b660394246844509da0704747859528c618144f741138d1a044c7a4422b87da343a089c113277e1fc442c81c395e63d2a089c68d03863a447a58f490226173c7a380c3028e11441f68f2702f6169423d8635055a491430985bf09be0c42089cf4b1e92030c08983ed1e8e14ac23d8b2f27b60152089c0e3028e01349cb819d022612ac7a38f490a5611ec1f68b2f0a0a3cd20e1c0bb0186067c0e485b909061a3c11580d71d323a7c24f81b50b4e070a115c0bb039216e42668451009a051c98783d725ca045c1f38229116e173c121810e81871a3422a907b018611547ef415d963e1f8a061c15d0456115403d80bb0b6601d438090750a82123421d80c329751c0680a91f50de310ec83a46ef827600ec02e88a90fb6193ca5d8625010108ae22a8fdf02ba00ec02e822b027646fc0c487d30fce0744a7a80808457115483c815d08aa120c01d807b01761bbc06b822b0b72258a377cf5907863d5a22ac6ef1fce057439386f10dde057421e94bb24221f6c7b484550aca3d8a378c6ef1fce1bbc0ae805d0e4a00fc3818f6e8ddf1c84377815d00f602ec03a8fe10b6610f42468af30bb6215c4f1880b035e15047e246d38de210122ccc44509da1c0203ac4450d2e01d40108e8f0c0a123443784ed0b6609b4048867b0cee16649e282b512421adc0a6851f0da61492377c15d087a1bba398c80b283d140e295847b07da140c57947218e4247340ae472780ba1c9621e91be8e43057478a8f49007e1c0e21e822a8ddf48cca5d41d581761c0c365415d82ba41ec377815d1e8641d439287210b66019423b8a2509063f7c83b9291008203a43f587e30fd2465c80a87bd112e218c88781ad0a821a3c2cb859b0016137c3b281d508451c9683a87210a6a16247ef818913ee06b49b3809f02f91c86032871d9fbe0f962729078855b18d429587330016222c52141db8c6a09dc15d415d8dde05740ed8fe11fce0ab49978fe2855b0f940328fe504ee0ab2381c4351605) (q (ReplayFast.packedGroup 6 0x3b483b9269232e1f8c0d688630e3a12042d985410b2e137c300842285130ddc23e80fb0312010405d828900ca0c444ce837c86230a241bb827900820c4403284e521150c46910926885130ddc07d827905120ea41c08310875309e48404381958212ac07d8377051255048414289808202ec24085b321c6150449a80d701220a242f443778006421c020837724d21f8c8768b17000603ec0c080bb0fee010493487e321da48d40d6847700ca009c05d909506fb02bc24085b321c616342a0943101ae02442cd89c115821c5c2e490d686ef000c13c908e81f7000c13c804106ee1b1c1bb800301f6407a1bbc04106ee49a407d87e321da487c80b437784f2406413c80412332420213cc00304f10d6e2dc82750992112c230840d0cbe15a213cc18103120d6c005837704f241f48439095081e01942d3953d1dc109e62dc8181017609e483a9083081e035c07842798b72010405d80652332139483c901b04ea103c264844b2b063b74566904b0276068413c4377813e14d424081750b5e24d41ad8091030202ec13a82bf20fa0e0c32a435b830202ec1bb837d090209d43fb835a86fb1a441bb8065030203b405d871d0b7a09d4264844b2b06118420685690f6a12ec9864377830241d4225840f2b0600649628691208e420c1be9084830301041fe801d0122060404f8377210e0e041d486910bd10ea6240853502ea398c8438041057e17a41c1c23b22e10e063e987e321da0ff400e8377210e0d1c841437783021f4c3f183fd003a218c03284e500ca4a6c21b86a48673542477241818fa61f8c876818107fa007419c921f211d0ce61bd818183024204375908483031f4c3f3885b0fd622ec0c4804106720ddc0c084ab080a4344ab2908101f6420c23e809f202e163430b86312b11060619c87d30fc6218c0c0837706720ff400e90810962420c05d8691001616cc2d4829f052635da1bbc33906b31f4c3f190ed068f0a4c927433987fa0074843837b211d0c660c480410b690c3e23e8293220a45b2185c4bf15550c0e74786972a96121a10ac05706b217c200cc5350992560c2068a8d27ae006436b86e504290b7e21c8b02858f10dc76c42ad8bfa20a20a7c043029d0a960cd858a829f09f42ee814f01710a2e3fe826b25ad07ee1c180fd034d039e24783c6812f112c546840d0a4e147c00b84bb0da222fc5a782e705fe13ca001c01d0896025c04881fb0176438c06b8ac1099e12fc2d9822b038e2724246827509a212ac34692bb0d1e039c00190311ff203ec85d4003a02e0eb4001800a81cf027c00582150a52039c7e283772031039e0d780e683f7025c00e80bb21c6035c04b81fb003a134456084bf012216cc267822b244a3d1403284771e4e4d2478a41fb803a025c87180bb03f6035a115c48d0a8224d40cc40038a5e06442d4872b28be433c445800321d6529a04bc097003a08ac05d848304ea064400e84d103123f8a115c01d012e1a3c268844b04560ab414582a50b523f940209291058e1f8c3f384ab21da43ac0e88ac1151a3b7402b82de858f4ac4297901a85170ab41158097003a112c24180bb015e0b1c06b868d093e02442d0909309a23f94347844b09064a443f587e90f7a443c145840d0ba60c1c00542c7815e007434784d109062b0434684ab097e133c181900321963a1c74285a913920b1c9584303803a134418192911fc90c0e00e8ac109561a3c3f4910f2446002a156c22b017600742418275211508ae04b801d0896120c23d822b2a8212ac5608a8d006e009c934830b0fc508ae05d801d0906025c13a84d104560ab213ac44b04e90ab67f1804109ca002499290188457025c00e822b055a06d423d801d04ee209405b89f70fc643b48d2805b21023b6c241844b10de02bc560845d097e133c181914524510b7e02e813b12d60204124900e85973ad407d8ec4854b40f407d9006851712ac25f84cf0aa6488c2948e890595025e00e848301760a2c04b84d1089609d406f4097803a134414580970a9202ec0e485cf034e0b7c1528f4885bf02ec2fc42a5803a112c2418ac109560a9204bc01d0d1e120c22580bb012e3d9c13ac40f0b72070606b849e812f134422580bb0382035c04b827485170a2c00e822b09a2082a156c68d21190a3e6fc828e8517007434784d108960a2c16f82ad1e910c2e9d492c4855b007424180bb01ae1a3415282f909562a3402b82571336240c15642f99d360f0c79042df9e92007456084ab0516112c24182a58b4a14ac8fe855300ca222c9d48f448517007411581fb2116007434784d105150a3e1e28efc85173b6c00581b508f6169c30e813b1fc509d60da847b1e3a3db474b85a702761872115c4832acd07ee00e81c187fa0b7a0cfc47b122e08aa073d2350fe2201c8cc8177051d030e3fc822a803b039c05d80c3003a035c0e0401d833e41e400e819f01ce030c05d80d71dae4cf422281fb20ed07569de830b0d8a0c620cfc0c301ce007405d81d5033e035c99e868d212611ec19c41fb891207ea0eac445257607020cfc01d239a039c06180bb01ae4cf407384450912007476d92a30fc64ea476e410f8df2122a061c10f0186055e346907a8187043c07383a909be030c22492250912007405d82750886067c13b84ef0fc643ac0ea93e5028e013426685b90d1e4c3c1eb8ae12a36) (ReplayFast.packedGroup 6 0x9e00180931d7213447788f05044e009c76395451dfd009e0498eb909a23bc4022847b24d2009c3f180651df211fc38d40218d2e0084181409786ee49a2049c0fb088a000c04980bb0e2a029c0768319000603b404b80bb012603ec22280a70e2a026423f80411dd60a4477640ed8176024c07d8445014e1c5404c800308fe010477f82911e09026607d8445012602ec04c80a781ae4bd204dc3d1088a1a5c00b8e8f09da11fc43786ab059651ac993892d24f102668f6800303824252049c00301f6489404d8099209e026407690990132029c2dc80930fa61fac3de81890bb609f432b926f0fa21c8c255845b179e236480f409981f6029c076809301fe026c9ab80990b9a1abc147870b0e2503b607d8093014e026c9ab85b90d2203b404c85cd0d5e19b2076d0950016089c1ed82d3203d02562f0833a812703ec07f907d01f603bc07f80a726ae111c9e4806d08fe03b405d84eb09e216e499e818101321a4435085cd0b8e181c35784430392027c097809501264af445f82e305461fdc6538cbb0c4a32e2077c0fb01fe026c83d870b2089029e053809b2092029c84780a701f603fc077870b0ca503be05380fb244a4f2426f8691068d029e07d844708fe4f2426f84d7244a026c82580fb244a03fc29c80fb088e11fc9e484df0365026e001809f031203ec9ab844708fe4d6404d804f00da02ec01a80ef0b9a53cc57280a7014a04dc1be86470082094c14591de81df03ec9e4844708fe4d64027806d006a03b40978189013603dc9ab84c70b1a1abc0b0816702c603bc08e8ae504a21a840ca812d09fe22fc28387c10215065607d80ff2792137c223847f2166135c857412d81ee03b409683950bb64322096c18901f6111c0da8c14823b4a2461440ef81f603fc0c4809b01ee013c9ab844700da010407685d30b8e4fac2f98217014e1b7c09b83fb04d60a1c05c83a10fd20f5440b81e7036a0e54859409b81f64f2407680f7088e455400e80ef025a04dc05d93570d5611fc9ac804f00da0d7c9128691029614044d2809b035e183417881cf032a17b432c81d70d82047409741d7815e19320cac18901f611fc02080ed044209ac14080b9067a090c3f387e90ff6205c8ef81e7085206540eb86b0835f1a842e381ae81df111c8aa801d013e4d5c036804f088e029c572869108fe173435086c3025e1abc99380ee835f08842c2822281ef03ec3e9847d0fd622ec9ab85ff05264832077c49d1415026607d844508fe4d640c4804104f21f4c3f387fb10b60cfc036935715ca18340d780050402013c053813701de0d248468661043a0ae407b80d901310d2604f91df0d0d026604f809881df12c45a9891301dd080607d844508fe0b2c0d780050fa61f8c26f82010d220d1c9d4854e868f1f4c3f1887508fa002c71e908a84bf32a467781dd19d508063e987e301f611fc84693a9212506be07d833f26ae1aac13c87d30fda0fb423f8445059613ac0c0886f035e192412f86930a5205aa0d7c0fb067e16e49ab86ab08fe111416584eb0302025c4378359035e0a3c349853b02d70d240b586b6835f03ec23f809f04021d4c2b48bcf0a52406c0d7890a867f09e407d80bb0e2a0c660e086390fa61f9c42d87e321da1fac45d847d0632448c5a986172b110c661a38efa84f3025c13c86548597482c216427981f61a4413c805b05fe18341788785088a11fc17b80bb039e10b426f809720f2135c00581b50b4e1d9c66685b920ed09e604b83e4838303ec04b8041017601ec02e87270e2a09e493192688303025c0c084ab00ba03b438e81890c05060607d844508fa11fc0768181279210b4215801700b601dc18c860d29e64c9c35784e51d89060607d84df09d613d427d84f90302070405d80ed01f60624222809708fe127c06b935700da0b2c57280a7009e153a0e0c0fb0176111423f849f01ae4d5c0368091012e21bc0c480ed09ae0b2c57280a7009e070433c90768383132c0e042cba6ae01b423f849f0d4217342e384dd0d5e027c263812f0aba025461441c195ca0cfc100418181f613c427d84f509d6060407d8091267a025c23f844510de03b405d80d70d264d5c0e086af0bb253cc2e6921b05e208dc19e81cf045206520e0c1c1051f115483d41c181f603b43199255013e1a243899044830303ec27d84eb0956025c0c480ed227a137435086e103023b5c3838ede8303025c07d844526ae2b948da8189008232c405c87e321da0d1ca338180812f03ec222847f017601e407f809709ea07020c1c183182218945fd41838c42189c5fc409781f601e427680ff09d6137c23f844510de062407680bb151a4bdc00b805705fe1aac87c93eb05ca561c1478381030604ec04b85eb078a22fc0d38bed17ce189c5f840978276017405d80fb07021114546801705fe015c97b8189012e2d3c2d091af0596418438590c28597017409d804124d246fc3f381d10102189c325428f89e213ac27686910b7e16720c1c0fb088a2a3402b92f708fe21bc07680bb07020a3c77d8183078a0b2a147c47d01f611fc26b8f01051e083e2d3820e870311fc13a428f9d863b3c385828e83073c0c77d8ed103063c1a1bec0ff01ad0dde2a687e28623112c10a42898896006213cc4e52155060600290b081f70604144907505120ddc07d82790302019423e81890082))))) (q (q (q (ReplayFast.packedGroup 6 0xb401c91990902024c7f4901f20fa55142a084390056423a035c44b014d011e7fb82891ffd00b600080070902024c05d8eb909a216cc7788045014e10d42228ef923322c0c7638eff0a8200ae9b092a2805311140104025a43a03ba00ec293018a0a82000c001005600941fe801d01263fa411c8fd2804b00a40a3802b00020094122802d028a011c21b806b023601141fe801d23324042035c4370461011e04a9046805b0094122802b0002011c1fe801d02824b843f5881f0e0a413a012c00107fa0074016802b005201ac2288147009a4d7489f91410452009402d80bf0132011c843409988a2051c114802b0002013401483fd003a01ac9ae9141227e009404c826d050610dc023814106ae334c3bd8d38813303a49bd8111022e02640b984ab0bc24f7c21b904681d3127426c40bf823202fc07484ab0982134c078811102e64a2c9ef87e321da46940488097086e178482f40f185620b1404b8691093a22fc26c40e9822e0b1416680e8817f03ec04c80bf058a0b34078411981f61a84a9285d301320b1405f80f1895603a6348849d2a2102fe868824d032210c204cc11102fa045a035c45104b61844035913e805301b4015935703ee0e7c9e483a727ca08dc23f800107fa0074078802d0d2248940a3804d04aa460457294f3064a0c5c35086ad013203ec31d81750052045c27a894c813311441418667093a50ec3af402b805a00041fe801d017600ac0368449244a02649f28929053e093c342869126ae03c423f860d03921aac2fb877508261ab41f383410efe0f4a04cc02b244a00b400083fd003a024c3488fe91fca002c149924f23ee098a015c02b00020ff400e80931fd20cc47f0402b8056000402283fd003a0154023908708ee01941399199031e03a48cb901f212a06b404c4047808e015204cc4810b6618f2023d509000100ae228802d009e0a0400083fd003a53b417a814727ee4e5c0488089008e1dd41bc802b0956130426993df25161f8c04b843704f5025e24085b305560472023c147272e4fdc0448091005a114400085d3008e039424085b312de4a6486882ab095600a41764047811219d49e683fd003a421c1e09082805b026413b8047005a000402280bf1cfa423404b92a321261f8c91290ed243e421205fc001008a407422a9199083502660009467008f00041fe801d008e09dc84c40478002011c07492e10fce216c1fe801d017e0262074c3fd003a21fc84340bf808e00042d9848125c21f8c02283fd003a02fc8609199086e15bc81f40bfa3ca4b8204cd0bf10524322023c00107fa007401692250d0a42541fe801d044e407a016c00107fa007404986651fd100060498001005a026426889c1158212fc0488fe51c52120404f80470cc902660498fdf005a195400090790b6602649f2907508a244fc035802d00061a4400586110c0202fc07483e7048636946768d2f0c4a19846d740e9aa6241dc07481910b52067464640bf88a202648a0800120f2120415580e51cb6024489f805b005a09ac05f830f208902fe94c8a068133000404c8451000202fc266943b15c24f5c83c40bf817e41ec0168003000202ec348907920ee002c91285a920ea096c300829f0fee35ea05fc005005902662d99078805b000c04c907c8003000c03d8093036a02fc268907d005a0644aa085a5012e1534000881111164d4490481d503d500b62b9802d09a241ec04981b508f6031c83b853302ee0eac07d869100aa0ef400540fb8b7203da016c02d000d03c69f293eb26ad00b6001807b017e1344016907d0a6613a4319957b00aa55d43f1907724e250f482240bf81263f7c560840f095655047f1402d8006024c26882db202a41f429580972a82169402184ab023241145d68054800f04b407884d1005a055405f8007212641ec80e9545004e4232078c155017e001c23e809301763f147f280d709aa06d44128fe302e6063c2dc853b0ada01540788751001500b605f8007012600b426886b50aad031e80a8fdf2a8a41da016c02d017e0434003402d82aa405405f800708fa031c05f8039000e03ec04980bb02e6058c0a18fdf01c6014c1649397175a00b4273850d01ae25220a1c0bf000e059caa280bf000e050c82d84d520b1059e04981431fad058e049816304e6551405f906d09aa427a0b1c2731fd905868768a6082ab02fc00392630ace02fa08ec96f0d6d03ee93180b281df14ac6fd40bf9dba03ec0778045017e001c04b811d1db503ee0778045017e001c0498eb51d62024c05d80fa825b0014003411d844e02ecaa285b91d82042e06b920081df001c00280bf000e024c05d80ef1d6e3ad47578eb10d2a3aa402180fb8e2a025c75940ef817e001c2688eef1dda3ba43488ef30ece11f405d81b50b4e1c54775852b012e160c000922e81870ab476f40bf80ca001c06187f310ce4a6c05f8ed68187487c00340bf812600ce2688eaa804f11f431c80c321e1001e0138003013200cc07780bf215e42cc23d95450b7240bc97481b90fe2201c413800702aa42d485080f78eb2129a05fc0030066423c0019095004e000c04c80ef08f616e4aa284cd036a209405f817315622b34112822704de09dc139901103ca0cd481440ef81263fa2019c02700ba03bc23d803281df000c84a409980060262076c4d11fa1026604984d11fd1) (ReplayFast.packedGroup 6 0x4660008f9c822700047d1411180023eba086c0011f3d042e0008fac81f300047dc40f380023ef2078c0011f2903b60008f9681d700047df40e98002386205dc6a306020b3c07540778ece11e42d394c880cb06fc26d4047807601da003c003298619a40038047000214d4240809f02ea16bc70e809101ba1a4a023c001013e3c2c33486911f4a1c2c7c880470bb21d447c5859302ee068c3448f9f081e466c7ce404780021c2c7c8805504ee063c06094fb0ba629f47ce4007800e002c0008fa3008e3e2c000840f1f3a0fb43488fa50c6650dc454911504ee3c2a023c0010bb23c2c20795451f3a3dfc3488fa5004309dca7d400780023e8c23c86690f121d9c2dc85a7000e07247c581b1041e33347be84cd0579001e00085b92a8a3df47858189000a26443c287870efe508ca2e82e30d3e015416a8352800b324c0d083e7048636b2001cedb00023e84734809108a25354a2d804f1fc63d1c82481890006053c846400380023e840488e6929aa013c824845128b63f8c9d5907713aa121406a80ad0cd21a4497a84a90016178484584790ece083c80c800302be05d432e865909c23562001c0011f42024473494d5009e41249d590770bc23d1c228945b1fc606243358c7f193210dc57f935721010006002800300023d240038f45088a4aec99e4007800200140018f4905123d0c010804700ca10dc5a1840310c9000e00180011e9a001c002847b004202ec99e80d726ae17fc0238633036a0a4c8fd4005800a00047a340dd88d618fc320865b28c1008600080211e9502fe17d82e9029a25ba010c003000a000401084811c1602447a3809f0a6a05d434880be8043011c0108003000a00047a38f490b7206d434883e70486002c2d387671986347c6d64021808e11f40018005000202ec7a3835b01f6081c7a18f151e4e00841988f448043111404a8021041e3d22062c2bf0569030e23f844510dd02fe15f838281371acc35085e7128d024e00585a900aa090c1f3819318d501de09d80f880bb16fc00540278a7e1c5c0ba401d8ece168c5c8849d1a09001600180011e9a0074319847d00ee01741f680270002001491293c909be1bfc7a44005800a00047a24077800a009c001800101fe3d12023c00100063d32002c00100063d34002801d800200747a5402d80ee22b45794027808e009c0008e91022600b402ec0011e85011e02e844508fe000c2a480bb0b6613b474780d705961aac4a486ad13fe1654023809a80bb00047a2802d004e01740008003012629d4a6d8f4c812700047a1847721460ada02ec0011d21009e016801d00023a6c7ad8001003a024c7b1844508fe0fb402e80031eea11f470a843d24223c840138f6f09da0b2c3568639008e182c2a08f30804f000400e8003004e3dd2049c43900020074001811b1ee900b600e8003000213440498f751d363c8405f802d0c8902fe00e80010126134417c8f6e8127024c00180011d3a02fc000800309a23c8c1e18f70817f02ec0354093817601ac319847d09a2000c00080bb01263a6478f92031ec202fc7b981610ddd02fe1be88028127134400180010a56024c7458ad524be137c03c8f1a812715344458811036a1694319847d08961344000818d0786254486981e91d3e12ac09b80f30b7e2a34293851f00ae0ee426f8a7124890076001801d012600047a44093812602fc2228006817f02ec05392250126001e0008f4508fa180400340958d22002a00ec5a5012602ec14f8095003a0004149857301223d0c7058f3509a206d478a83c31d22270407f85d326a63d14091860100aa35ec65e85bf03923e4c1064095803a000435a8f42803b0fb4295847d000218e40da819f003a491406e8e90812700047a640778bb651d2015c439080d001e149863923f2487a002c2930bae487a000c077012a02fc04984d1000a000400385b3090200ac05d80a7038e10d422280c30a6a496c57d80c50582046c85440c58a6a049a061c445086a02fc04984d10bf600aa04ac0bf012613440028001000e12040158669017602bcaa2854105563a040538047086a17ea03bc0770129024e00080070056024c05d80a7086a112c22280bf02363fc205fc095021a00aa04ac001000e00ac04980bb012a029c21a844502363ac204ac001000e02ec04a8099888a029a04ac0bf013212ac04a802b08fa000400380bb014e10d428892b7258e4f7c11c885704d605cc75681911dce3b3c8768581030e4afa05fc095000a00ac0008007017654c4053843516060ce204cc095005611f400080070176029c21a86392a12046c11c8ef51dca3b349c08bad1d81025626880011dd20004003802b0176029c21a811a800b00140008edf012a02ec0008007000a16b404c82df0216421204cc0950002001c002828920f5025604c84d1012a00ac002810d20f5026601580930cc9025600080931d5613440008007005611f476b80911dbe3b6c02286330186443476c8055088a0cdc2dd40778056498c9354005800a00ae001802b210e02ec00080d7000e16cc2408093088a13b4747886f12920244a55859507a251ac496852502923fa2023c4450d2e01dc240886f09da16cca55859507a21e04a3591b3120d00b62768078805700b401c8001000e120404991990b6600ac1fe84d101da011c2a0815d24d500ae00080070b66)) (q (ReplayFast.packedGroup 6 0x14bc15080a68087010c755801d1dae06cc74880051d764c043f18485015a00cc0ba863104263b848e18edd012253a2021c01d1dae06cc74880051d764c043f18485015a00cc0ba863104263b848e18edd0c7e19043f4910f0fce1fec87580911bea124c76d80c50e9a01da019c01d1dae3a440028ebb26021fa488787e70ff61f8c8758033242e124c76e85351db500ce294801d1dae06cc74880051d764c043f680331dba55dc0468ed880673aac00e8ed71d22001475d93010fc643aca0d8055006603ec76d4033803a3b5c74880051d764c0402187e2800b007476b8e91000a3b6c95187e30066150476e80439162064a019c1b31d22007476b80051db64a8c3f488170fd6212c24282131dc20f0476e80331d56038c9a2806500aa0ebc2db80bd001500ce0d9801d1dae010c74880051db6084c77083c11dba448c21a92bb058d001601981b3090a02446fa80cb045a18fc320853b071a02843a68004814302446fa80778b725182019c1b3090a37d411681bf0b5e4d9ca5e89b90476054200ecdf50122007401981b3015a1634225830b05d500ce0d9801d27623aec00e8ed900ee3b6c019852f1d224a443f6808d8542064a03bc1b3015a12140488df5041a16bc18684d10eee4cd49eb401d9dba1a34770801d1d76134475580770129007600e8edb03661214ab3401d8366007476c83ef0d1a3b8476e8e9103220abc3f1888b016e434c20a829e808706cc242813101423b6c07e8edd008614ac76b808d0d1a3b641458ee10c02456431c88b50b9503f610483c680873a44022804301fa028476d81311dba06443468ee1055e15fc3f1888b1d5602e486994f7053d010e02a868d01423b6c748819b01fa04c40d984851dc218e41e38edd274e444c44580450086434c2b18ed681fb06cc1f683ef1dae023476c40a1826206cc24280911bea1a441c680cb040e001405080fc800b3a4475581b303123b8400580ad090a3b7425485a70ece16e40024131827e04c476d868d046203ec75542319dc206cc348800b1d7602b46fa8077018a3b72098cebb0a5e08c476b864902620fb40d984850d1a3b8431c84451db2180423a9159169621941469411253508c675d81b31d2202341ff80331db20fbc8718edd0d1a06c4145832d1dc104fe75d81b3090a3a4402a83af0af608c476b84d1027d08c602280b904c21fac3f1828d105643ac37380d083271a34770415d83260644436867f00aa4a643ba400f813255dc11886b520ea0264abb800f0b660ac40ae8f45007e10f4122809924d61f8c3f390eb03a2021402d8009091e1584069829b035a4acc80b400f84621ad40ae80990b6655dc2479075087a3d1484381912aae463c7f085d300ca0a5c007901684630264abb9047013255dc2d9815d05720ac412b80ad0506123c2a482311e8a41d40c881f6846316cc048844b09a21a4405f839d0462103487984cf21b2435c2c6952501be069c3088c2905ca22fa15cc249208d057604c85b30562029eabb8ed88133029c04c92250219026604c815c814f01ec053844502190ade02280391dad097629a8481126a476c251921a81431204050833d07924d9a062c23b0122120429a8175018a097215ac6cf0eb50ac624280d513490ab62a5857505ba228c2d541d78ab613d4219417f8bba178485b413182fe06cc2428437093e04c476c417f83663b7c242868d093e3b840988ed911c22efa098c073135e4bfca908131223104fe0bf81a50d220f9c121813f09362db209fd15518d2095c6138055027e0b6462c862518da198432f8c3d06d231c209fd155090a02b4206866122de04fc1b3401d8d1a121421f8153003a075c39c417f82fe201474941d78cb20aaa00ec4851be202b400e915b0122196486c92f6803b1a34136843f25fe137c0a985ff0d2a01cc24280ad08d614a415592f7082212ac01b84f901221a4425484f1099e075c31d801d01a60a3476e85a5055a09ac333872326523a742aa8e9e803b095c0af82b1055a0a7c00e42b19d32064461442ad84ae12dc00ece9d1336007474f41d79be2183494181d70c6d0aae6f885e515fe0bdc30686ab143e0bc41b581ca8547121405681270ad10a7e1378ec8852b33ec31388230cbe0fda149c0fd242a0d820d0c1a1067909e639682770a3507163c081c504f104168af857c802b014c08282ef002a1192148c13b03d90a3e225811884a312142408250851711cc23c9086811f0f3c0474283891e0aaa13dd13906860f240694279879e0342136c0031dfd098e0b094dd0291096e09d923f008d094e268811884a31694089424f95e6509c42b42418db2177a11cc6b3265908de24d849d1b8508c691d86610cb2277c8ad4227833a0452008c011284d089608989510015042e9d2810a84470f9c1b183148443143427d9258843b206440e420f8dba18b2106c0ad048108060218ab483ef4bc494541e58b4a485c0d8850e8003000461d41d580020a520e7c0011c3d071e0008fb4838300047d841b980023e920dac0011f4106ce0008ea2835f000470e419f80023e220cac0011f09061e0008f82830300047be417d80023eda0b3c0011f19058e0008f8a82c300047c0415d80023a920aac0011f2105260008f7a828b0004785414380023e3a0a0c0011f0d04b60008fa6824700047e0411d80023eea08dc0011f65) (q (ReplayFast.packedGroup 6 0x282c01740018c6619a40da81450c92001caa284cd0b721344048827700ea1c8c57d93d70ae211b429b8173013a01340a38451287625bc9ba8693016e1be43f58a950f7a19442e9800103ea04cc036828703a502763198005056e51a4088807902cd01d60a280072a8a1344a0a88b30fda4b8427740218392058c089809d0015001e00381b5030200840028075021a454c0a24075815e01d401440218302024401080eb015e03b44e08659035e027c30a40ed828a462c08c40eb828a02bc2e989c1030204641bd80988043060401080f30371008605780eb023248940a280ff0d1e04b4077802081d703c40c080af01f203b407e80eb0e5648940a280ff86f6071a076c0ed038103f60778b5310c21fb4945814481f303f407580ff01f2070207fc5a901de12c42ac88950fda4a440a240eb81d6176c08d40fd81de03f42d480eb023614b422d839681fb03bc35e81c1023603e60ed814481e3060407880f39382174c0778ac9028903c6057819501d616a40e78ac113821b742558091097e05143498199256214bc0a140ef832e0512076c72b023502be00381b5022602bc0c081192b2a0512057c113000e06d405780ed003203fc0a2816127a20062076c0ed000a03bc56040ed81e2051407980571f8e12ac07640f3828a1a3c01c868d032232c405c87e9221e08940dc40f1821a02be00381b5015e03be255814501db4f3c0c040cb80720872062c5a104a2127a057c007158202bc0028019023a112c546805729ba03b2057c0af08e60fbc00381870a561a3c225819f081a2a342e9814500ae1a340a4819504fa1cac2bc40af95820514024d1530009001e0038049090609d2024c007009203fc38a40498092001409680072b0605141319203031203c4a09835b038d012620780078302046405780cb0232001c0dc810d086e176ca408144800f114402480c50a9205140c480b30fc643ac0898007242e13143578162819704642a4868d015e1144003c07b000e04b2057c145000a1c5405740c5818a0a2408c40c5828a032c0029225018a1a3407781610e12071a077c0c50d1a10dc0c093cb03710316065800508a2152400384810196001491285af0a6a24d40a0817d031210dc8cd93df01e612ac34880c527ae0b0409140cb80f600a436584350aca032c09081810312538c9ef918f01f212ac2ed82e1038d032e03d80290d96159429a85af086a519443287dd09be13dc8ed8173231e02bc0b08063070a5132057d4e3021901e68e18a268053051400c81b5005206e4035c4810b5e14d449a8691013e0312014c289025a00148e6946d0fc600a4431810a803300140a2801900f24734089806b023101e6002812d0032051403c8119089613440c08197015e1fac3de941302aa29f42e991c8815f13440c0827716ad01e61f6824e803306e43488079000a04b40a281b9003202bc23c852b01de095c14080cb08fe11149ac800b0b461d9c08c863907da10f41c781050302137c2d8842a81df03bc14080cb08fe11149ac9347001604640c0843d071d03be23c852b0196111400585a30ece03bc26f857d1132055408c881b0bc21712077c47f085617fc0aa88df023101e6002812d028a06e400c86b509a2032c348807909be002c23c852b0b461d9c2be88990fca05548b58180819714ac0b6810c815f05140dc8019000a00e402a819b04e602e43f4910f05a2025200cc1b90032003c0894019800a05143c1812c800b06cc07e8019000a3a4406580af01de04fc0c880b70fd2443c76e8edf02d216944a88bad033a002c14285bf188505a605780ef1d2203f400c80051dba3b7c02a852b0b4a18d49f082a51db255ac15b413f80323b740778e91030a04fc002828501de169474880af019603f476f8ec90c6a08043f187e9275e443c76c89512ad6002c76b83eb0bb616fc6a7413f9d2203bc0c280af000a3b7c09f87e3156a134415b413f800a3b7c31a80ef0b4a3aec74880af02ea03f487593af28863b6406c956b05da3b5c09b81b681df05d476d40af82ea3b6c75580af032618d40ba8e91027e03bc76b80cb01fa05a20c9c0af1d22032c0258eab16ae1fac3de858e81df05d474880cb000a064c77e8eb7096203ba0c9ceab02ea3a4406585db039905d60ba8eab015e18d474880cb09a23b5c15b89bc82eb064c2dc8e910082121407e818902ea08b45e787230c623a4406588f5015d064e00c8edc82eb3a4406594cb1d75030606092f682d31f442e9931082a716f496f4151a61205a209fc55104d904c6173943f108903f674884ab0032032c07e8edd096e3b6a07ece91019612ac2648ed7049a176c05740ef8032001478184b71df9032e00282771dbd006600c8e9081832bfc0a94019815e09dc00c40bd8e5608bc5214019803202f42688ed6817b006405781b32aee3b642ed8437071205cc49e83fe803302f405781b31d5655dc0c492511db21f9c3f4885b221e20a476b844b00321a3c76d800b046a0aea05ec0af1dc206ccabb8ed923fe3b5c225801909a2524c38580c1276a3b22057c0051dbd02b629e83428087169c3b38042814f190400e40a18b4e1d9c046c49b093a371a03bc47901dd010e6d6849d177500ce057858c803b02b42428174800b06cc05684851d22007476b80051d764c043f187ed006605d410986311dc2470c76e80431db6) (ReplayFast.packedGroup 6 0x812078c7eb27e61f9a077d2710fa63f4a028c44d00a1039e13593071a4d032604f8240815b2384000409d800207cc5038350811f0004038823315b100ce1df8f46805f027c00083f5011e0342014c4971851006e04f800113821214048844b09a229f4208840d002e133c25f84c900361a3c01485df005e16cc11593ef034e037c142809f04ae001465880ad01f203cc02a84fd044500be000844b0036104400b8a7d1382095c0178345093a2b6433e8c66805f027c000844b14fa270400d84d1081a104400b84cf097e1324347802919620a1412b84850bbe43cc0488005017e272400e802f034e037c2a38c4301f2312c38c85130b3e002a017c001013e27240de9145136e174458380d301e2057c07982d904460152014c68d0037027c000844b0822005c20684d10122270424280e700361a4424e80bf21b2007401487cb095100a600080910896103400d89c109a2039c24e80bf21b200742428691097e133c208801721e600a401784410a7e1adc1da952501a60274308402f8002006c014848508961a441798411002e039c01983b501a638040538883063e198c048840d1382134424e80bf21b200bc26784b514fa095c26484bf21e6002c1f1809707ee29440f0878d17f9025e002815d10e100ce00d844b0d22024420689c109a2039c24e80bf21b200a401784cf096a29f426484ab0016095c019899b1e92169c0778cee8067095c01980c9185100ce2d38096805f0f9c9b983930ccd00a600080910896103400d89c109a2039c24e80bf21b2007453e84850d22132426784ab0822005c879802f034e00cc0af914501a6549458392ff255613ec00581a702be095c002802900623f9412f813b030500a6014866304ae169c0848097133603be14a8d00812f095c00280cb10e210c466c402f8002027c048844b081a006c4e084d101ce127405f90d9003a121434884c9097e133c208801721e629f401780fd01de1a6427c851307724aac45f82e705ca0b8c308952521ae451404b853d03f2072c1a683a1186103f6105818903223f8a064c189298100be04a801a80530f6401487970f221e746da402980521e543cd8dec805336c43c68db28037112c53e8cb1050a1a4c00d80e7093a112c53e89c104ae336420680290f82144c1ae8cd08053112c53e89c104ae03fa00dc0010d26112c53e828519620324073849d081a13242558411002e13444e08005090a21c44cd80cb0d7200a400d87c109f20ee43d687b51076496424a827a805300046218d35034e01fc1108c02803700044e08005089629f465880c901ce1034264887104ae0a1424e84110036134407e80f90356069c2d286b9037e05bc017807f005103f6000844b14fa270412b840d2b0e13ec97f835481f3308461f807f17d103264e0844b14fa095c000844b081a1324268837f01be05cc4e080e7093a02fc25f84cf0822005c00d8a7d0122121434980f90192034c0788cb1050a03f43da80ff0cfe21c207fccdf19a6188466d40fd87460e941ef82d681f3319c3e083b90f6a50ba079c3a31c660e92078c09f0a7a0594a4786b681930004064823f02a1039e000844b081a2654073850b0822005c56c8a7d1382095c22b40ef8896103453e89c1000a31a40778c6f0a262fac03f8257184d03be2258c690c4231b2028c00100a2019c06a8ac1253a143405140ed82ee449a03cc17700f103ae00083b300d1022e045800081d30b9c8e240e780021424ab740d990f649aa06bc3d725dd02e61f58c66816f0b1411340b5800216cc14940ab800201bc0dd80cc814f00042a280a6804b11e4012897e813b0b9444140998002037c0d383eb013a2dd406a800504ae30bc43895770131027604e80ab015f10942ed90628157037c0d3868f01560004abb80af000a19ac228944716de185c5bb40af80f6026412b8b6481570004abb80d5000a0a1412b80991962308204ec09d02fe419204ec5db0bba417204cc24905723f4c56e904480eb10f4378406d81ce0002022ccb10b12015c53e8107151900be6558d2b03b23002014cc0317e607745ff4021813e00042a0821b037e123c2d7936703c6496446481fd0c8638bc0d0825c8033530c0004007936644ac1594001828a00a400c8113000204b400384d10782046200cc001005200640c88021001616a4096800709a20464017826b08a201342d98099244a10dc3008dc1231e53b42f08154805f00040148021000e134408c80e9001604b4022819101721f8c3f387e910c6216c8878387005e15cc04c8125086e1754203402f825a22c408940298d1a06e40178029028a176c000872b008a0644055402f8042002a014c253000d00860108691037100860a2800709a2046413b8045016a1fac3de91150d1e04b2000c1b5000200bc09680072a8a13342dc802903721a4415e80208053001c26685b900524f5c026814708a250ec3da83d7138a1bea017c68d037100060da800100ea04b40a280072a8a13342dc80910d1e0274026814708a250ec03683d707ce045408b817301b208a405b8ae112be0c943f18afb27ae1a848758529039200bc9ab8419250a19ec1e9832902b6058a04ec145090616e406b849f086a234c147407584ee0512000c1b5028a001c2dc84d10c660004253872300da0adc371406d800e16e42538757099a0c240a9804d028e)))) (q (q (ReplayFast.packedGroup 6 0x1694295800f10ea39549358039019612cc3f387e90956074440b910f006241d403193af08e600f40ec8075010500f636285a50a5643d42c188c707621e3c25084b908ce21e2018c5a50022003c07c809100e60464018812d01d6111417f815b035a41ec11f841321ea07a49a08fdf026e02dc02a4011801e396472a80d51e8600140c8926b0fd61f9c3f487bd0ff6443c02280470c661c2c13f90450636015401e90790b4a20749de801123864e9c2558729202a0fcc1f88bad11823f7c4188291094a09c201ec00f10c6011c06a803d000901263fa9074808f41f40228f4303220354002926b0fd61ef43f4910f0c92162405e804a808b41ec06a8005001e218c0ab907d008a41e401ec7f500790116348800b0b520354002800f10ea218c29584790ece15f426f8069007b4e9483a400f8fc6003c06a803c801f003c00580450d2241ea022cf43008a41f43f18e5b012249ac0c88005029e05a40279044801f01144458789001e41eca6f9015016a41e4295945f1e85003e2d4804520fa011c83c85b30fea003c05686cc808f011483e80f90b521f8c29587671e8649ac00280670c72048a022c7e3006e00f6002926b1e8500de72d8091030205a47ef868d006e063483d8ab51e8500c643a84450a56003434680c5024a11e483e401b8b92085a006c00d00a200140188f450876018c00d8f4901f2134478a803d0d1e1a340058f4b231a1f744468807242e3c9cab38f470416254201ec051000a00342688f1500623d149018f4c803700c40068051000a006c7a28f4d00c610ec9d2886b0fc213448c68f14803704d40188091001a0144002801b1c163d1421d815908960a2434782151e8e27a412b899b016233da018c163087e00c400d815d0b8e05240618091001a01440028f49008e3d1c01e86dd0946046c8a28048807b006c048843f029205742e38031032a1a340d6800d1e92011c7a385a500a200142e983fd1f8e55ac02b8f151e6a266c3a0813b21ea011401e40499e4e07942688f14808f0654006801b087e3d24018868f0016169c0288091018604a44cd825702ba171c07c809f0d1a2d3c8f485b907ed00c621f814909be006c0ae85c7018602440068051000a03e47a682f70c1a2bfc17282f1028206b40b18f4909a2022c23c8f150276559c7a3820b058500362688051000a00c40238fe11c52024400680570072112cac18311151a3f8c255926901961f8c7f28863026a4e947f4404780620144002800d00ae105c7e380810956560c0658fe280630144002801b001a17bc02b85d308962a3425580312b061fd49b7908d0196424a018c00d0062062400d85ef0ba62b24842403180a20122006c031001a014400282491fa60144002800d22a603cc15c4031801a01440028091003603e41b2874101de1f8c87582491fa6454c15c843f02ba05242e3810723d2011c9eb8031242e559c804404780360034028800506ca09247e99153057210fc0ae85c70bea1d040488149020e062407787e9221e205c3f587bd0ba621c4183800b008e043c018404780e60144002813b031203e42d281e9035a1a3c06080d2801b01440028039008e1f9c0e891010896003405f84d10036174c07c95830b721324144956701e23f84842904702760612078c15d029213c45a795690a4e471c0a0404789a202fc02387d31fcd011e028946d0009003605f84d100a2001401c801b0ba6112c023819124d21f9c0e887fb2202003402b8a8d0956032c12d80819fc21fd47f2400d80a2001400d85d309a202fc2258047001a0cec7e9400d80a2001401c92690fce074488087e9221e1fac3de87e3032202fc00d85d30276020400680f1209a411c18387f50016412c3479427209d03c605f8051000a00e400d85d3196203c2023c039211a3f8c0c4813b0fa61f9c0e887fb0102002402384ab151a015c824818584fa03c205fc4d1012201440028039033e49a405f81a108b21a3484740bf8896006c2f585e500a203e42dc80bf152a064c0c241a181e642020cfc7e703a2014400d85ef000a00e42e9910101e60cec8234195803610fc0ae9569028103ce21f814902ba030c00d85eb01f202443fa84eb22e21a340ca403d807a204c0798814813f027c1fa4001838a0002060c0c10001066e1a8800082e305c4000401d803a000200ac09f002906661068000824f027c0934197813e075a0cac2ab0001064e04f820e830f027c1418000830b0a8c000406580ca00020c0d4c50001009e04f802682ff07ec000412f813e04ba0bec09f095105d60de800082df0e34000406980d20002094c129000105a6a6a8000826b04d40004159813e05620b3c09f04310596197800082c74ec400041618fbe00020afc09f098d04ae095800082bb5474000415baa4200020aac09f0405054ea74800082a352640004149a5fe00020a2d4590001050e947800081c303840004141943e000209fd3d9000104ce94e8000825b49dc0004125a6ca0002091c673000104864db8000823b027c0fc411b813e48a208cc9af0001033e0678000822721f4000411193aa0002086d1210001034e069800080e301c4000406f80de0002080c09f0201042e14c800081ab0354000406780ce000201ac09f006903460688000819b03340004105837e000207fc48f000103e6242800080e701cc00040f39036) (ReplayFast.packedGroup 6 0x4c00d8691001609140078f151e8a01ec4cd829700463d2434688691e99006e0098f4500c6002421c803f003a02141a58137001e3c540088f4700f63d2c00d802110ae070a010c0211e4e14bc7a58f4524321a3c7a64021a72e266a00dc0131e8a018c0048439007e00740428245069604dc0078f1500223d1c005801b0056217488794df1e4e06749cb810280373d1c00485d30bc63cd4164939725de213c25586d2802700240078f15002200840e18f4b006601547a3885f10ae217441590eb221e4d047a4801b00263c9a011ce0b012203940c39299133500860088f451e8e003c78a80f900423d242d9806503521a4404940218a561a340b68f4c803b3d1400e87db10c60024031929b0d1a3d3200ec01d0fb9006e2d980f900c9004600d8f45001e3f840049545202e05dc98087e70fd2216c40b8021210a004407d908300aa06c41c5809480432bcc004401b801e002401f807b01f20ff4048843900c6008c3ee881310ca020c04281370272091401080311c1616e4aa284cd006e3d2429a81990612054c07280e127ae00e426f87d91e9a272400d899b017650d201cc595084e148201bd5451e4e018c004807b0362266c94d93f71e9a01540bc838b0016506c345880910b6070a018c245004255142dc8245004213341228021001210e401b85d300624b1c9ef826b03fe05cc0bb9135201100de0048305231e21840b9818f0fda04542b8805525c20b243ac8cb08063002421c803108e64eda018c6c900c6002421c854909c60e12010c063001210e42a48f151c4616e40108fc50d064c049ef918f0fc612ac2e986c921d600c429a8fe508e60dbc134841d0b861c3424840319e2a00242b58569034a0e6c1cc8759043e3f9c3e68fd2804316e4004802110c21fb494592e1031e0154a5e82771fcd008607c822d0c6214ec2dc80091c4610e42a483ed256e0c1445c86c90fc600c47f284e300421f647f440318d92018c239841f083a20fc2e085310921008e0048439001e1f940118f15260226c47e2402390b21f940048439007e5514011930125164b8495b830502e6063c13584ab0ba601544878267203a1f34804402380463d2404881530039008eaa28f27100e007407d941b00a9007642c81c30011003e007801d004600c403180090872538c8c68f490fba216400494e30022070a018c00929c63d1a011c00f2102007484180091e8a1f4c3f3801110b62bcc842401d801e03e4004801d1cc642047a281890fa61f8c2dc90eb242e405c29d843d23224f7c84284ab024e2f3a00ec00f0012538c031800908723d1c8c692030fba3d344038859242e070c0b78f268033347c9c580d0801f555c004c00d0012003c06a800500ea0062007c00f20ee04fc21a8019803a002483a800f20ee006400280631e860adc8df808301da031a00ec00f20ee006400280230d1e002c00e907b001241d409b813b1fbe031c7a182b702ee02cc3f381d1232641149fb827900a9008e7a1907d0046001400e907b0012539c83a4023801e006483b401d801241d40079077003a41e400c80050d221a34005886920f900760079077002305540354009801e41dc004801101f6004400487f520f2003c83b85b9099a1a44346800b057a090c1f3804320f90046007907700123d0c0a2800500721fd483c8e5b012241ec0089015036205dc05987e9102e16e4222801d00aa0e2c005868f20fa18cc03c401d834612f425781210d25004683d800f20ee00247a18145000a00e403980f9220e08b407183290b122af43f5882b252607bc0f8846f00a64112004c00f20ee4cf4007907701f20074116863100223d0c29d80551fbe01cc72d809101aa001409d8023001216e403482ff0a8619dc2e680dd15ca41f483d8211237e54ec00585d302d613ec27c818280473f7c0079077003a0354002813b00223d0c0208055031603e4116853b00e6396c04885b905fe150c33b85cd01ba41f483d946d04221f9c00587fb201605aa00ecfdf0fea41e480a80db00460072008cfdf0fea41e400790770022405406d933d004703547a1800500724c92008c00f20ee00443ac875100163f7c3fa907901f214ec11686310b4e007406a8f43000a00e40c480b302761fac3f4882b102e07a40d6814123e60a342c48966803b003c99e9076802f05840a1401180e6003c83b80f900224f54a2e84f5029212640cb812c80233f7c00887f520f2405429981ad1fbe242c7a140118fea41e400790770222001401d8f430022564c80a401182324f54a2e84f509320522007c0170092005c0078023035a041480a817b006241f423a80110b0e00743188b468023003c00b8023020a4054018907d21d606b49a180090022218c0998435168500c600790eb002e06b408290150a5e10bc7ef8e5b012206043468005009641ec00b8105202a14bc2d4872b09663d0a011c111000a008c346907b1e8600e434786d50015008e0888005001e218c9d2907c802f41e47a185a5002203e472d8191006e001493580cb00621fa425581ed0522205c88781371fbe07ac0d681b101a2033480a8023002e01bc9f1811700aa08f4168805d176900de08881ad0322003c43a8e5b012205a40279045008a002c03b803d20fa22543f68036808b1a44347907b029e41f201ec52b001e21d4a2f807720f61a3483e40318322)) (q (ReplayFast.packedGroup 6 0x2446588049800e011e07c8021004e00e40188023006e033200ac0f90042009c01c80310046066c1198014808b16e40038043804e00c40994041800e009a01fc12d0cfa05c201ec0ab019e0bf201dc2e505c60a7201cc0f90042009c0864037802a0f34002403580f6053200bc07b04b1001600b8004802b0054002403381520012018c451000900b60a380048057052c0024029809a0012013c0d50009008e02780048043019c002401d82fe06aa000c00102f9006e3d28516802f019c051401580ce0292009c0ff1269003e18e83e8800f00543248007001210f400780c300e601ec07c83fd01221fd40348171088a13ac00986910bee05f40058017109e03f40538375012e095c00d8cf90bc233c487c81df146233dc3c78cea802f003c0b88013088a05cc061807300f603e400483fd012216e406e86af003a015407b8017025e026c02c401d82f2063c7934015800e003c00a81710d26004e007806909d605cc0618073012218143048013002e213c0ba80fd280646cc2bb4017888a030c04885b9114d004e007806909d605cc061809100aa004c0bc818f0b72486c37940158d1e003c3fa8171001210f400b801521262ae47a440178012426455c8f4c802b001c0078073001217fc2fb801502ee062446f8017209a40741ba8fe6802f473400440158bee17fc004843d007e01ec1f68f4b0386203401686331196215c135836d286e266c02a8f270b62176410540078022001c00a8f4d001e1fd47a48009087a03e400e8691002d0076003800f0fea3d2400a8f4d08f205c42fb85ff1c0a3824004843d00e601ec1f68f4b03861a4c2ed88cb005a18cc42f885710c21e24125899b286e22ec3e787e11e4e19c4337862906ea0eec35d86f71e2a233402f918c802b003c0b885ff00221fd47a484451c0a3824004843d0cd21274347868d0cfa19ec0058f4b038605042d388cb10ba06b40468d6b0496091c40b81e90ed204e40ea4007801210f494591910fd2205c00e8007002a002494587e9221e10f48c8800f0fea01a40b8844509e21a348469093222e4ef42d28fe70022003c24e868f0cfa19ec0468265001605043c7819d1c02368a00ac011001e1fd40b884450b721a3434786770cfa19ec849800b02be05042d3855f035a02344508dc4800f0074004843d27be12ac8c8800723b6003c22285b90d1a1a3c63a870f2125001e00e8009087a4f7c255918f0ba6464400780c300f61fd40348171088a18243468015211a424c88b85a51fce31d400384ff0051007600787f5004200740118011001210f400780f9088a1a44005817d004e42542d3849d18e9009e050908b093a16a463a40238042007400481f7087a464400d93df0956463c2e9800f01f21a44005817d088a31fc2dc933f18ea0ccc3ca83e718d1008600e800903ee10f48c8801b25161f8c43a93df0956463c2e9800f018601ec04890990fea01a40b884452126137c2fb8021211a16e4349857123961ed43038527225630a200ec00903ee10f48c8801b25161f8c43a90eb27be12ac8c785d3001e030c039807b0122007484c87f500d205c427584f12126137c2fb8021211a1a4c0118fe7242e4074357853b0b9a05aa011c053020251440d1803509860f72010c00f00e6002488b85a51fce4e6c1ba901c803b00240fb843d2322006c008800925161f9c0e887eb0f9e10f49ef84ab231e003c07c87f502e2111434885ff02fa007407c8691001642542d3817d00124a2c3f587cf093a0994140862f089e0e4c084401d80221274004843d0022003c22286910016028403484f109d605c43fa85d300f6007404382450c4600842838cf3046e375410f878d0cc6374a010c5ff0c36303495e87950c5e301c14083e6803b003c03484f109d605c43fa841700f604dc09d92bd0102130c06b401b801210f4008800f01f2413482787f50d22412c00bc00b02fa028200ac0090bb625f2009c033031e0152008c00f088a005a000c0270001003e00480110026003c00a9081239e421200ac0090872005455c908c802b002493587e703a20d2c09c944d03221fa4887885b0fc6218c03182a910524a6c00d80212131003e0098011001e00547f08fe3003a002493587e703a20d2c09c87e9221e1f8c431867f00c601f494d801b1fd200861c3804a803b002421c80d9002500563488011002a091400e90810d1a008200ec015048a002c004801300fa00fc03d926b03221fac3f387e91096074442d910f289a4dac1c38e6104ae10f4189918f010a021c9ef85d30baa018409b813d023e12ac25688c306f21f2402a846306561cbc1b940158012004c008801d002a10e454e87dd0d1a1f949358021801200fc22c908e802b004c008908124d61f9c0e88191003a002401f843d03ee4f7c8c78085010e411c25585d300b604dc14b92ef07ce090c2318015184d007600580130022002400e908124d606442d4843d05721fac8c788970ba6188c14b805504861cbc3d1401d8026004403d801d0322022405380911cd221c40c78055052e0d3c5d6401d80c6002421c800b0026003c94593df231e1f8c3f386c910c607441a58139003a186415384e308410076004928b0fce07441a587e9221e01f41c3813900374a2c3f188630872463c9ef80630baa186415384710841004e004803f1e8a10e4031801d010a) (q (ReplayFast.packedGroup 5 0x2e945cc82ad1745006601c80f9004e00c4005802102b6033400785bf009e02ac04880150d1e005c01589ad2502003405c4017808a009c0188039001a00b494083250096149c0b88130802b002c008c045012200342df8031008e1a7435484dd003d003e00580450002009c01081510d22003404c868f0029002e0058001808203e400780490d1a0044010803902b62764000802d0a32010a000c0110072005c00780f90f12012434680010076013407a4017801e09ac07c80190092005c067808f0036197c04e401b803200440114017808a03e40078049023a1e24135801913d21a3400b819a80330114007804900221384004872300361a3400c401b8b52003c024819104de03e401080cd035a00c4002868d25ea412c29580251fd20f2c8274019808a1c8c07c800900223d347a38021000a16a406680fd1e2a06b4012880f1e9201b4793400181f20002007c00f000e00160188004801f007407c8789005e006400d80f90f1203d4026800f063e001c016c0310065006600d80f90f121bb401a8053003200fc02a802d0a32145401e815b0022008201ec04501f2069c055809105fa023c0284019808a014c376801d012203e43c480df00ae006402c803c80af03e40298789006a1bb400d809100aa146428a8011008e00cc047825480a71e2407c8035003600fc02a8515064a0c9c028c007006500fe3c480f9003a00ba01ac32100990076022801b00a603e43c485b3003a044c06f806116e60134190840080370114029805d0f120e441cd80350b66044c06f8b6d16e61e543ce8b7d16f2014400d4035808a03e408e878900a601741c880570cc60ad402d839b0122102c1fc8035008e0a1201ac04501f2037c0558497023a198c3ad86a101920ad437489e900be033c01f860f18ce13cc01a405f8cc61a4a01ac0350a450176029878900ba011402f878907ce03e41bf81ab005e01862d9840880bf01143c483e706fe06ac016403582560c8c01a405d808a284a02dc0450d3a1a9c3ad405987a2042c0684057a7060dc4068405580aa2eec5dc878d1769015602a8be30f362f6a02ac78f0f2a2f62016cb7d16da1e3c5bd4005805a00a4002405380aa2e9402b8b950f1e1e543c98ba3173a2e845708519092e014a02bc055174a03e43c4804d001e0c7c190805317421e4424b8b9c80ab03e43c48001800200ba029cb5b17122e5c03f8032800303e4000877d02ce1a042c880d080a303e43468000803b011400e404fa97e03a4002803300464a0200bc071004249f45038317002d01360b283e8801f0594007404ba50a1a4c11c86fc809332c40258277012239bc024404b9c16) (ReplayFast.packedGroup 4 0x240008013000600448c2800e8003001c006800b0002187c0024013806e00540134003a546000a005c00b002634da002c0050016336a008c19100050006000800b1aa9003e01a8011001d001e00a8037050900160028015250200ca000c005004a00040168032800b0014003802a802304dc002400b802a00dc00f4005802a001c01b80050016004400c8016802b0064003801480171a3c0054013800e00c2008c5bf001500060008041005d00160008105003500060208025000e00cc00d8037001600c400280110002013a006c0370091000e0108007006e01040018151001a008c0148000801b001c0018031001600cc003801b008216dc00689490025000e7a480090016001c00c8011001600dc1428049000616fc00f954f0b4a353a001c00b000e000c347801c806f1a440054035835a006a012c0210082009200dc0210082006a019c007007100860038020801b024401b4001800200340228098805f03e40554003808a000a016c0911359009e0068045015d009607c815a803f00341f5401d808a3daa007c00f03cd006e07c80cc801f003c00cc007000b009c002400f800e002c3488001002a003c07c8027004203340ad803900160f542df80310d1e013c00b80190a0e144c1dc87b50f5a039c1428b9d1736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36713 : (runProg 6 (evenMask 217) (s36713,get4 s36713 0) p36713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h52 h70 h80 h85 h88 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,Z7282,(R u1 Z3 1)⟩,⟨Z898,Z4292,Z898,Z898⟩,⟨Z1728,Z4956,Z1728,Z1728⟩,⟨(R u52 Z2600 52),(R Z6040 u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z162 u8 8),Z3715,(R (R Z7654 u24 24) u88 88),(R Z162 u8 8)⟩,⟨Z1139,Z4462,Z1139,Z1139⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5159,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2841 120),Z6546,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z486,(R Z3986 u8 8),Z486,Z486⟩,⟨(R u27 Z1395 27),Z4616,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),Z5400,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,Z6873,Z3105,Z3105⟩⟩,⟨⟨Z678,Z4138,Z678,Z678⟩,⟨Z1533,(R Z4777 u8 8),Z1533,Z1533⟩,⟨Z2405,Z5575,Z2405,Z2405⟩,⟨Z3259,Z7044,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3508,(R (R Z7342 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z932,Z4332,Z932,Z932⟩,⟨Z1789,Z5073,Z1789,Z1789⟩,⟨(R u52 Z2661 52),Z6172,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z187,Z3757,Z7695,Z187⟩,⟨(R (R Z1198 u85 85) u88 88),Z4506,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z5191,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),Z6731,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4018 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),Z4652,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),Z5445,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3155,(R Z6914 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z707,Z4178,Z707,Z707⟩,⟨Z1549,(R Z4810 u8 8),Z1549,Z1549⟩,⟨Z2435,Z5691,Z2435,Z2435⟩,⟨(R Z3288 u56 56),(R (R Z7112 u24 24) u88 88),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,Z7397,(R u1 Z40 1)⟩,⟨(R u91 Z982 91),Z4378,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1846 108),Z5093,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2734 101),(R (R Z6353 u24 24) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3833,Z7794,(R (R Z323 u5 5) u8 8)⟩,⟨Z1330,Z4546,Z1330,Z1330⟩,⟨(R u108 Z2147 108),Z5259,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2950 57),Z6770,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4054,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1498 u85 85),Z4692,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2317 101),Z5474,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3192,(R (R (R Z6971 u24 24) u70 70) u88 88),Z3192,Z3192⟩⟩,⟨⟨Z766,Z4218,Z766,Z766⟩,⟨(R u91 Z1584 91),(R Z4865 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z5769,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3308 120),Z7172,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7552,(R u1 Z91 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4426,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z5133,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2792 120),(R (R Z6459 u24 24) u88 88),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1378 91),Z4582,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2188,Z5325,Z2188,Z2188⟩,⟨(R u121 Z2982 121),(R (R Z6827 u24 24) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z651,Z4100,Z651,Z651⟩,⟨Z1514,(R Z4748 u8 8),Z1514,Z1514⟩,⟨Z2367,Z5515,Z2367,Z2367⟩,⟨Z3208,(R Z7004 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z790 16),Z4256,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z4902 u8 8),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u52 Z2557 52),Z5841,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3359,(R (R Z7229 u24 24) u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R (R Z7308 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z908,Z4304,Z908,Z908⟩,⟨(R Z1737 u38 38),Z5005,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2639,(R (R (R Z6055 u24 24) u70 70) u88 88),Z2639,Z2639⟩⟩,⟨⟨(R Z167 u8 8),Z3722,(R (R Z7659 u24 24) u88 88),(R Z167 u8 8)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4470,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1996 101),Z5171,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,Z6688,Z2858,Z2858⟩⟩,⟨⟨Z497,(R Z3992 u8 8),Z497,Z497⟩,⟨(R u27 Z1399 27),Z4624,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),Z5405,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3116 57),(R Z6885 u70 70),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 Z682 16),Z4146,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1537,(R Z4784 u8 8),Z1537,Z1537⟩,⟨Z2414,Z5580,Z2414,Z2414⟩,⟨Z3264,Z7052,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,Z7351,(R u65 Z28 65)⟩,⟨Z936,Z4344,Z936,Z936⟩,⟨Z1801,Z5078,Z1801,Z1801⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z6188 u24 24) u88 88),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨Z192,Z3810,Z7740,Z192⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4516,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,Z5198,Z2112,Z2112⟩,⟨(R u121 Z2937 121),Z6750,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4026 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,Z4664,Z1447,Z1447⟩,⟨Z2276,Z5453,Z2276,Z2276⟩,⟨Z3166,(R Z6921 u70 70),Z3166,Z3166⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4186,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1553,(R Z4823 u8 8),Z1553,Z1553⟩,⟨(R u16 Z2451 16),Z5735,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3293,(R (R Z7117 u24 24) u88 88),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R (R Z7506 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u52 Z1005 52),Z4390,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 Z1853 108),Z5099,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,Z6365,Z2753,Z2753⟩⟩,⟨⟨Z334,Z3841,Z7846,Z334⟩,⟨Z1350,Z4554,Z1350,Z1350⟩,⟨(R u108 Z2154 108),Z5272,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2954 57),(R (R Z6794 u24 24) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4066,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1502,Z4704,Z1502,Z1502⟩,⟨Z2329,Z5481,Z2329,Z2329⟩,⟨Z3196,(R (R (R Z6977 u24 24) u70 70) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z772 u80 80),Z4226,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1591 91),(R Z4870 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),Z5774,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3319,Z7178,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R (R Z7634 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4434,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1899 101),Z5138,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,(R (R Z6472 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1382 91),Z4588,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2197 108),Z5361,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6839,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z665,Z4112,Z665,Z665⟩,⟨Z1518,(R Z4754 u8 8),Z1518,Z1518⟩,⟨(R Z2376 u102 102),Z5537,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3221,(R Z7024 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4266,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z4906,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2577,Z5854,Z2577,Z2577⟩,⟨Z3376,(R (R Z7236 u24 24) u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,Z7318,(R u1 Z16 1)⟩,⟨Z920,Z4312,Z920,Z920⟩,⟨(R Z1761 u102 102),Z5044,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2645 u116 116),(R Z6080 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z177,Z3746,(R (R Z7677 u24 24) u88 88),Z177⟩,⟨(R u21 Z1162 21),Z4480,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z2000 101),Z5176,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R (R Z6719 u24 24) u70 70) u88 88),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z506,(R Z4000 u8 8),Z506,Z506⟩,⟨(R u27 Z1403 27),Z4632,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),Z5421,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),(R Z6901 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4154,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1541,(R Z4798 u8 8),Z1541,Z1541⟩,⟨Z2424,Z5601,Z2424,Z2424⟩,⟨Z3270,(R (R Z7083 u24 24) u88 88),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7367,(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z4358,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1815,Z5083,Z1815,Z1815⟩,⟨Z2700,Z6212,Z2700,Z2700⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3816,Z7760,(R (R Z268 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4526,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2135,Z5215,Z2135,Z2135⟩,⟨(R u121 Z2941 121),Z6755,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4038 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1463,Z4672,Z1463,Z1463⟩,⟨(R u37 Z2290 37),Z5462,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3175,(R Z6929 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u16 Z728 16),Z4198,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1560 27),(R Z4846 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2464,Z5750,Z2464,Z2464⟩,⟨(R u120 Z3299 120),Z7134,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R (R Z7511 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1029,Z4402,Z1029,Z1029⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5108,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6451 u24 24) u88 88),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z350,Z3860,Z350,Z350⟩,⟨Z1354,Z4562,Z1354,Z1354⟩,⟨(R u108 Z2158 108),Z5316,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2974 121),Z6801,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,Z4082,Z621,Z621⟩,⟨Z1506,Z4724,Z1506,Z1506⟩,⟨Z2348,Z5492,Z2348,Z2348⟩,⟨Z3200,(R Z6982 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z776,Z4234,Z776,Z776⟩,⟨(R u91 Z1598 91),(R Z4882 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,Z5782,Z2537,Z2537⟩,⟨Z3331,Z7186,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R (R Z7641 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u21 Z1102 21),Z4443,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5146,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2829 u56 56),(R (R Z6485 u24 24) u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z472,Z3891,Z472,Z472⟩,⟨(R u91 Z1387 91),Z4596,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),Z5376,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6846,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z670,Z4120,Z670,Z670⟩,⟨Z1524,(R Z4759 u8 8),Z1524,Z1524⟩,⟨(R Z2381 u102 102),Z5548,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3236,(R Z7029 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4276,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4918,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2587,(R (R Z5981 u24 24) u88 88),Z2587,Z2587⟩,⟨Z3384,Z7248,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3475,(R (R Z7337 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z927,Z4324,Z927,Z927⟩,⟨Z1773,Z5066,Z1773,Z1773⟩,⟨(R u52 Z2651 52),(R (R Z6121 u24 24) u88 88),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z182,Z3752,(R (R Z7685 u24 24) u88 88),Z182⟩,⟨Z1194,Z4492,Z1194,Z1194⟩,⟨(R u104 Z2055 104),Z5182,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u57 Z2924 57),(R Z6726 u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z510,(R Z4008 u8 8),Z510,Z510⟩,⟨(R u91 Z1423 91),Z4644,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),Z5432,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),(R Z6907 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z690,Z4166,Z690,Z690⟩,⟨Z1545,(R Z4804 u8 8),Z1545,Z1545⟩,⟨Z2431,Z5656,Z2431,Z2431⟩,⟨Z3277,Z7092,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,Z7387,(R u1 Z36 1)⟩,⟨(R u91 Z973 91),Z4366,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1822,Z5089,Z1822,Z1822⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6254,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3823,Z7768,(R (R Z272 u5 5) u38 38)⟩,⟨Z1307,Z4534,Z1307,Z1307⟩,⟨(R Z2141 u44 44),Z5225,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2946,Z6762,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z570 16),(R Z4046 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1483,Z4684,Z1483,Z1483⟩,⟨(R u101 Z2310 101),Z5468,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3182,(R Z6949 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z739,Z4210,Z739,Z739⟩,⟨(R u27 Z1570 27),(R Z4857 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z5759,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨(R u120 Z3304 120),Z7144,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3633,Z7525,(R Z87 u70 70)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4414,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u37 Z1883 37),Z5116,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2780 120),(R (R Z6455 u24 24) u88 88),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1358,Z4570,Z1358,Z1358⟩,⟨Z2162,Z5320,Z2162,Z2162⟩,⟨(R u121 Z2978 121),(R (R Z6820 u24 24) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4090,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1510,Z4732,Z1510,Z1510⟩,⟨(R Z2355 u38 38),Z5498,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3204,(R Z6996 u70 70),Z3204,Z3204⟩⟩,⟨⟨(R u16 Z783 16),Z4246,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1622 16),(R Z4887 u8 8),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2552 52),Z5796,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3341,Z7209,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z139,Z3707,(R (R Z7647 u24 24) u88 88),Z139⟩,⟨Z1112,Z4450,Z1112,Z1112⟩,⟨(R u37 Z1972 37),Z5152,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2834 120),(R (R Z6491 u24 24) u88 88),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z481,(R Z3978 u8 8),Z481,Z481⟩,⟨(R u91 Z1391 91),Z4604,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),Z5381,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3090 108),Z6854,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z674 16),Z4128,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1529,(R Z4765 u8 8),Z1529,Z1529⟩,⟨Z2392,Z5566,Z2392,Z2392⟩,⟨Z3247,Z7037,Z3247,Z3247⟩⟩,⟨⟨Z883,Z4284,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4946,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2591 u116 116),Z6008,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3390,Z7262,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,Z7284,(R u1 Z5 1)⟩,⟨Z901,Z4294,Z901,Z901⟩,⟨(R Z1733 u38 38),Z4959,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2613,(R Z6048 u70 70),Z2613,Z2613⟩⟩,⟨⟨(R Z163 u8 8),Z3716,(R (R Z7655 u24 24) u88 88),(R Z163 u8 8)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4464,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5162,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2845,Z6656,Z2845,Z2845⟩⟩,⟨⟨Z488,(R Z3987 u8 8),Z488,Z488⟩,⟨(R u27 Z1396 27),Z4618,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),Z5401,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3106 57),Z6875,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z679,Z4140,Z679,Z679⟩,⟨Z1534,(R Z4781 u8 8),Z1534,Z1534⟩,⟨Z2406,Z5576,Z2406,Z2406⟩,⟨Z3260,Z7047,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3512,Z7343,(R u65 Z25 65)⟩,⟨Z933,Z4334,Z933,Z933⟩,⟨Z1791,Z5074,Z1791,Z1791⟩,⟨(R u52 Z2662 52),(R (R Z6185 u24 24) u88 88),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z189,Z3758,Z7696,Z189⟩,⟨(R Z1199 u88 88),Z4508,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2093 121),Z5192,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),(R (R Z6736 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4020 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),Z4654,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2273 108),Z5448,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3158,(R Z6915 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z716,Z4180,Z716,Z716⟩,⟨Z1550,(R Z4811 u8 8),Z1550,Z1550⟩,⟨Z2438,Z5710,Z2438,Z2438⟩,⟨(R Z3290 u56 56),(R (R Z7113 u24 24) u88 88),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R (R Z7501 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z985,Z4382,Z985,Z985⟩,⟨Z1848,Z5095,Z1848,Z1848⟩,⟨(R u101 Z2738 101),(R (R Z6354 u24 24) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3835,Z7834,(R (R Z324 u5 5) u8 8)⟩,⟨Z1331,Z4548,Z1331,Z1331⟩,⟨Z2148,Z5261,Z2148,Z2148⟩,⟨(R u57 Z2951 57),Z6773,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4058,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1499 u85 85),Z4698,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2320 101),Z5478,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3193,(R (R (R Z6972 u24 24) u70 70) u88 88),Z3193,Z3193⟩⟩,⟨⟨Z768,Z4220,Z768,Z768⟩,⟨(R u91 Z1585 91),(R Z4866 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2493 57),Z5771,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u120 Z3310 120),Z7174,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z7554,(R u1 Z92 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4428,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1896 101),Z5135,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2794 120),(R (R Z6460 u24 24) u88 88),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1379 91),Z4584,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),Z5326,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,(R (R Z6828 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨Z657,Z4102,Z657,Z657⟩,⟨Z1515,(R Z4751 u8 8),Z1515,Z1515⟩,⟨Z2368,Z5516,Z2368,Z2368⟩,⟨Z3210,(R Z7006 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R u16 Z793 16),Z4258,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1654 u88 88),(R Z4903 u8 8),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2560,Z5850,Z2560,Z2560⟩,⟨Z3372,(R (R Z7232 u24 24) u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,Z7309,(R u1 Z10 1)⟩,⟨Z911,Z4306,Z911,Z911⟩,⟨Z1752,Z5014,Z1752,Z1752⟩,⟨(R Z2641 u116 116),(R (R (R Z6056 u24 24) u70 70) u88 88),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z172,Z3742,(R (R Z7673 u24 24) u88 88),Z172⟩,⟨(R (R Z1147 u70 70) u88 88),Z4472,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z1997 101),Z5172,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2887 120),(R Z6714 u70 70),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z498,(R Z3994 u8 8),Z498,Z498⟩,⟨(R u27 Z1400 27),Z4626,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),Z5409,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z6889 u24 24) u70 70) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z683 16),Z4148,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1538,(R Z4785 u8 8),Z1538,Z1538⟩,⟨Z2415,Z5587,Z2415,Z2415⟩,⟨Z3265,(R (R Z7056 u24 24) u88 88),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,Z7356,(R u65 Z29 65)⟩,⟨(R u27 Z941 27),Z4348,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,Z5079,Z1812,Z1812⟩,⟨(R (R u52 Z2669 52) u56 56),Z6194,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨Z193,Z3811,Z7754,Z193⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4518,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,Z5212,Z2117,Z2117⟩,⟨(R u121 Z2938 121),(R (R Z6752 u24 24) u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4028 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 Z1449 21),Z4666,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z2278 37),Z5454,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3172,(R Z6922 u70 70),Z3172,Z3172⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4188,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u27 Z1554 27),(R Z4825 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2456 u40 40) u44 44),Z5736,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3294,Z7118,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3603,(R (R Z7507 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u52 Z1009 52),Z4394,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5100,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2762,Z6381,Z2762,Z2762⟩⟩,⟨⟨Z347,Z3854,Z7847,Z347⟩,⟨Z1351,Z4556,Z1351,Z1351⟩,⟨(R u108 Z2155 108),Z5276,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2955 57),Z6796,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4070,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1503,Z4706,Z1503,Z1503⟩,⟨Z2341,Z5485,Z2341,Z2341⟩,⟨Z3197,(R (R (R Z6979 u24 24) u70 70) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z773 u80 80),Z4228,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1592 91),(R Z4873 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2523 121),Z5776,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3321,Z7182,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R (R Z7637 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1095,Z4436,Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z5141,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2821,(R (R Z6473 u24 24) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨(R u91 Z1383 91),Z4590,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2198 108),Z5363,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6842,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z666,Z4114,Z666,Z666⟩,⟨Z1519,(R Z4756 u8 8),Z1519,Z1519⟩,⟨(R Z2377 u102 102),Z5544,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3232,(R Z7025 u70 70),Z3232,Z3232⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4270,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z4910,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2584,Z5862,Z2584,Z2584⟩,⟨Z3378,(R (R Z7237 u24 24) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,(R (R Z7332 u24 24) u88 88),(R u1 Z17 1)⟩,⟨Z922,Z4318,Z922,Z922⟩,⟨Z1762,Z5062,Z1762,Z1762⟩,⟨Z2646,(R Z6084 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z178,Z3747,(R (R Z7679 u24 24) u88 88),Z178⟩,⟨(R u21 Z1164 21),Z4482,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5177,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R Z6720 u70 70),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨Z507,(R Z4002 u8 8),Z507,Z507⟩,⟨(R u27 Z1404 27),Z4638,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2265 108),Z5426,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),(R Z6903 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4156,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1542,(R Z4801 u8 8),Z1542,Z1542⟩,⟨Z2427,Z5606,Z2427,Z2427⟩,⟨Z3271,Z7085,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,Z7383,(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4360,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,Z5085,Z1817,Z1817⟩,⟨(R u37 Z2703 37),Z6213,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3817,Z7761,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4528,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2138 u44 44),Z5216,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2942 121),Z6758,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4040 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1467 21),Z4674,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u37 Z2291 37),Z5465,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,(R Z6931 u70 70),Z3178,Z3178⟩⟩,⟨⟨(R u16 Z731 16),Z4202,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1564 27),(R Z4847 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z5751,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3300,Z7136,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z7512,(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),Z4404,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1879 37),Z5112,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6452 u24 24) u88 88),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z352,Z3861,Z352,Z352⟩,⟨Z1355,Z4564,Z1355,Z1355⟩,⟨(R u108 Z2159 108),Z5317,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2975 121),Z6803,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z628,Z4084,Z628,Z628⟩,⟨Z1507,Z4726,Z1507,Z1507⟩,⟨(R Z2351 u38 38),Z5493,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3201,(R Z6986 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z778 16),Z4236,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1603,(R Z4883 u8 8),Z1603,Z1603⟩,⟨Z2541,Z5786,Z2541,Z2541⟩,⟨Z3333,(R (R Z7203 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R (R Z7642 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u21 Z1103 21),Z4444,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1969 37),Z5148,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2830 u56 56),(R (R Z6486 u24 24) u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z475,Z3907,Z475,Z475⟩,⟨(R u91 Z1388 91),Z4598,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z5377,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6847,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,⟨Z1525,(R Z4761 u8 8),Z1525,Z1525⟩,⟨Z2382,Z5549,Z2382,Z2382⟩,⟨Z3237,(R Z7030 u70 70),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z859 65),Z4278,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4922,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2588 u116 116),(R (R Z5982 u24 24) u88 88),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3385,Z7251,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R (R Z7338 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z929,Z4326,Z929,Z929⟩,⟨Z1786,Z5067,Z1786,Z1786⟩,⟨(R u52 Z2655 52),(R (R Z6122 u24 24) u88 88),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z184,Z3754,(R (R Z7686 u24 24) u88 88),Z184⟩,⟨(R (R Z1195 u85 85) u88 88),Z4494,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2056 104) 120),Z5184,(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,⟨(R u57 Z2929 57),(R Z6728 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z511,(R Z4010 u8 8),Z511,Z511⟩,⟨(R u91 Z1424 91),Z4646,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2269 108),Z5437,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3144 121),(R Z6908 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z691,Z4168,Z691,Z691⟩,⟨Z1546,(R Z4805 u8 8),Z1546,Z1546⟩,⟨Z2432,Z5661,Z2432,Z2432⟩,⟨Z3280,(R (R Z7107 u24 24) u88 88),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7390,(R u1 Z37 1)⟩,⟨(R u91 Z977 91),Z4368,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1828 52),Z5090,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6270,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z300,Z3824,Z7784,Z300⟩,⟨Z1319,Z4536,Z1319,Z1319⟩,⟨(R Z2143 u44 44),Z5229,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2947 57),(R (R Z6767 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4048 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1494 u85 85),Z4686,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2311 101),Z5471,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3183,(R Z6953 u70 70),Z3183,Z3183⟩⟩,⟨⟨Z761,Z4212,Z761,Z761⟩,⟨(R u27 Z1571 27),(R Z4858 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2473 108),Z5760,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u120 Z3305 120),Z7161,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7526,Z88⟩,⟨(R (R Z1041 u88 88) u116 116),Z4416,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 Z1885 37),Z5125,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2781 120),(R (R Z6456 u24 24) u88 88),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1365 27),Z4572,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2163,Z5321,Z2163,Z2163⟩,⟨(R u121 Z2979 121),(R (R Z6823 u24 24) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4094,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1511,(R Z4736 u8 8),Z1511,Z1511⟩,⟨Z2356,Z5506,Z2356,Z2356⟩,⟨Z3205,(R Z6998 u70 70),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z784 16),Z4250,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1628 u24 24),(R Z4888 u8 8),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u52 Z2553 52),Z5797,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3351,Z7210,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3708,(R (R Z7649 u24 24) u88 88),Z141⟩,⟨Z1113,Z4452,Z1113,Z1113⟩,⟨(R u37 Z1973 37),Z5154,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2837 120),(R (R Z6492 u24 24) u88 88),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z482,(R Z3980 u8 8),Z482,Z482⟩,⟨(R u91 Z1392 91),Z4610,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2253 108),Z5383,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3094 108),Z6869,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z675 16),Z4130,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1530,(R Z4766 u8 8),Z1530,Z1530⟩,⟨Z2401,Z5567,Z2401,Z2401⟩,⟨Z3251,Z7039,Z3251,Z3251⟩⟩,⟨⟨Z885,Z4286,Z885,Z885⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4949,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z6009,Z2592,Z2592⟩,⟨Z3415,Z7278,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,Z7285,(R u1 Z6 1)⟩,⟨Z906,Z4296,Z906,Z906⟩,⟨(R Z1734 u38 38),Z4960,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2632,(R (R (R Z6053 u24 24) u70 70) u88 88),Z2632,Z2632⟩⟩,⟨⟨(R Z164 u8 8),Z3718,(R (R Z7657 u24 24) u88 88),(R Z164 u8 8)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4466,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5163,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2847,Z6678,Z2847,Z2847⟩⟩,⟨⟨Z491,(R Z3988 u8 8),Z491,Z491⟩,⟨(R u27 Z1397 27),Z4620,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),Z5402,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3110 57),Z6876,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z680,Z4142,Z680,Z680⟩,⟨Z1535,(R Z4782 u8 8),Z1535,Z1535⟩,⟨Z2407,Z5578,Z2407,Z2407⟩,⟨Z3262,Z7050,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,Z7347,(R u65 Z26 65)⟩,⟨Z934,Z4336,Z934,Z934⟩,⟨Z1799,Z5076,Z1799,Z1799⟩,⟨(R u52 Z2663 52),(R (R Z6186 u24 24) u88 88),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z190,Z3763,Z7721,Z190⟩,⟨(R Z1200 u85 85),Z4512,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2100 121),Z5193,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),Z6739,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z532 27),(R Z4022 u8 8),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1429 91),Z4656,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2274 108),Z5451,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3160,(R Z6916 u70 70),Z3160,Z3160⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4182,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1551,(R Z4812 u8 8),Z1551,Z1551⟩,⟨(R u16 Z2439 16),Z5712,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3291,(R (R Z7115 u24 24) u88 88),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R (R Z7502 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z989,Z4384,Z989,Z989⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5096,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u101 Z2740 101),Z6362,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3837,Z7835,(R Z326 u5 5)⟩,⟨Z1345,Z4550,Z1345,Z1345⟩,⟨Z2150,Z5262,Z2150,Z2150⟩,⟨(R u57 Z2952 57),Z6774,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z605,Z4060,Z605,Z605⟩,⟨Z1500,Z4700,Z1500,Z1500⟩,⟨(R u101 Z2322 101),Z5479,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3194,(R (R (R Z6973 u24 24) u70 70) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z770,Z4222,Z770,Z770⟩,⟨(R u91 Z1586 91),(R Z4867 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2499 57),Z5772,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3313,(R (R Z7176 u24 24) u88 88),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,Z7565,(R u1 Z101 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4430,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z5136,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2797,(R (R Z6469 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1380 91),Z4586,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),Z5335,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6830,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z660,Z4104,Z660,Z660⟩,⟨Z1516,(R Z4752 u8 8),Z1516,Z1516⟩,⟨Z2371,Z5532,Z2371,Z2371⟩,⟨Z3211,(R Z7008 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z796 16),Z4262,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1655 u80 80),Z4904,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2573,Z5851,Z2573,Z2573⟩,⟨Z3373,(R (R Z7233 u24 24) u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3447,Z7314,(R u1 Z11 1)⟩,⟨Z914,Z4308,Z914,Z914⟩,⟨(R Z1759 u102 102),Z5020,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2642 u116 116),(R Z6064 u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z175,Z3743,(R (R Z7675 u24 24) u88 88),Z175⟩,⟨Z1148,Z4474,Z1148,Z1148⟩,⟨(R u101 Z1998 101),Z5173,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z6715 u70 70),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z499,(R Z3996 u8 8),Z499,Z499⟩,⟨(R u27 Z1401 27),Z4628,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),Z5415,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3123 57),(R Z6891 u70 70),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z684 16),Z4150,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1539,(R Z4787 u8 8),Z1539,Z1539⟩,⟨Z2418,Z5591,Z2418,Z2418⟩,⟨Z3267,Z7058,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,Z7357,(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4350,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,Z5081,Z1813,Z1813⟩,⟨(R (R u52 Z2670 52) u56 56),Z6196,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3813,Z7756,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4520,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,Z5213,Z2122,Z2122⟩,⟨(R u121 Z2939 121),Z6753,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4030 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 Z1455 21),Z4668,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2284 37),Z5458,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3173,(R Z6926 u70 70),Z3173,Z3173⟩⟩,⟨⟨Z724,Z4190,Z724,Z724⟩,⟨(R u27 Z1558 27),(R Z4828 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2462 108),Z5737,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u120 Z3295 120),Z7128,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7509 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z1010 u24 24),Z4396,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u104 Z1857 104),Z5101,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2771,(R (R Z6449 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z348,Z3858,Z7848,Z348⟩,⟨Z1352,Z4558,Z1352,Z1352⟩,⟨(R u108 Z2156 108),Z5297,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2956 57),Z6797,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4078,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1504,Z4708,Z1504,Z1504⟩,⟨Z2342,Z5487,Z2342,Z2342⟩,⟨Z3198,(R (R (R Z6980 u24 24) u70 70) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z774 u80 80),Z4230,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1596 91),(R Z4874 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2525 121),Z5778,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3322,Z7183,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R (R Z7638 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u21 Z1100 21),Z4438,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1902 101),Z5142,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,(R (R Z6482 u24 24) u88 88),Z2824,Z2824⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨(R u91 Z1384 91),Z4592,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2201 108),Z5368,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6843,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z668,Z4116,Z668,Z668⟩,⟨Z1520,(R Z4757 u8 8),Z1520,Z1520⟩,⟨(R Z2379 u102 102),Z5545,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3233,(R Z7026 u70 70),Z3233,Z3233⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4272,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4911,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,Z5872,Z2585,Z2585⟩,⟨Z3380,Z7238,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3471,(R (R Z7333 u24 24) u88 88),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z4320,Z924,Z924⟩,⟨(R Z1763 u102 102),Z5063,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2649 52),(R Z6090 u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z179,Z3749,(R (R Z7680 u24 24) u88 88),Z179⟩,⟨(R Z1173 u24 24),Z4486,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u120 (R u104 Z2047 104) 120),Z5180,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u57 Z2915 57),(R Z6722 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z508,(R Z4004 u8 8),Z508,Z508⟩,⟨(R u91 Z1421 91),Z4640,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2266 108),Z5428,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),(R (R (R Z6905 u24 24) u70 70) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z688,Z4162,Z688,Z688⟩,⟨Z1543,(R Z4802 u8 8),Z1543,Z1543⟩,⟨Z2429,Z5616,Z2429,Z2429⟩,⟨Z3274,Z7086,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7385,(R u65 Z34 65)⟩,⟨(R u91 Z970 91),Z4362,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,Z5086,Z1818,Z1818⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6245 u24 24) u88 88),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3820,Z7766,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4530,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2139 u44 44),Z5219,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2943 121),Z6759,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z560,(R Z4042 u8 8),Z560,Z560⟩,⟨Z1470,Z4676,Z1470,Z1470⟩,⟨(R u101 Z2304 101),Z5466,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3180,(R (R (R Z6947 u24 24) u70 70) u88 88),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z733 16),Z4204,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1565 27),(R Z4852 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2467 108),Z5752,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u120 Z3301 120),Z7142,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,Z7513,(R u65 Z70 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4410,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u37 Z1880 37),Z5114,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),(R (R Z6453 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 Z386 104),Z3862,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1356,Z4566,Z1356,Z1356⟩,⟨Z2160,Z5318,Z2160,Z2160⟩,⟨(R u121 Z2976 121),(R (R Z6818 u24 24) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4086,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1508,Z4728,Z1508,Z1508⟩,⟨(R Z2353 u38 38),Z5494,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3202,(R Z6990 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z780 16),Z4242,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1606,(R Z4884 u8 8),Z1606,Z1606⟩,⟨(R u52 Z2544 52),Z5787,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3337,Z7204,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R (R Z7643 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u21 Z1104 21),Z4446,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1970 37),Z5150,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2831 u56 56),(R (R Z6489 u24 24) u88 88),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z478,(R Z3974 u8 8),Z478,Z478⟩,⟨(R u91 Z1389 91),Z4600,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),Z5379,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,Z6850,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z672 16),Z4124,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1527,(R Z4762 u8 8),Z1527,Z1527⟩,⟨Z2388,Z5550,Z2388,Z2388⟩,⟨Z3240,(R Z7034 u70 70),Z3240,Z3240⟩⟩,⟨⟨(R u65 Z866 65),Z4280,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4930,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2589 u116 116),(R (R Z5984 u24 24) u88 88),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3386,Z7254,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R (R Z7340 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z930,Z4328,Z930,Z930⟩,⟨Z1787,Z5070,Z1787,Z1787⟩,⟨(R u52 Z2656 52),(R (R Z6124 u24 24) u88 88),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z185,Z3755,(R (R Z7687 u24 24) u88 88),Z185⟩,⟨(R (R Z1196 u85 85) u88 88),Z4502,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2057 104) 120),Z5185,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u121 Z2930 121),(R Z6729 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z512,(R Z4012 u8 8),Z512,Z512⟩,⟨(R u91 Z1425 91),Z4648,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2270 108),Z5441,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3149 121),(R Z6911 u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z703,Z4170,Z703,Z703⟩,⟨Z1547,(R Z4806 u8 8),Z1547,Z1547⟩,⟨Z2433,Z5667,Z2433,Z2433⟩,⟨Z3283,(R (R Z7108 u24 24) u88 88),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z7391,(R u1 Z38 1)⟩,⟨(R u91 Z979 91),Z4372,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 Z1834 52),Z5091,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 Z2729 101),Z6273,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z317,Z3825,Z7785,Z317⟩,⟨Z1324,Z4542,Z1324,Z1324⟩,⟨(R u108 Z2144 108),Z5230,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2948 57),Z6768,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4050,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1495 u85 85),Z4688,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2313 101),Z5472,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3184,(R Z6956 u70 70),Z3184,Z3184⟩⟩,⟨⟨Z764,Z4214,Z764,Z764⟩,⟨(R u27 Z1572 27),(R Z4861 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u104 Z2475 104),Z5767,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3306,Z7170,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,Z7530,(R u1 Z89 1)⟩,⟨(R u21 Z1044 21),Z4418,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5127,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2783 120),(R (R Z6457 u24 24) u88 88),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3873,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1372 27),Z4578,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2168,Z5322,Z2168,Z2168⟩,⟨(R u121 Z2980 121),(R (R Z6824 u24 24) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z647,Z4096,Z647,Z647⟩,⟨Z1512,(R Z4741 u8 8),Z1512,Z1512⟩,⟨Z2362,Z5507,Z2362,Z2362⟩,⟨Z3206,(R Z6999 u70 70),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z787 16),Z4252,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1636,(R Z4892 u8 8),Z1636,Z1636⟩,⟨(R u52 Z2554 52),Z5805,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3352,(R (R Z7227 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z151,Z3710,(R (R Z7650 u24 24) u88 88),Z151⟩,⟨Z1114,Z4458,Z1114,Z1114⟩,⟨(R u37 Z1974 37),Z5155,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2839 120),Z6513,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z484,(R Z3982 u8 8),Z484,Z484⟩,⟨(R u91 Z1393 91),Z4612,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2254 108),Z5388,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3097 108),Z6871,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z676,Z4132,Z676,Z676⟩,⟨Z1531,(R Z4767 u8 8),Z1531,Z1531⟩,⟨Z2403,Z5572,Z2403,Z2403⟩,⟨Z3257,(R (R Z7041 u24 24) u88 88),Z3257,Z3257⟩⟩,⟨⟨Z894,Z4288,Z894,Z894⟩,⟨Z1712,Z4951,Z1712,Z1712⟩,⟨(R Z2593 u116 116),(R Z6036 u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3417,Z7280,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,Z7286,(R u1 Z7 1)⟩,⟨Z907,Z4302,Z907,Z907⟩,⟨(R Z1735 u38 38),Z5002,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2636,(R (R (R Z6054 u24 24) u70 70) u88 88),Z2636,Z2636⟩⟩,⟨⟨(R Z166 u8 8),Z3719,(R (R Z7658 u24 24) u88 88),(R Z166 u8 8)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4468,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1995 101),Z5165,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2852,Z6680,Z2852,Z2852⟩⟩,⟨⟨Z496,(R Z3990 u8 8),Z496,Z496⟩,⟨(R u27 Z1398 27),Z4622,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),Z5403,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3112 57),Z6877,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z681,Z4144,Z681,Z681⟩,⟨Z1536,(R Z4783 u8 8),Z1536,Z1536⟩,⟨Z2412,Z5579,Z2412,Z2412⟩,⟨Z3263,Z7051,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,Z7348,(R u65 Z27 65)⟩,⟨Z935,Z4342,Z935,Z935⟩,⟨Z1800,Z5077,Z1800,Z1800⟩,⟨(R u52 Z2667 52),(R (R Z6187 u24 24) u88 88),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z191,Z3799,Z7735,Z191⟩,⟨Z1254,Z4514,Z1254,Z1254⟩,⟨(R u121 Z2106 121),Z5194,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2935 121),Z6748,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4024 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),Z4662,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2275 108),Z5452,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3161,(R (R (R Z6920 u24 24) u70 70) u88 88),Z3161,Z3161⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4184,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1552,(R Z4819 u8 8),Z1552,Z1552⟩,⟨(R u16 Z2445 16),Z5716,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u120 Z3292 120),(R (R Z7116 u24 24) u88 88),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R (R Z7503 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u52 Z999 52),Z4388,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u104 Z1851 104),Z5097,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2748 u85 85),Z6364,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z331,Z3840,Z7836,Z331⟩,⟨Z1347,Z4552,Z1347,Z1347⟩,⟨Z2152,Z5270,Z2152,Z2152⟩,⟨(R u57 Z2953 57),Z6777,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4062,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1501,Z4702,Z1501,Z1501⟩,⟨Z2325,Z5480,Z2325,Z2325⟩,⟨Z3195,(R (R (R Z6976 u24 24) u70 70) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z771 u80 80),Z4224,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1590 91),(R Z4869 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),Z5773,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3317,Z7177,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R (R Z7633 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4432,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1898 101),Z5137,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2804 u102 102),(R (R Z6470 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),Z4587,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2195 u44 44),Z5353,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6833,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z663,Z4110,Z663,Z663⟩,⟨Z1517,(R Z4753 u8 8),Z1517,Z1517⟩,⟨Z2374,Z5536,Z2374,Z2374⟩,⟨Z3219,(R Z7022 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4264,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z4905,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2574,Z5852,Z2574,Z2574⟩,⟨Z3375,(R (R Z7235 u24 24) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,Z7315,(R u1 Z15 1)⟩,⟨Z918,Z4310,Z918,Z918⟩,⟨(R Z1760 u102 102),Z5039,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2644 u116 116),(R Z6078 u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z176,Z3745,(R (R Z7676 u24 24) u88 88),Z176⟩,⟨(R u21 Z1160 21),Z4476,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1999 101),Z5175,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z6717 u70 70),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z501,(R Z3998 u8 8),Z501,Z501⟩,⟨(R u27 Z1402 27),Z4630,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),Z5417,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),(R Z6895 u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4152,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1540,(R Z4793 u8 8),Z1540,Z1540⟩,⟨Z2420,Z5596,Z2420,Z2420⟩,⟨Z3268,Z7065,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7360,(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4352,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1814,Z5082,Z1814,Z1814⟩,⟨(R (R u52 Z2672 52) u56 56),Z6197,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3814,Z7757,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4522,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2134,Z5214,Z2134,Z2134⟩,⟨(R u121 Z2940 121),Z6754,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4032 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1461 21),Z4670,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2285 37),Z5459,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3174,(R Z6927 u70 70),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z726 16),Z4194,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1559 27),(R Z4842 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u104 Z2463 104),Z5738,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u120 Z3298 120),Z7132,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R Z7510 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1018,Z4400,Z1018,Z1018⟩,⟨(R u108 Z1859 108),Z5105,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6450 u24 24) u88 88),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z349,Z3859,Z349,Z349⟩,⟨Z1353,Z4560,Z1353,Z1353⟩,⟨(R u108 Z2157 108),Z5315,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2973 121),Z6800,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,⟨Z1505,Z4722,Z1505,Z1505⟩,⟨Z2345,Z5488,Z2345,Z2345⟩,⟨Z3199,(R (R (R Z6981 u24 24) u70 70) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z775 u80 80),Z4232,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1597 91),(R Z4876 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),Z5780,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3326,Z7185,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3663,(R (R Z7640 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R u21 Z1101 21),Z4442,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1903 101),Z5145,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2827 u56 56),(R (R Z6484 u24 24) u88 88),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨(R u91 Z1385 91),Z4594,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2203 108),Z5375,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6845,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z669,Z4118,Z669,Z669⟩,⟨Z1523,(R Z4758 u8 8),Z1523,Z1523⟩,⟨(R Z2380 u102 102),Z5546,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3234,(R Z7028 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z830,Z4274,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4914,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2586,(R (R Z5906 u24 24) u88 88),Z2586,Z2586⟩,⟨Z3382,Z7242,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R (R Z7334 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z926,Z4322,Z926,Z926⟩,⟨Z1765,Z5065,Z1765,Z1765⟩,⟨(R u52 Z2650 52),(R Z6092 u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z181,Z3750,(R (R Z7681 u24 24) u88 88),Z181⟩,⟨Z1193,Z4488,Z1193,Z1193⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5181,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 Z2917 57),(R Z6725 u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z509,(R Z4006 u8 8),Z509,Z509⟩,⟨(R u91 Z1422 91),Z4642,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),Z5431,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3142 121),(R Z6906 u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z689,Z4164,Z689,Z689⟩,⟨Z1544,(R Z4803 u8 8),Z1544,Z1544⟩,⟨Z2430,Z5636,Z2430,Z2430⟩,⟨Z3276,Z7089,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z7386,Z35⟩,⟨(R u91 Z971 91),Z4364,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1821 52),Z5087,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 Z2712 37),(R (R Z6246 u24 24) u88 88),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3822,Z7767,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4532,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2140 u44 44),Z5221,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2945 121),Z6761,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,(R Z4044 u8 8),Z565,Z565⟩,⟨Z1476,Z4682,Z1476,Z1476⟩,⟨(R u101 Z2307 101),Z5467,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,(R Z6948 u70 70),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z734 16),Z4206,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1566 27),(R Z4856 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 Z2469 104),Z5754,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3303,Z7143,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z7520,(R u65 Z71 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4412,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u37 Z1882 37),Z5115,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6454 u24 24) u88 88),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3864,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1357,Z4568,Z1357,Z1357⟩,⟨Z2161,Z5319,Z2161,Z2161⟩,⟨(R u121 Z2977 121),(R (R Z6819 u24 24) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4088,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1509,Z4730,Z1509,Z1509⟩,⟨(R Z2354 u38 38),Z5496,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3203,(R Z6995 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z781 16),Z4244,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1616 16),(R Z4886 u8 8),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2548,Z5788,Z2548,Z2548⟩,⟨Z3339,Z7205,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R (R Z7646 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u21 Z1105 21),Z4448,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1971 37),Z5151,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2833 120),(R (R Z6490 u24 24) u88 88),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z480,(R Z3976 u8 8),Z480,Z480⟩,⟨(R u91 Z1390 91),Z4602,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),Z5380,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3075 u44 44),Z6851,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z673 16),Z4126,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1528,(R Z4763 u8 8),Z1528,Z1528⟩,⟨Z2389,Z5552,Z2389,Z2389⟩,⟨Z3245,(R Z7035 u70 70),Z3245,Z3245⟩⟩,⟨⟨(R Z878 u85 85),Z4282,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4937,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2590 u116 116),Z5993,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3388,Z7255,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7341 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z931,Z4330,Z931,Z931⟩,⟨Z1788,Z5072,Z1788,Z1788⟩,⟨(R u52 Z2657 52),Z6160,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z186,Z3756,Z7691,Z186⟩,⟨(R (R Z1197 u85 85) u88 88),Z4504,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u104 (R Z2059 u102 102) 104),Z5190,(R u104 (R Z2059 u102 102) 104),(R u104 (R Z2059 u102 102) 104)⟩,⟨(R u121 Z2931 121),(R Z6730 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4016 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1426 91),Z4650,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2271 108),Z5443,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3150 121),(R Z6912 u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z704,Z4172,Z704,Z704⟩,⟨Z1548,(R Z4807 u8 8),Z1548,Z1548⟩,⟨Z2434,Z5671,Z2434,Z2434⟩,⟨(R Z3285 u56 56),(R (R Z7109 u24 24) u88 88),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7395,(R u1 Z39 1)⟩,⟨(R u91 Z980 91),Z4374,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1845 104),Z5092,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u101 Z2732 101),Z6276,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3830,Z7789,(R (R Z322 u5 5) u8 8)⟩,⟨Z1329,Z4544,Z1329,Z1329⟩,⟨(R u108 Z2145 108),Z5258,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2949 57),Z6769,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4052,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,Z4690,Z1496,Z1496⟩,⟨(R u101 Z2316 101),Z5473,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3187,(R Z6957 u70 70),Z3187,Z3187⟩⟩,⟨⟨Z765,Z4216,Z765,Z765⟩,⟨(R u91 Z1580 91),(R Z4863 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z5768,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨(R u120 Z3307 120),Z7171,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,Z7534,(R u1 Z90 1)⟩,⟨(R u21 Z1053 21),Z4424,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1894 101),Z5131,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2790 120),(R (R Z6458 u24 24) u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3874,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1377 27),Z4580,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,Z5324,Z2170,Z2170⟩,⟨(R u121 Z2981 121),(R (R Z6826 u24 24) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z648,Z4098,Z648,Z648⟩,⟨Z1513,(R Z4744 u8 8),Z1513,Z1513⟩,⟨Z2365,Z5511,Z2365,Z2365⟩,⟨Z3207,(R Z7003 u70 70),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z789 16),Z4254,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1645,(R Z4901 u8 8),Z1645,Z1645⟩,⟨(R u52 Z2555 52),Z5814,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3353,(R (R Z7228 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,Z3713,(R (R Z7651 u24 24) u88 88),Z161⟩,⟨Z1115,Z4460,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5156,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 Z2840 120),Z6516,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z485,(R Z3984 u8 8),Z485,Z485⟩,⟨Z1394,Z4614,Z1394,Z1394⟩,⟨(R u108 Z2255 108),Z5397,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3100 u116 116),Z6872,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z677,Z4134,Z677,Z677⟩,⟨Z1532,(R Z4776 u8 8),Z1532,Z1532⟩,⟨Z2404,Z5574,Z2404,Z2404⟩,⟨Z3258,Z7042,Z3258,Z3258⟩⟩,⟨⟨Z896,Z4290,Z896,Z896⟩,⟨Z1726,Z4955,Z1726,Z1726⟩,⟨Z2594,(R Z6038 u70 70),Z2594,Z2594⟩,⟨Z3432,Z7281,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36713 ok36713)
