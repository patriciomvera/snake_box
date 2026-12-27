import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s29792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 117659824472116) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602263833815416992) (lf 8191201122429109239820) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1974385)) (node (node (lf 927828394321764486) (lf 783712106733486108) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686285) (lf 9372081032898448162936) (lf 11879686285) (lf 11879686285)) (node (lf 132505178595473) (lf 6936714446720102334490) (lf 132505178595473) (lf 132505178595473)) (lf 8389615707)) (node (node (lf 85232590957989897410068490) (lf 1144050654458658936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515699) (lf 1112497969947000858) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 9445579732637779984420) (lf 16846119067) (lf 16846119067)) (lf 116061638510497148122693696)) (node (node (lf 122606352326799) (lf 7084333443002902364200) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899516968988) (lf 936857579513495603) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 141302345490593) (lf 3178801))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 131954281152576) (lf 6912548903) (lf 6912548903)) (node (lf 126458200178887) (lf 7674539167076483022862) (lf 126458200178887) (lf 126458200178887)) (lf 811091)) (node (node (lf 14026940557) (lf 963864887921655852) (lf 14026940557) (lf 14026940557)) (node (lf 97318524477583) (lf 806241099718197260) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 7674737332057157451802) (lf 1744981) (lf 1744981)) (lf 8658067549)) (node (node (lf 4093878299) (lf 117657945423896) (lf 4093878299) (lf 4093878299)) (node (lf 8120639541) (lf 936836688792412192) (lf 8120639541) (lf 8120639541)) (node (lf 8265136760400524181660) (lf 9445624775231123537968) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9482761497348356702400)) (node (node (lf 35736342749209) (lf 6862999537914772619308) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808193998979228) (lf 1112511167710609488) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1876069) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222821) (lf 9372081002112122585152) (lf 101716705222821) (lf 101716705222821)) (node (lf 1712333) (lf 8117306060842591354894) (lf 1712333) (lf 1712333)) (lf 9224480056518695862450)) (node (node (lf 3557007385) (lf 1008905282241953844) (lf 3557007385) (lf 3557007385)) (node (lf 106114751783057) (lf 999876089398845452) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553853078) (lf 9445471644047699640352) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1139548161054572732)) (node (node (lf 103914654638235) (lf 9297969746852769595420) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124558541550665754) (lf 1112503468176310308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 9445732868219250393148) (lf 140202833862815) (lf 140202833862815)) (lf 3260687)) (node (node (lf 106113677910161) (lf 139649520484396) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325087) (lf 6051225687487578062860) (lf 12819325087) (lf 12819325087)) (lf 1108012517094375590) (lf 3227975))) (node (node (node (lf 9887652997285959254020) (lf 1080958476085461003) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128655344124076) (lf 139654620758136) (lf 128655344124076) (lf 128655344124076)) (node (lf 647183) (lf 8191246159524894654478) (lf 647183) (lf 647183)) (lf 16443416757)) (node (node (lf 14429642899) (lf 14362476630) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 936826793187762190) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 8117504229121800667168) (lf 6241869907) (lf 6241869907)) (lf 70927023841345)) (node (node (lf 34636831121435) (lf 9372062967922403770396) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311931) (lf 999897535378866224) (lf 68723839311931) (lf 68723839311931)) (lf 53332689952801) (lf 3408159)) (node (node (lf 8265006124671490523280) (lf 9298023799943902789678) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691421873) (lf 6493992581253686394892) (lf 106115691421873) (lf 106115691421873)) (lf 8389533741) (lf 3162451)))) (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 88255274414894044026257412) (lf 8265105214304626065460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369674957) (lf 8191246158425383026700) (lf 15369674957) (lf 15369674957)) (lf 8657969233)) (node (node (lf 9731956877) (lf 10470162460) (lf 9731956877) (lf 9731956877)) (node (lf 103915728511141) (lf 1112467182681440268) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 8191093043734633545754) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114833147)) (node (node (lf 102815008776339) (lf 85772107743256) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564851) (lf 990890334647713818) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 8117504231320823922724) (lf 68725987057749) (lf 68725987057749)) (lf 141304358969569)) (node (node (lf 122606218076303) (lf 7084360464600666636328) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399599773) (lf 990900775847247923) (lf 103916399599773) (lf 103916399599773)) (lf 141302345375905) (lf 3309873))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 9371909865326282195008) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575865442438) (lf 6051252710184853962766) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2056437)) (node (node (lf 11879587985) (lf 1135001673762045996) (lf 11879587985) (lf 11879587985)) (node (lf 855780697969049742) (lf 891789696731340812) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134155184283858) (lf 8117504225823265783834) (lf 134155184283858) (lf 134155184283858)) (lf 8389369917)) (node (node (lf 51131384569883) (lf 139648178307096) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639529) (lf 990879885126164512) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034775) (lf 8191345257408394657840) (lf 53332690034775) (lf 53332690034775)) (lf 3416479)) (node (node (lf 53330676293657) (lf 8264952087519248678956) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 1153057308252569680) (lf 4362592287) (lf 4362592287)) (lf 1876195) (lf 3244349))) (node (node (node (lf 92369178460294) (lf 3539325) (lf 92369178460294) (lf 92369178460294)) (node (lf 1384613) (lf 131955757547606) (lf 1384613) (lf 1384613)) (node (lf 1679501) (lf 7305703364793423233038) (lf 1679501) (lf 1679501)) (lf 8389566565)) (node (node (lf 10182981059645553180690) (lf 1144013271063314484) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 132503030833297) (lf 1153057303689166860) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967255) (lf 8117360113933724549152) (lf 8120967255) (lf 8120967255)) (lf 115457138711704186634616894)) (node (node (lf 121508719730843) (lf 123155772080156) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001528627387) (lf 1153019921904435236) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161129118) (lf 8191345269503022563398) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195157)) (node (node (lf 123705863938201) (lf 9298276000423524368428) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 7674539165976971395084) (lf 17114325151) (lf 17114325151)) (lf 16175128745) (lf 3162443))) (node (node (node (lf 112161729937549) (lf 15033171979) (lf 112161729937549) (lf 112161729937549)) (node (lf 33538393350181) (lf 9298167937122211463254) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972615) (lf 9445669792535699652622) (lf 14966972615) (lf 14966972615)) (lf 974935)) (node (node (lf 1253401) (lf 16644178040) (lf 1253401) (lf 1253401)) (node (lf 4094074917) (lf 990890333842407438) (lf 4094074917) (lf 4094074917)) (node (lf 6376087579) (lf 9445723845626832846880) (lf 6376087579) (lf 6376087579)) (lf 70927023743073)) (node (node (lf 52229017165839) (lf 7896017198347805163550) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860061) (lf 891816085010481203) (lf 68723570860061) (lf 68723570860061)) (lf 70925010313297) (lf 3211553)) (node (node (lf 15235063971) (lf 139649654702126) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 8117306059743079727116) (lf 106115557105825) (lf 106115557105825)) (lf 200118633267244) (lf 3178841)))) (node (node (node (node (lf 548871) (lf 3195245) (lf 548871) (lf 548871)) (node (lf 125906229469349) (lf 8265006138411358617658) (lf 125906229469349) (lf 125906229469349)) (node (lf 1867988) (lf 9445669791436188024844) (lf 1867988) (lf 1867988)) (lf 8657969201)) (node (node (lf 10805715087) (lf 837756401773658142) (lf 10805715087) (lf 10805715087)) (node (lf 846773498580074636) (lf 720652909616037900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1080987069898653840) (lf 8117360110635189665818) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114816747)) (node (node (lf 981886983818403986) (lf 6641602569237720039448) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564823) (lf 738678303241830432) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 7305757426680649449520) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141303956250849)) (node (node (lf 8191075032088930599054) (lf 9297996775047603634216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971885) (lf 1112511167039520838) (lf 139100905971885) (lf 139100905971885)) (lf 9445746397716005126304) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 1333091880732508196) (lf 9371954901322555981888) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1486237360290545674) (lf 7674566188674247294990) (lf 1486237360290545674) (lf 1486237360290545674)) (lf 2056439)) (node (node (lf 7674638256168252850316) (lf 11678122030) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35737416622121) (lf 936825693676134412) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839052823) (lf 9445723842328297963546) (lf 5839052823) (lf 5839052823)) (lf 139105067049149)) (node (node (lf 33537319477261) (lf 8264852999531353325596) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 999887086193197088) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186958) (lf 8117459208518689669180) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195149)) (node (node (lf 10625756967207516209176) (lf 8265006130714777223212) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228243487) (lf 6493893502061884063756) (lf 4228243487) (lf 4228243487)) (lf 1876133) (lf 3350935))) (node (node (node (lf 11275534480) (lf 3441023) (lf 11275534480) (lf 11275534480)) (node (lf 1515689) (lf 136354475212896) (lf 1515689) (lf 1515689)) (node (lf 6376005711) (lf 9445525677347623534606) (lf 6376005711) (lf 6376005711)) (lf 16712114405)) (node (node (lf 2080579607) (lf 1080966174814896186) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 1112477078420455438) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510256153) (lf 7674692299359418548256) (lf 6510256153) (lf 6510256153)) (lf 1153061709118619838)) (node (node (lf 121508719730829) (lf 8265105201110486532124) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325083) (lf 1112492473865175088) (lf 12819325083) (lf 12819325083)) (node (lf 6510338141) (lf 9445723872015111913552) (lf 6510338141) (lf 6510338141)) (lf 3326229)) (node (node (lf 106113677861009) (lf 7084360467899201519662) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862567473) (lf 6051252709085342334988) (lf 70922862567473) (lf 70922862567473)) (lf 16711983273) (lf 3293515))) (node (node (node (lf 43433863667727) (lf 1080987063388209163) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094042157) (lf 9372026971011221946454) (lf 4094042157) (lf 4094042157)) (node (lf 1712209) (lf 6051252716781923729434) (lf 1712209) (lf 1712209)) (lf 2023639)) (node (node (lf 10805780631) (lf 1080981567977685078) (lf 10805780631) (lf 10805780631)) (node (lf 846777897163571364) (lf 1153019920428040206) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967087323) (lf 7674638258362913259556) (lf 14967087323) (lf 14967087323)) (lf 70926889590881)) (node (node (lf 86441664369572614550798358) (lf 131951999451166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221912093) (lf 936852088599216188) (lf 35738221912093) (lf 35738221912093)) (lf 6510223393) (lf 3178789)) (node (node (lf 29139809902627) (lf 9298194936729743179822) (lf 29139809902627) (lf 29139809902627)) (node (lf 141300197695665) (lf 7305703363693911605260) (lf 141300197695665) (lf 141300197695665)) (lf 8523751527) (lf 3178845)))) (node (node (node (node (lf 548899) (lf 3342701) (lf 548899) (lf 548899)) (node (lf 1026919682362613922) (lf 8855446063959214129210) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12027664488512300269574) (lf 5903651735997144842254) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 17248952497)) (node (node (lf 114909770817679) (lf 783718703803252776) (lf 114909770817679) (lf 114909770817679)) (node (lf 4228243471) (lf 738667308125552652) (lf 4228243471) (lf 4228243471)) (node (lf 14430150867) (lf 7674692296060883664922) (lf 14430150867) (lf 14430150867)) (lf 9372081034554964132026)) (node (node (lf 18143888236557) (lf 7084387477402337886232) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515577) (lf 846764694902824992) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 9445579739234849751088) (lf 123709890928797) (lf 123709890928797)) (lf 9482770506747171700928)) (node (node (lf 8191210140077751713934) (lf 123156577386536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 1112510068198965328) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15504023779) (lf 3424567))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 9298239982621621616704) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794255) (lf 6493992582353198022670) (lf 1794255) (lf 1794255)) (lf 2056371)) (node (node (lf 679955) (lf 837768496401563700) (lf 679955) (lf 679955)) (node (lf 11216124835161333678124) (lf 990868890009886732) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122609976533143) (lf 7305649331493499338784) (lf 122609976533143) (lf 122609976533143)) (lf 139104664395965)) (node (node (lf 6241361933) (lf 9297933718055750565916) (lf 6241361933) (lf 6241361933)) (node (lf 16711622809) (lf 891802890870874148) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 8191291220809935880252) (lf 140202833862875) (lf 140202833862875)) (lf 3326221)) (node (node (lf 123705863954589) (lf 117659287601196) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575599) (lf 8117206980551277395980) (lf 12953575599) (lf 12953575599)) (lf 6912794663) (lf 3522881))) (node (node (node (lf 1155085) (lf 105562780491840) (lf 1155085) (lf 1155085)) (node (lf 12550774947) (lf 139653412798566) (lf 12550774947) (lf 12550774947)) (node (lf 647239) (lf 8191201123528620867598) (lf 647239) (lf 647239)) (lf 16980549845)) (node (node (lf 10671562903) (lf 1080969473349779520) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 1112485874513608718) (lf 417827) (lf 417827)) (node (lf 1549304248285167640) (lf 7674737335355692335136) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 2105473)) (node (node (lf 990895282651873420) (lf 9150593952646429409308) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 936847140595564592) (lf 1548349) (lf 1548349)) (lf 6510338129) (lf 3277083)) (node (node (lf 7084274890716363292816) (lf 7084387489496965791790) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96718788228421268288241696) (lf 7674566187574735667212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136355549855912) (lf 3244369))) (node (node (node (lf 81605370723245044522893318) (lf 810731505474502680) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3020201997) (lf 9372063005305799114848) (lf 3020201997) (lf 3020201997)) (node (lf 1513271053890756686) (lf 7674566195271317061658) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17249018041)) (node (node (lf 32437673631771) (lf 1135030261064368224) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098981675319574692) (lf 1112485875318915098) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967070931) (lf 7305757420083579682852) (lf 14967070931) (lf 14967070931)) (lf 70926621089889)) (node (node (lf 88521357615247) (lf 8855401012569777553438) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 1112511166368432188) (lf 68723570810909) (lf 68723570810909)) (lf 141302345490653) (lf 3375401)) (node (node (lf 29140078370853) (lf 8265006135112823734324) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545776) (lf 9445525676248111906828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1648386740367179854) (lf 3293533))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 123157382692916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 9445579719443640451084) (lf 581699) (lf 581699)) (lf 1056881)) (node (node (lf 927837190414786694) (lf 810733704497758236) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12684992677) (lf 135800692301860) (lf 12684992677) (lf 12684992677)) (node (lf 132505178579089) (lf 7305649328194964455450) (lf 132505178579089) (lf 132505178579089)) (lf 8389615675)) (node (node (lf 87421711769747) (lf 1144052853481914492) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 936847139119169562) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 7674737337554715590692) (lf 1810525) (lf 1810525)) (lf 141304359002353)) (node (node (lf 122608365609119) (lf 9150368779262130241576) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 936857586157355078) (lf 103916399665325) (lf 103916399665325)) (lf 141302345474257) (lf 3211569))) (node (node (node (lf 10872832134) (lf 3342703) (lf 10872832134) (lf 10872832134)) (node (lf 6912598055) (lf 136352327729216) (lf 6912598055) (lf 6912598055)) (node (lf 117661570228358) (lf 8117261024846317568014) (lf 117661570228358) (lf 117661570228358)) (lf 811059)) (node (node (lf 97317584773261) (lf 1008900884195442732) (lf 97317584773261) (lf 97317584773261)) (node (lf 105015240155279) (lf 1112485874379390988) (lf 105015240155279) (lf 105015240155279)) (node (lf 761941) (lf 8117459189826991996954) (lf 761941) (lf 761941)) (lf 8658067517)) (node (node (lf 6241361947) (lf 123155503644696) (lf 6241361947) (lf 6241361947)) (node (lf 4362543145) (lf 936847139521822752) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811278492) (lf 8117504237917893689392) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3162371)) (node (node (lf 53330676293663) (lf 7084360466799689891884) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 1153035862406725683) (lf 1564735) (lf 1564735)) (lf 6778806309) (lf 3506491))) (node (node (node (lf 10268844167) (lf 3375485) (lf 10268844167) (lf 10268844167)) (node (lf 11879653541) (lf 131955623329876) (lf 11879653541) (lf 11879653541)) (node (lf 14832771277) (lf 8191093037137563779086) (lf 14832771277) (lf 14832771277)) (lf 8389599349)) (node (node (lf 5704687641) (lf 1080962876280012852) (lf 5704687641) (lf 5704687641)) (node (lf 132504104607919) (lf 999897532962947084) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 6936768493214165762080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609204125884)) (node (node (lf 121506840682651) (lf 8264979100320919928860) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751532957909018) (lf 990882084149420068) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194702) (lf 8117504250012521594950) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293455)) (node (node (lf 123705863954577) (lf 8265105209906579554348) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325179) (lf 6493947545257412608012) (lf 17114325179) (lf 17114325179)) (lf 16175128805) (lf 3260743))) (node (node (node (lf 95118293082253) (lf 1080958476085649452) (lf 95118293082253) (lf 95118293082253)) (node (lf 128655344107682) (lf 139654889193596) (lf 128655344107682) (lf 128655344107682)) (node (lf 14027448519) (lf 9445624756539425865742) (lf 14027448519) (lf 14027448519)) (lf 991351)) (node (node (lf 10671546503) (lf 15033565280) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 936847138313863182) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 8191291205416773091360) (lf 8255152219) (lf 8255152219)) (lf 70927023808625)) (node (node (lf 52229017165851) (lf 94568603549726) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504365) (lf 1112511165563125808) (lf 33539064504365) (lf 33539064504365)) (lf 6510321745) (lf 3440927)) (node (node (lf 1335331) (lf 117659421818926) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 6936714439023520940044) (lf 106115691323553) (lf 106115691323553)) (lf 8389435437) (lf 3227987)))) (node (node (node (node (lf 90119) (lf 3424615) (lf 90119) (lf 90119)) (node (lf 88255274414894044227608580) (lf 8855401024664405458996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15302557900) (lf 9445624755439914237964) (lf 15302557900) (lf 15302557900)) (lf 8657969201)) (node (node (lf 88520417992845) (lf 963856091828633628) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318390243469) (lf 693631311851765772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360118928) (lf 6936768489915630878746) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16980599019)) (node (node (lf 837756402579759250) (lf 7895909108658213191704) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466535) (lf 1112510064575086618) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 8191291207615796346916) (lf 68725987057693) (lf 68725987057693)) (lf 141304358904033)) (node (node (lf 122606218043535) (lf 98967321215016) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 990900777659367494) (lf 139100906021037) (lf 139100906021037)) (lf 1153045214564942032) (lf 3326257))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 8855446067257749012544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 6493974567954688507918) (lf 745551) (lf 745551)) (lf 2007267)) (node (node (lf 14027071633) (lf 810743600102408238) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 891811141905858572) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 8191291202118238208026) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700)) (node (node (lf 2214830093) (lf 8265105198911463276568) (lf 2214830093) (lf 2214830093)) (node (lf 12953526453) (lf 990890335050367008) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 9445723854422925869104) (lf 53332690001951) (lf 53332690001951)) (lf 3547567)) (node (node (lf 10625612834976808796184) (lf 9297969755648862617644) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 5682236762817187397644) (lf 8523358271) (lf 8523358271)) (lf 15369789605) (lf 3277117))) (node (node (node (lf 10201727110) (lf 3359103) (lf 10201727110) (lf 10201727110)) (node (lf 12416589993) (lf 136353804124246) (lf 12416589993) (lf 12416589993)) (node (lf 14832738445) (lf 7674638246268285353998) (lf 14832738445) (lf 14832738445)) (lf 8389566517)) (node (node (lf 10182981059645284696068) (lf 864793392700719162) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 7084346957107568115856) (lf 806229005224329230) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510272537) (lf 8191147090228696973344) (lf 6510272537) (lf 6510272537)) (lf 141304358985951)) (node (node (lf 103914654638221) (lf 131951865233436) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107355) (lf 846773490995847216) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918370892693662) (lf 9445723866517553774662) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227925)) (node (node (lf 106113677893777) (lf 9372062976718496792620) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 8117261023746805940236) (lf 1581121) (lf 1581121)) (lf 16711999657) (lf 3195211))) (node (node (node (lf 918828892453732493) (lf 16107044875) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055082509) (lf 9371954913417183887446) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893165199) (lf 8191345238716696985614) (lf 13893165199) (lf 13893165199)) (lf 2040055)) (node (node (lf 204823) (lf 16912613500) (lf 204823) (lf 204823)) (node (lf 93091568025198314593337380) (lf 1112510063769780238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586587) (lf 9445732852826087604256) (lf 6107586587) (lf 6107586587)) (lf 70927023743041)) (node (node (lf 17044242358287) (lf 8855301933377975222302) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977645) (lf 891816092325429308) (lf 35738221977645) (lf 35738221977645)) (lf 53332555735073) (lf 3244321)) (node (node (lf 1368227) (lf 8265105211006091182126) (lf 1368227) (lf 1368227)) (node (lf 141300197728433) (lf 8191093036038052151308) (lf 141300197728433) (lf 141300197728433)) (lf 200119438671916) (lf 3227993)))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 9150449853951027707962) (lf 125906229502117) (lf 125906229502117)) (node (lf 15302557900) (lf 8191345237617185357836) (lf 15302557900) (lf 15302557900)) (lf 7583965233)) (node (node (lf 11879456911) (lf 10604380190) (lf 11879456911) (lf 11879456911)) (node (lf 1433647) (lf 806232303625043980) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 8191147086930162090010) (lf 6107619411) (lf 6107619411)) (lf 17114816731)) (node (node (lf 981886983952621714) (lf 7084360455804573614104) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023615) (lf 806234503990509600) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 7674692308155511570480) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141303956119745)) (node (node (lf 8191210140627843104918) (lf 9150449844055423057960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971869) (lf 990906273405468723) (lf 139100905971869) (lf 139100905971869)) (lf 1153045214564843680) (lf 3473717))) (node (node (node (lf 1171591) (lf 3375481) (lf 1171591) (lf 1171591)) (node (lf 1333096278779019300) (lf 9298194946625347829824) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1695949) (lf 8117288046444081840142) (lf 1695949) (lf 1695949)) (lf 2023651)) (node (node (lf 1204243) (lf 963865987433283630) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 936847138179645452) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 9445732849527552720922) (lf 52232641470535) (lf 52232641470535)) (lf 141304224719069)) (node (node (lf 51129505521677) (lf 6641602571436743295004) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 806241101328810020) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 8191246184813662093372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244301)) (node (node (lf 88521357631641) (lf 9150449846254446313516) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 6936615359831718608908) (lf 8523341871) (lf 8523341871)) (lf 16443547813) (lf 3375425))) (node (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 11745468579) (lf 138553498501216) (lf 11745468579) (lf 11745468579)) (node (lf 663631) (lf 7305757407988951777294) (lf 663631) (lf 663631)) (lf 16712114389)) (node (node (lf 5838659603) (lf 1135009370343440442) (lf 5838659603) (lf 5838659603)) (node (lf 1466419) (lf 738668407637180430) (lf 1466419) (lf 1466419)) (node (lf 8120967193) (lf 8117414157129253093408) (lf 8120967193) (lf 8120967193)) (lf 9445881521099733975230)) (node (node (lf 846764701413228684) (lf 8855401011470265925660) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16845889723) (lf 891811144321777712) (lf 16845889723) (lf 16845889723)) (node (lf 53332690051153) (lf 9445732879214366670928) (lf 53332690051153) (lf 53332690051153)) (lf 3162395)) (node (node (lf 123705863905425) (lf 98967723868206) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862567457) (lf 6493974566855176880140) (lf 70922862567457) (lf 70922862567457)) (lf 136355549855972) (lf 3342667))) (node (node (node (lf 9961593097067773902854) (lf 1080987063388209219) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3288702989) (lf 9150666047623862812768) (lf 3288702989) (lf 3288702989)) (node (lf 1513271053890756686) (lf 6493974574551758274586) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2039929)) (node (node (lf 12416458905) (lf 1135024763506229334) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 1112477079225761818) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 8117360116132747804708) (lf 14832853203) (lf 14832853203)) (lf 70926889590849)) (node (node (lf 86441664369572614550765582) (lf 139648580960286) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311917) (lf 936852084572684348) (lf 68723839311917) (lf 68723839311917)) (lf 8657838113) (lf 3195173)) (node (node (lf 55528088969251) (lf 9298276001523035996206) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197695649) (lf 7674638245168773726220) (lf 141300197695649) (lf 141300197695649)) (lf 7584145455) (lf 3195229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 9298167921729048674362) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736546106338197510) (lf 6051225688587089690638) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16174948529)) (node (node (lf 114910844559503) (lf 11275468840) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702695) (lf 806234502648332300) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 8117414153830718210074) (lf 14698586323) (lf 14698586323)) (lf 2072701)) (node (node (lf 33537319477275) (lf 9298023787849274884120) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543157) (lf 1112492472791433248) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 7674737344151785357360) (lf 139103322218653) (lf 139103322218653)) (lf 9482770506747171569856)) (node (node (lf 1318945) (lf 131952670539816) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 999913472794427443) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15772459235) (lf 3473719))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 11342766245) (lf 9372026958916594040896) (lf 11342766245) (lf 11342766245)) (node (lf 1925327) (lf 6936714440123032567822) (lf 1925327) (lf 1925327)) (lf 1859795)) (node (node (lf 10403111059) (lf 864790094165835828) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661736) (lf 990890333708189708) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1108007568553951430) (lf 7674584212968361459744) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153060609606975708)) (node (node (lf 6241624093) (lf 7084360458003596869660) (lf 6241624093) (lf 6241624093)) (node (lf 1531963) (lf 891802894159364132) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 9445669817824467091516) (lf 140202833862871) (lf 140202833862871)) (lf 3162383)) (node (node (lf 88521357598865) (lf 123156845821996) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575583) (lf 8190993956846249820172) (lf 12953575583) (lf 12953575583)) (lf 13208400238163494748198) (lf 3547567))) (node (node (node (lf 1206980094170578948) (lf 1179659) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15772115117) (lf 136355548954736) (lf 15772115117) (lf 15772115117)) (node (lf 5302181903) (lf 9445579720543152078862) (lf 5302181903) (lf 5302181903)) (lf 16980549813)) (node (node (lf 10268893319) (lf 1116998270368809024) (lf 10268893319) (lf 10268893319)) (node (lf 417811) (lf 846775145766289422) (lf 417811) (lf 417811)) (node (lf 1549304248956256280) (lf 8117459193125526880288) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 70927023841401)) (node (node (lf 990895282853224588) (lf 9298167905236374257692) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222026805) (lf 936845487502917680) (lf 35738222026805) (lf 35738222026805)) (lf 8657838175) (lf 3293467)) (node (node (lf 8265006124671624773784) (lf 9150422825756193669166) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288176160) (lf 8117288045344570212364) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 136355549839528) (lf 3260753))) (node (node (node (lf 96217938927759) (lf 864774701003046936) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009357) (lf 9298276037806919712880) (lf 4094009357) (lf 4094009357)) (node (lf 1513271053890756686) (lf 8117288053041151606810) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1153058410315284664)) (node (node (lf 85231410240267290920763402) (lf 1144037460319125600) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516153) (lf 846775146571595802) (lf 516153) (lf 516153)) (node (lf 16846151899) (lf 7674692301558441803812) (lf 16846151899) (lf 16846151899)) (lf 70926621089857)) (node (node (lf 105014166282395) (lf 9371909846634584522782) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 1153024867290284083) (lf 68723570745373) (lf 68723570745373)) (lf 123710025212065) (lf 3424553)) (node (node (lf 29139809902597) (lf 9150449850652492824628) (lf 29139809902597) (lf 29139809902597)) (node (lf 9445602264933595545760) (lf 7305757406889440149516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1648379043114500142) (lf 3342685))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 88255274414894044227608610) (lf 131953475846196) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 680003) (lf 7674737324360576057356) (lf 680003) (lf 680003)) (lf 925777)) (node (node (lf 927837191354318991) (lf 837755302262030364) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11611185293) (lf 135802974158899) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353681) (lf 7674584209669826576410) (lf 132506252353681) (lf 132506252353681)) (lf 8523833435)) (node (node (lf 102815008792731) (lf 6641530511643681980440) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515687) (lf 1112503467505221658) (lf 1515687) (lf 1515687)) (node (lf 68725987057755) (lf 8117459195324550135844) (lf 68725987057755) (lf 68725987057755)) (lf 141304359002337)) (node (node (lf 87421577519247) (lf 9297942731852075089960) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 936857582130823238) (lf 103916399665309) (lf 103916399665309)) (lf 123709890896033) (lf 3244337))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 11745435815) (lf 139650862661696) (lf 11745435815) (lf 11745435815)) (node (lf 126457663250566) (lf 8191048001141289992206) (lf 126457663250566) (lf 126457663250566)) (lf 111830139851395718072385586)) (node (node (lf 114909770817677) (lf 1080958478233501740) (lf 114909770817677) (lf 114909770817677)) (node (lf 11745419407) (lf 846753699786547212) (lf 11745419407) (lf 11745419407)) (node (lf 14832804051) (lf 8191246166121964421146) (lf 14832804051) (lf 14832804051)) (lf 70926889361469)) (node (node (lf 33537051025421) (lf 131951596797976) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543129) (lf 936836691409895456) (lf 4362543129) (lf 4362543129)) (node (lf 9298154428528259072156) (lf 8191291214212866113584) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3195139)) (node (node (lf 35736342732825) (lf 98967589650476) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 1153035865829670992) (lf 4362592315) (lf 4362592315)) (lf 7852564517) (lf 3522875))) (node (node (node (lf 11342651527) (lf 3391869) (lf 11342651527) (lf 11342651527)) (node (lf 11879653541) (lf 139652204838996) (lf 11879653541) (lf 11879653541)) (node (lf 14027432077) (lf 9445471634152094990350) (lf 14027432077) (lf 14027432077)) (lf 8121131109)) (node (node (lf 10182836931263069306884) (lf 1116991673299042356) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132503030849681) (lf 1112511163147206668) (lf 132503030849681) (lf 132503030849681)) (node (lf 6510272597) (lf 7305703374689027883040) (lf 6510272597) (lf 6510272597)) (lf 2089087)) (node (node (lf 103914386186381) (lf 9150422815860589019164) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819341499) (lf 990890335318802468) (lf 12819341499) (lf 12819341499)) (node (lf 8265145767599913156766) (lf 8191291226307494019142) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326223)) (node (node (lf 88521223381137) (lf 8855401020266358947884) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819226783) (lf 6936669403027247153164) (lf 12819226783) (lf 12819226783)) (lf 16711999717) (lf 3293511))) (node (node (node (lf 94568470151309) (lf 1135001672419401772) (lf 94568470151309) (lf 94568470151309)) (node (lf 128655344124066) (lf 8486511197877514797142) (lf 128655344124066) (lf 128655344124066)) (node (lf 14966989007) (lf 8117504219226196017166) (lf 14966989007) (lf 14966989007)) (lf 1040503)) (node (node (lf 14429708439) (lf 15436218470) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 936826795805245454) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 9445669802431304302624) (lf 6241869851) (lf 6241869851)) (lf 70927023808609)) (node (node (lf 18144022421519) (lf 8264916051025648255006) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504349) (lf 1153019922709741616) (lf 33539064504349) (lf 33539064504349)) (lf 8657838173) (lf 3490079)) (node (node (lf 11208532131) (lf 123156980039726) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 7305649320498383061004) (lf 141300197744817) (lf 141300197744817)) (lf 200119438671972) (lf 3277139)))) (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 9298122882434240004148) (lf 125906229436579) (lf 125906229436579)) (node (lf 1736908) (lf 8117504218126684389388) (lf 1736908) (lf 1736908)) (lf 7583965233)) (node (node (lf 97316511015053) (lf 1008892088102420508) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915728511117) (lf 806229005090111500) (lf 103915728511117) (lf 103915728511117)) (node (lf 8855446076609906966672) (lf 7305703371390492999706) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980599003)) (node (node (lf 981871590655615122) (lf 8264843990133075312664) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466519) (lf 1112511164086730778) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 9445669804630327558180) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358904001)) (node (node (lf 122608365592719) (lf 9297969753449839362088) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 1112510067527876678) (lf 106115557073053) (lf 106115557073053)) (lf 1013431976714698912) (lf 3375413))) (node (node (node (lf 1543626759) (lf 3506547) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 9150593972437638709312) (lf 1384489) (lf 1384489)) (node (lf 647179) (lf 6936696425724523053070) (lf 647179) (lf 647179)) (lf 2007251)) (node (node (lf 14027202705) (lf 837765197866680366) (lf 14027202705) (lf 14027202705)) (node (lf 26941189365801) (lf 891789700019830796) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839151175) (lf 9445669799132769419290) (lf 5839151175) (lf 5839151175)) (lf 141304224768221)) (node (node (lf 4093911069) (lf 9371909843336049639448) (lf 4093911069) (lf 4093911069)) (node (lf 12416622761) (lf 990879886938439712) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451359) (lf 9445732861622180626480) (lf 69825364451359) (lf 69825364451359)) (lf 3383707)) (node (node (lf 10625756950164884652056) (lf 8264979109117012951084) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 5903597691702104670220) (lf 4228341791) (lf 4228341791)) (lf 2007269) (lf 3309885))) (node (node (node (lf 11275468934) (lf 3383707) (lf 11275468934) (lf 11275468934)) (node (lf 12416589993) (lf 139652339056726) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 8117360104038119899150) (lf 1695823) (lf 1695823)) (lf 7852564533)) (node (node (lf 10182981059645553131524) (lf 12483428410) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8855301943827497320616) (lf 1112473779885522958) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120885273) (lf 9445525687243228184608) (lf 8120885273) (lf 8120885273)) (lf 141304358756543)) (node (node (lf 121506840682637) (lf 139648446742556) (lf 121506840682637) (lf 121506840682637)) (node (lf 16845873339) (lf 846775148047990832) (lf 16845873339) (lf 16845873339)) (node (lf 9371950412022486253726) (lf 9445732873716808532038) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277077)) (node (node (lf 123705863938193) (lf 9372080991117006307372) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 8191048000041778364428) (lf 35738356162593) (lf 35738356162593)) (lf 16712081637) (lf 3244363))) (node (node (node (lf 112161730035853) (lf 16107044931) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288703013) (lf 9150621006130030886998) (lf 3288703013) (lf 3288703013)) (node (lf 14966972559) (lf 9445723835731228196878) (lf 14966972559) (lf 14966972559)) (lf 2089207)) (node (node (lf 270361) (lf 17046831230) (lf 270361) (lf 270361)) (node (lf 103916265447589) (lf 999897533097164814) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255135771) (lf 6936768495413189017636) (lf 8255135771) (lf 8255135771)) (lf 70927023611969)) (node (node (lf 34636696870927) (lf 123155906297886) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977629) (lf 1112497972228702268) (lf 35738221977629) (lf 35738221977629)) (lf 70925010313249) (lf 3277089)) (node (node (lf 1859747) (lf 8855446057362144362542) (lf 1859747) (lf 1859747)) (node (lf 141300197728417) (lf 9445471633052583362572) (lf 141300197728417) (lf 141300197728417)) (lf 200119438573612) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3260781) (lf 286739) (lf 286739)) (node (lf 810742502202319010) (lf 9371810782835944980538) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 9445723834631716569100) (lf 1630279) (lf 1630279)) (lf 70926083956785)) (node (node (lf 14026940559) (lf 1008893187614048286) (lf 14026940559) (lf 14026940559)) (node (lf 3288719375) (lf 720652914179440652) (lf 3288719375) (lf 3288719375)) (node (lf 6107586579) (lf 9445525683944693301274) (lf 6107586579) (lf 6107586579)) (lf 17114816699)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 806241101060374560) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 8117414165925346115632) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141303419248833)) (node (node (lf 8191210140627843104910) (lf 9298023796645367906344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905906333) (lf 990906279244038224) (lf 139100905906333) (lf 139100905906333)) (lf 1153045214430625952) (lf 3359031))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 1333096279248805926) (lf 9371981922920320254016) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1794253) (lf 8191075022739054264334) (lf 1794253) (lf 1794253)) (lf 2023635)) (node (node (lf 188435) (lf 1035923581471342638) (lf 188435) (lf 188435)) (node (lf 62126769446953) (lf 936825696293617676) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038389123694614) (lf 6493992592248802672672) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224719037)) (node (node (lf 51131384602653) (lf 6862963500321660567580) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526425) (lf 1112485875990003748) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 9445624781828193304636) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260685)) (node (node (lf 88521357631633) (lf 9298023798844391161900) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523341855) (lf 7305550241306580729868) (lf 8523341855) (lf 8523341855)) (lf 1892455) (lf 3408193))) (node (node (node (lf 122891) (lf 3309953) (lf 122891) (lf 122891)) (node (lf 12550791341) (lf 139653010145376) (lf 12550791341) (lf 12550791341)) (node (lf 5436465167) (lf 7674692289463813898254) (lf 5436465167) (lf 5436465167)) (lf 16712114357)) (node (node (lf 5838725143) (lf 12886081600) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 806234502782550030) (lf 434227) (lf 434227)) (node (lf 1549291054145634328) (lf 8191201133424225517600) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1153061708849987774)) (node (node (lf 990879889489084556) (lf 9371909845535072895004) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845856923) (lf 1112497971423395888) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329693) (lf 9445732885811436437596) (lf 70925010329693) (lf 70925010329693)) (lf 3195163)) (node (node (lf 123708011454617) (lf 9150395804158429397038) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862469153) (lf 6936696424625011425292) (lf 70922862469153) (lf 70922862469153)) (lf 131956832239784) (lf 3178833))) (node (node (node (lf 9961593105863866925062) (lf 702645114417414168) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33538124849165) (lf 9298240000213807661152) (lf 33538124849165) (lf 33538124849165)) (node (lf 184724396580942) (lf 6936696432321592819738) (lf 184724396580942) (lf 184724396580942)) (lf 13872528070710259515448)) (node (node (lf 101165808427158) (lf 1080987065535823968) (lf 101165808427158) (lf 101165808427158)) (node (lf 1098981675520925874) (lf 806234503587856410) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846135515) (lf 8191147092427720228900) (lf 16846135515) (lf 16846135515)) (lf 70926889525313)) (node (node (lf 86441664369572064459407374) (lf 8265105202209998159902) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723839311901) (lf 1112503469786923068) (lf 68723839311901) (lf 68723839311901)) (lf 70925010214945) (lf 3227941)) (node (node (lf 29140078338083) (lf 8264979113515059462196) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197630113) (lf 8117360102938608271372) (lf 141300197630113) (lf 141300197630113)) (lf 8523751471) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 1026919682631073957) (lf 117660629778496) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 98531217821735768159698950) (lf 6493947546356924235790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 141303419117745)) (node (node (lf 10805715085) (lf 864785696119324716) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 738667312688955404) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 8191201130125690634266) (lf 14295916691) (lf 14295916691)) (lf 8389615709)) (node (node (lf 51129505521691) (lf 9371810764144247308312) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639465) (lf 891800691847618592) (lf 3825639465) (lf 3825639465)) (node (lf 139103053717661) (lf 8117459201921619902512) (lf 139103053717661) (lf 139103053717661)) (lf 9482770506746634698944)) (node (node (lf 35736342749213) (lf 139649252048936) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 999913478498795600) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15369789603) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 11879653543) (lf 9298276011418640646208) (lf 11879653543) (lf 11879653543)) (node (lf 1925339) (lf 7305649321597894688782) (lf 1925339) (lf 1925339)) (lf 1859763)) (node (node (lf 14161240211) (lf 12080775220) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 990868891822161932) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951382) (lf 8117306070738196004896) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153060609606975676)) (node (node (lf 51131384569869) (lf 98966515908636) (lf 51131384569869) (lf 51131384569869)) (node (lf 11584834534455804051482) (lf 1112497970618089508) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025162911) (lf 8191345264005464424508) (lf 123710025162911) (lf 123710025162911)) (lf 3211535)) (node (node (lf 106113677910169) (lf 131952938975276) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 9445372553860781031436) (lf 17114341567) (lf 17114341567)) (lf 15504007367) (lf 3162439))) (node (node (node (lf 1206988890263601156) (lf 864785690951942188) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 102266259734690) (lf 138554572243056) (lf 102266259734690) (lf 102266259734690)) (node (lf 778319) (lf 7674737325460087685134) (lf 778319) (lf 778319)) (lf 16443547861)) (node (node (lf 14429659287) (lf 1135012668878323776) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 891811142040076302) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 8191246169420499304480) (lf 1794139) (lf 1794139)) (lf 70927023841393)) (node (node (lf 1302559) (lf 9371954881531346681884) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 1112503468981616688) (lf 35738222026797) (lf 35738222026797)) (lf 6510338081) (lf 3326235)) (node (node (lf 8265006124671624773776) (lf 9297996778346138517550) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268019740704) (lf 8191075021639542636556) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1925347) (lf 3293521))) (node (node (node (lf 113811198828687) (lf 1080947483117223960) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686309) (lf 9372063014101892137072) (lf 11879686309) (lf 11879686309)) (node (lf 184725470445649) (lf 8191075029336124031002) (lf 184725470445649) (lf 184725470445649)) (lf 2056315)) (node (node (lf 85232590831888008332066826) (lf 1135039057157390448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466983) (lf 1112492472388780058) (lf 466983) (lf 466983)) (node (lf 14967070875) (lf 8117414159328276348964) (lf 14967070875) (lf 14967070875)) (lf 70926620958785)) (node (node (lf 122606352326811) (lf 8855446048566051340318) (lf 122606352326811) (lf 122606352326811)) (node (lf 95507501207548606221221916) (lf 1153024867290767420) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 141302345490641) (lf 3457321)) (node (node (lf 55528894308389) (lf 9298023803242437673012) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595480224) (lf 7674692288364302270476) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1648386740366983214) (lf 3162463))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 139650057355316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 811075) (lf 8117459182130410602508) (lf 811075) (lf 811075)) (lf 925745)) (node (node (lf 927837191354310790) (lf 864776900026302492) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12684992653) (lf 806222408020246540) (lf 12684992653) (lf 12684992653)) (node (lf 1080987069898670284) (lf 8117306067439661121562) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523833403)) (node (node (lf 120407194837147) (lf 7084252369413516525592) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515671) (lf 990876586591281178) (lf 1515671) (lf 1515671)) (node (lf 68725718605853) (lf 8191246171619522560036) (lf 68725718605853) (lf 68725718605853)) (lf 141304359002305)) (node (node (lf 105014032031887) (lf 6862999535715749363752) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 1112503470458011718) (lf 139100906021045) (lf 139100906021045)) (lf 141302345474209) (lf 3260721))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 8265105220901695832128) (lf 15503532199) (lf 15503532199)) (node (lf 126458200121478) (lf 9445426598155821203470) (lf 126458200121478) (lf 126458200121478)) (lf 2023669)) (node (node (lf 114910844559501) (lf 1116987275252531244) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819226767) (lf 846775145632071692) (lf 12819226767) (lf 12819226767)) (node (lf 16443482325) (lf 9445624763136495632410) (lf 16443482325) (lf 16443482325)) (lf 8389566557)) (node (node (lf 51129237069837) (lf 136349643374616) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 1112503467907874848) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 9445669811227397324848) (lf 1826911) (lf 1826911)) (lf 3326211)) (node (node (lf 53330676293661) (lf 7896017206044386557996) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 1153035862407045200) (lf 4362592303) (lf 4362592303)) (lf 1603345245797105700) (lf 3195197))) (node (node (node (lf 11342651537) (lf 3416479) (lf 11342651537) (lf 11342651537)) (node (lf 12416524453) (lf 123159664394326) (lf 12416524453) (lf 12416524453)) (node (lf 1810637) (lf 6936768483318561112078) (lf 1810637) (lf 1810637)) (lf 8121131061)) (node (node (lf 10182981046451145162756) (lf 1135006071808557108) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106114751766697) (lf 1153019920293822476) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167513) (lf 7674638256163890004000) (lf 5839167513) (lf 5839167513)) (lf 8658083935)) (node (node (lf 121506572230797) (lf 8265006121918684200988) (lf 121506572230797) (lf 121506572230797)) (node (lf 105016045559963) (lf 1112511164757819428) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194654) (lf 9445669823322025230406) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178773)) (node (node (lf 106113677893785) (lf 8855446056262632734764) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 7305604284502109274124) (lf 17114325167) (lf 17114325167)) (lf 15504023721) (lf 3342663))) (node (node (node (lf 112160656195725) (lf 1135006070465912884) (lf 112160656195725) (lf 112160656195725)) (node (lf 1417261) (lf 8855446079352376918102) (lf 1417261) (lf 1417261)) (node (lf 14027448463) (lf 8191291195521168441358) (lf 14027448463) (lf 14027448463)) (lf 974951)) (node (node (lf 14429642887) (lf 16107307120) (lf 14429642887) (lf 14429642887)) (node (lf 3825639461) (lf 1112503466699915278) (lf 3825639461) (lf 3825639461)) (node (lf 8255168603) (lf 8191345248612301635616) (lf 8255168603) (lf 8255168603)) (lf 70927023808577)) (node (node (lf 34636831121423) (lf 98966650126366) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860085) (lf 1153057306105086000) (lf 68723570860085) (lf 68723570860085)) (lf 6510321697) (lf 3178785)) (node (node (lf 1351843) (lf 131953073193006) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 7674584201973245181964) (lf 141300197744801) (lf 141300197744801)) (lf 1639378441600794668) (lf 3424599)))) (node (node (node (node (lf 286727) (lf 3178861) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 9298167918430513791028) (lf 99517413531813) (lf 99517413531813)) (node (lf 1867980) (lf 8191291194421656813580) (lf 1867980) (lf 1867980)) (lf 8657969233)) (node (node (lf 114908697059469) (lf 810734804009386014) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915460010125) (lf 1112473779751305228) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898670224) (lf 7674638252865355120666) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16980598971)) (node (node (lf 981886983952629915) (lf 6420178589958019465240) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564839) (lf 1153057304628690970) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 8191345250811324891172) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224686305)) (node (node (lf 7010483411371519295630) (lf 7084387486198430908456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103915996946589) (lf 999907980940656710) (lf 103915996946589) (lf 103915996946589)) (lf 1153045214564941984) (lf 3391797))) (node (node (node (lf 2617368583) (lf 3539315) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606218145828) (lf 9298167925027583557696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 745539) (lf 7305631307199385174030) (lf 745539) (lf 745539)) (lf 2007219)) (node (node (lf 114910844690577) (lf 864786795630952494) (lf 114910844690577) (lf 114910844690577)) (node (lf 35737416622125) (lf 1112497969007476748) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376054855) (lf 8191345245313766752282) (lf 6376054855) (lf 6376054855)) (lf 141304224768189)) (node (node (lf 6241394717) (lf 86871887822876) (lf 6241394717) (lf 6241394717)) (node (lf 12416622745) (lf 999887084515123232) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 7674737350748855124028) (lf 69825364418591) (lf 69825364418591)) (lf 3178765)) (node (node (lf 10625756967207516225564) (lf 9297996777246626889772) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341883) (lf 6051171644292049518604) (lf 8523341883) (lf 8523341883)) (lf 16443547813) (lf 3326269))) (node (node (node (lf 11275534470) (lf 3408255) (lf 11275534470) (lf 11275534470)) (node (lf 1450153) (lf 131956428636256) (lf 1450153) (lf 1450153)) (node (lf 5436465223) (lf 8191147080333092323342) (lf 5436465223) (lf 5436465223)) (lf 16980582645)) (node (node (lf 10182981059645553180676) (lf 1008908580776837178) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 8855301943827497287824) (lf 806232303759261710) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8120967253) (lf 7305757417884556427296) (lf 8120967253) (lf 8120967253)) (lf 1153061709118619870)) (node (node (lf 121508719763613) (lf 8855392004271011168284) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 846773494955343920) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 8191345275000580702288) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 123708011454621) (lf 6862999539014284247086) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221944865) (lf 9445426597056309575692) (lf 35738221944865) (lf 35738221944865)) (lf 16175112361) (lf 3260747))) (node (node (node (lf 1171471) (lf 1080981565829988363) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 9298239994716249522262) (lf 33538393350157) (lf 33538393350157)) (node (lf 999913480378695822) (lf 9445732842930482954254) (lf 999913480378695822) (lf 999913480378695822)) (lf 2023655)) (node (node (lf 3825475609) (lf 1008923973939626070) (lf 3825475609) (lf 3825475609)) (node (lf 134702591025317) (lf 1112511163281424398) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357961242) (lf 7305703376888051138596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926889590897)) (node (node (lf 52228882915343) (lf 125354929586206) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311925) (lf 936852081955274803) (lf 68723839311925) (lf 68723839311925)) (lf 8657838161) (lf 3326241)) (node (node (lf 1351717) (lf 9150620984139798331438) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 6936768482219049484300) (lf 106115288670369) (lf 106115288670369)) (lf 1639378441600794668) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (node (lf 1026915284316102818) (lf 139650460008506) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12027736550504854511682) (lf 9445732841830971326476) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 17248952529)) (node (node (lf 97317584773263) (lf 1080950781652107294) (lf 97317584773263) (lf 97317584773263)) (node (lf 3154436111) (lf 1112477078286237708) (lf 3154436111) (lf 3154436111)) (node (lf 102157552558725185994768402) (lf 7305757414586021543962) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846250171)) (node (node (lf 2214830107) (lf 7896017195049270280216) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361316282518) (lf 1112485875721568288) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 8191201142220318539824) (lf 139103322218709) (lf 139103322218709)) (lf 9482770506747171700960)) (node (node (lf 8191210140627843072142) (lf 9371810772940340330536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7084401006900703232156) (lf 990906275217506384) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6913040483) (lf 3408183))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 1333096279248805924) (lf 9150666030031676768320) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1925325) (lf 9445453619753585475598) (lf 1925325) (lf 1925325)) (lf 2056403)) (node (node (lf 221203) (lf 1144009972528431150) (lf 221203) (lf 221203)) (node (lf 11216124826914795126824) (lf 1112503466565697548) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122609976631495) (lf 6936714450018637217824) (lf 122609976631495) (lf 122609976631495)) (lf 141304224522429)) (node (node (lf 4093878285) (lf 9150359765465805717532) (lf 4093878285) (lf 4093878285)) (node (lf 12416524441) (lf 846775147242684452) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 8117504244514963456060) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293453)) (node (node (lf 106113677910173) (lf 9371810775139363586092) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 7674485122781442850828) (lf 12953575611) (lf 12953575611)) (lf 6913024071) (lf 3440961))) (node (node (node (lf 221195) (lf 95667175841838) (lf 221195) (lf 221195)) (node (lf 15772016813) (lf 139653278580836) (lf 15772016813) (lf 15772016813)) (node (lf 6375989319) (lf 8117414147233648443406) (lf 6375989319) (lf 6375989319)) (lf 16980549861)) (node (node (lf 10268893331) (lf 1008911879311720512) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 806241099852414990) (lf 483379) (lf 483379)) (node (lf 12691900407449786155032) (lf 9445579730438756728864) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 1148555360443547838)) (node (node (lf 990895282853224602) (lf 8855446047466539712540) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029082) (lf 936845484885434416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 53332690051105) (lf 3244315)) (node (node (lf 123708011454609) (lf 9297969756748374245422) (lf 123708011454609) (lf 123708011454609)) (node (lf 96718788228421268288241712) (lf 7305631306099873546252) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 136354878750888) (lf 3211601))) (node (node (node (lf 9961593105864873598986) (lf 774702708455473176) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094009381) (lf 9372026976508780085344) (lf 4094009381) (lf 4094009381)) (node (lf 184725470322766) (lf 7305631313796454940698) (lf 184725470322766) (lf 184725470322766)) (lf 17249018101)) (node (node (lf 1269787) (lf 1117015862554853472) (lf 1269787) (lf 1269787)) (node (lf 1098979476296319140) (lf 806241100657721370) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853147) (lf 9445525689442251440164) (lf 14832853147) (lf 14832853147)) (lf 70926889394241)) (node (node (lf 88521357615255) (lf 8486466131094915432478) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 999902483382517820) (lf 68723570810925) (lf 68723570810925)) (lf 123710025212113) (lf 3309861)) (node (node (lf 55528894275619) (lf 105565196386356) (lf 55528894275619) (lf 55528894275619)) (node (lf 7121298999747529801888) (lf 8191147079233580695564) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8523669551) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 123158187999296) (lf 3154452519) (lf 3154452519)) (node (lf 127008023044231) (lf 6936669404126758780942) (lf 127008023044231) (lf 127008023044231)) (lf 140753663295664)) (node (node (lf 11879456909) (lf 11543904300) (lf 11879456909) (lf 11879456909)) (node (lf 11879702671) (lf 1112479277309526028) (lf 11879702671) (lf 11879702671)) (node (lf 14430134419) (lf 9445579727140221845530) (lf 14430134419) (lf 14430134419)) (lf 8389615677)) (node (node (lf 1946378253) (lf 116558433779736) (lf 1946378253) (lf 1946378253)) (node (lf 3825639449) (lf 891811143248035872) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344076) (lf 8191246178216592326704) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9482770504547611443392)) (node (node (lf 53328528793629) (lf 8265105207707556298792) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298010295745849426076) (lf 999913474472263760) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1053968771944571042) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 1384615) (lf 9372062987713613070400) (lf 1384615) (lf 1384615)) (node (lf 128657491869900) (lf 7674584203072756809742) (lf 128657491869900) (lf 128657491869900)) (lf 1728691)) (node (node (lf 945853788618670227) (lf 963869285968166964) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030849705) (lf 1112510063635562508) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108003719927611542) (lf 8191093047033168429088) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609606779068)) (node (node (lf 88521223397517) (lf 8264952078723155656732) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751533025091634) (lf 936847139790258212) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862863) (lf 9445723861019995635772) (lf 140202833862863) (lf 140202833862863)) (lf 3244303)) (node (node (lf 123705863954585) (lf 136350985551916) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 5903651734897633214476) (lf 12819325103) (lf 12819325103)) (lf 15503777959) (lf 3211591))) (node (node (node (lf 1206988891270258698) (lf 11543273516) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128654538801314) (lf 139654083887216) (lf 128654538801314) (lf 128654538801314)) (node (lf 6375989263) (lf 8117459183229922230286) (lf 6375989263) (lf 6375989263)) (lf 16443547829)) (node (node (lf 10671546515) (lf 1144019868133081152) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 1112497969141694478) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 9445624766435030515744) (lf 6376104027) (lf 6376104027)) (lf 70927023841377)) (node (node (lf 18144022454287) (lf 9298239962830412316700) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026781) (lf 990890336124108848) (lf 35738222026781) (lf 35738222026781)) (lf 70925010329681) (lf 3359007)) (node (node (lf 8265006124671624741008) (lf 8486367060699206123566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228420168508112928) (lf 9445453618654073847820) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 2056427) (lf 3342673))) (node (node (node (lf 783713206245908614) (lf 756690508969213980) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685025453) (lf 9372081028500401651824) (lf 12685025453) (lf 12685025453)) (node (lf 123709085573265) (lf 6493992588950267789338) (lf 123709085573265) (lf 123709085573265)) (lf 8523849851)) (node (node (lf 85232590957988797898440714) (lf 1144046256412147824) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93696104730989123072213014) (lf 891811142845382682) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 8191201135623248773156) (lf 14698569883) (lf 14698569883)) (lf 70926084087873)) (node (node (lf 105014166282383) (lf 6641611585233067819048) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714816837451367415836) (lf 1153057306910392380) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 123710025113761) (lf 3522857)) (node (node (lf 55528088969221) (lf 9371810779537410097204) (lf 55528088969221) (lf 55528088969221)) (node (lf 9445602264933327044768) (lf 8117414146134136815628) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13503584177087937364014) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p29792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11742268d689ba311746a24d699a9a16246f14ca58946144a0acc15917f609cc452c0251c35056664b8159114a22a40bc845d1812049465248a5889a06047214159992e0564454815d02f2117445248a98e06325a452c42d085638cc6048dd119491c0e2268e4282b3325c22982711ba60264226842d030215fc726808510820a4c3c182b907960f440ee8159091a17ac40b88030e6e017c30b8c0a82b302640c08081003a02142bf84351c5e110c2a483c702b2044c34a8255114a22a438186d0992f325c6b48e1188ba34ca6b4cc971ad204b471a4d6988a638441388c971cba0f3c738815d1cea39b4047878305720a4c0198d689ceb0f3c1388d450bd6204442087691cdf15740d74e6d9082204422e8e329cbb325c71ac45d19b9384e21e82649ba710b47098c04992f114c7088c97022a374c697808f1c4b11140334dd3992e374c090812d1c49374e64b812d1cdd325e70884531c6a34bc0478c9704ce35ba64bce1108a638d4697808f089a374c64b81891ce9374e71a85eb102221043c1880f107e1d4c70884531a5e023c667844d085a10ac72e8d3507aa0ae4149808502ba374a72ec445011e11347364e359c2209c471a83cf1cb939e61428d6e9cef340c729c1e71ca538d6738815d085a10ac71a8e25101e20fc3a98dd29ce339c47084e7589fa0204042801d022609546b74e7389fa044a738c44d1c9139be7088453089a336471a808f088a09c4408808510820a4c3c182b907a2337c736c6171cd715f42464e119c2239a4667812b17f539a609b812d17ad38462168e1117f609cc7094e1188a609c470883cf1cd230142f5881110821e0c15c82931ccd39a6138842d1c25399e01980951ad1399640f87aa9cc716c410c4e11885a38d47088bd69cc31ec439c4e5982ba396271ec42d1c79397e216842b1ba51db640f876c9cbb11342f5803301122044041884105261e0c15c4e5b90821fca72cc571035d395e01d84be9cab15c423e4e53850a0852728c4f10a91393e01980869c9b20442f54e4b8aea11f2724c03301120202723c4491c8b16c42074e43806602440404e418fae38fe2b7847c9c7b04c402f4e3b89fa043271cc7390f621f7c23e4e339c6634ca71bc44b011636a271acccf1c6709c42f54e318ce219b42a64e2f886a10cc716c6710cda150a715c1e7004538a60a781e09c4f0d2c0874e258302062463b4e23823237dc05b8dce8eb3207c3ac46b58d5e1ad43204e219252134c5304e1f850638760f382169ba3203c40b883f10061d4c39b8dd09c37382c02e4e198b42385e25084109c2b1aa413d813d1c2717ac708cd7100bd383e6f787f887e70f9c1f983169c1b0b8c17080229c1735c42f54e098ac615c46734e078ac6304a702c56318d5380e2b18d28835303a40d4804f045a0aea700c69b0bd537fe40187889bfb06042a24dfb8fbe1fec23a842b0a1d37e66fc8dfb0ab2158c6aa4dfb9bf235442a88d529bf3156c2b785651a9d37de02980250256016a6fac04d00960cdc07a4df3804a01846f8cd710bd137be40188168a97112403645478a9610e42a34ded887610f42a24deb81c212f26e0c66d07863702369c66d0da537a61c5868f0d79379e16e832f05e937960a784a89bc7185c2464de18af6148a3e9c7d30861377e02e8ddd88ea212e39c87b10fbd2096412884a9bb71cf46ecc8411021193e335864e9baf0ce4327434185ae0d026eac4e902de03f26e9c0b701f9374602d800501f9373e07e8d750e5d212624c84be8f731ee43dd88488f2320e43c8479d909a1e726e6c13b1795372e33686890d9d209642688328e531ca43cf833e8efb20943be4dc98f6e20de41c883685f30b7417c4dc785ba0cac17a41958f1e20d20c8c191062206526e2c123177d370e0d68731104f21043b4472b8e561ee2406c82510191cb639688270c491e3e423878e9b831a5436947958e5a1e5417f4dbf8f6e1dee41c877a9b7b197c17b4dbb8cda0f1c36a4db985be19b434a864085e70b7417942f785ba0bda6dbc683067f0b5c19f4db58d121b423a6c1e704bd1b0e40f874c8d7f13dc08642f185ba0bc2314c6c30c521afa6d9c67101ba126425e4db18cb21b026d7c3a71b5b0f746c0c2ff1b021eca200c6290c6e12a21fec40106060ff26d5ca3114ee1bec53c4a7b946e29ec3708a7c9b53053403343f187e20f9418b4da7889201a26d2cda506221b52145c28b00d1369633684bd0c6e1b3a6d1c05d1b430adc6cfc73110821e0a6cec0810106013402580e5078a0cdc1134d9b8e6a366640f87f68eef200c3bb4d978062365614a80749b27119c2454d9188ca163a6b6c0271ada0176029805c9b1f029c6c6464f8c9e19ea03ac05500e936361408d6e9b17007c6c4c24f0099361e42388289b0b20fc3de4d838c0e17a23c6c2ff0f1a360642687949aff00c403a4d7d849201326bdc72f1af320fc39d4d7781e20c5a6bac83f0ea535ce3aa88410e7935c640b88030e6d35be22280689adb081c6b5c7330eeb20c43ba4d6988ce020a248c43708761222247c48f08661242113c66f044e0c5a6b3c3c30d2a0d5a6b2c449081d358e06e84bf049a11a46b0c0390849357e19a81c701e935761d481a307b9356e11485c09ab30c6c16a820106d60baa126c0dd097908f6126823d062d29b6333866914d9355e18d835b07ad) (ReplayFast.packedGroup 6 0x1cee223803100aa1034250824f00a20134074801d004a016c39c872f0e661ec441f88310fbe1cec3a5847900e6057406380b71932236e0a186be8def111c37b86f1081a129c1278051009a03cc07880370ade2dc45ba867b062e0f8c46d4ea7849e0142752c6a90a213a8e22c8d2e9b0f0bfc3128d870f2d195e32b86c09d43061418b4e9f89e61902652c45919493a7670785ec904f094418b475580520ba406645dd90821d520f6c5dd03d900f618b803d054a021a3f9c8270fe53a6e2ed85d90b32170274cc60700e13a5e220840c9d2b21043984d6785be359a749c4f10a4139fe35485ea9caf0a9c18b435785be0f041ab4e4d91be235c37288da9c230b7c1ab4de38d461aa463644bf8ce212fa5b6c6a30d5233a25b5c8410d3639324c8c257087d20a61e782b89017177c320407188b201c23fbc83910151e2e09b813b18191d963d8878a8ea71264320442d905218921f9c01f042d0566403876480e305640388753085a264469887f70d4234d42c4844d0132378c3508d350d3610d470880990b122dac5b6844d0302152404086cd007a00ec30b83f2932310b43a9807102b21a6c3fb85850886113422e8d3309e2395c28f442d8ea601c40ac8e7f1a621a8469a842d17f61fdc4c8857d1c212646222844d011e378a216cccf085a10ac139813300be1ce43d887fb1322153c748c4a30a1d264635089911a6939fe0388e7f0fed3a3e06c8df49cff01c40ac869b0ea63844221844d0aee39fc2bb844309e2148c08a8ccf085a2fec139805f0e6221043b48e8f1a6a0f542b980ed03613a3e2bb89909d1b143c745ce5b0fad3a262d084a108253a1e40888410fad1d4e03884531a5d01c63a9815900e23a1c35186a91a9615f4744474990821d22744c45d1a913a1e0ac80710d461aa46a58753132311343d5c6170882121a038c0710f56264271ec31107ed1eae3d58753011e38f42218e8580ce14642064e3d8f561d4c047844d088612223d5c0710f56264622e846118c11eae138875302b2113421686a30f56153c2c2858319be302c1e7813100be1cc44208769035e057473e47ab82b201c43a986a31322110c30b87aa9ad303b439a876d03611eae226848680e31d4c0388577088611343c4c0a109111c3607680c680e31eac0ac875304e21a6c2bb844309e2147c2508523022a1c341e7842d1ad238f40128df301da1cdc39887330b42200c42088310f121da43a582bb057206ac067822d00e20b941748e81187938ce2a1867101ca12fa386c69b0aee110c278851f0a46113471984a50e1a06d4452470d8aee13c4155844d1c62151425f83070622037438683f90156077a741c8310e951c36226857709e21514718869b0886147c24c84bf01ba1524055870c9227244c1b389188e1b123438681de8f5711343a9857708861eac73fc08f09111f9e41c87e68f5711343a981590d3615dc22184f10a3e1eac72bc4f10aee060404c8e310a8a020424c8e568f57056434d87530aee110c27885230f5639fa740c1e7043139fe3a9844d1cf939b62ef8e6c9cfb00cc04a80809ceb10fc736c5dd0c81205e30b84868ea7056434d881708a639d413886a3194a39b46a38579089613c4291814d19b20f3c0a38ca1022a1134724815d1cbe1d4c41f878105720a4c73dc0330112020a6f0c4f11bc139de019808900991dbe3d8876e909319c4424481782b2205c2298e758d52350a738c3cf035d205e0ac8817088e3294138869b085a10ac278857b0a46147c08a81430942114c6028ca100be009405b872f0e6620fc41887530e9603fc1b380cc87e70fcc18b86790e4139be05980cc9ba30cec132481784e211347378817180a33646a28e3d079e117c39b8c5d10061e2415c82931ba239c240bc271089a11542288cdd18c230241e78e3d0e6e200c3c482b9052639c42288cdd102e3022737c44704e2056434d82ab089a13c42298c0519b21a8c71e83cf1a8e1cdc2bc88030a461e2415c82931cde39b4738c033010539be22680b100661eac0434e59803e09926e8cc0519b2205e09882ab016200cc226842d102e301466c8d4500be0f3c39b8731100621043c4876905720a4c043815d1cdd205e019844d085a114466e8817181132962298dd0902f0f3c02f87370e62200c42087890ed20ae41498e59010d1eae0c4815282b305643d587f788c2314a3d5c2710f5639c440b815908c210ac2f58815103e1fdc73a8ca518bd39d605284451b51329609d8ca49ce3114c0ac8e6d88c2317272ec4fd021d07b60f68264902f056423088169c6b03cc1238050914b110c2c28488902f22945da47ab8f5604b471a47ab84e2205c0ac84531cba38d41e7846118ba39e42f58c3d102a207c3d582e90701397640b84531c6a028472e4e6983ce097272ec3cf0bd6204440a8841103e1e0c3d582bb070208b417282e91ced38d60ac8e3388c230ba6e9c1e70429205e734827102b210b42f5881710061cdc02f8d6988c22ed26a6c13f1ad2019a4c8c45d1a991e9e42087a6931b26441ad898c992f0cd41fb48a98aaa14420acc453192e056404588a91a5e11146e9811500cd374e4548c9702b2114c697808b085638dc6988d6f04ce17ac40a881f0fee32926b4c435021922a664b81590116114c45481811ba211146b4844501161b641e88e3700ce18a40db88dc9ad3)) (q (ReplayFast.packedGroup 6 0x137c69c87bd0b6e09146f985eb0c921a8428286251a761cac1fa8619145625f41d483da848b09e467d8245015238d474f47bd8bf2107436284ab0a8d092e3de824b105e3154426c1811b8120be230824a8f7b2dac4178e59109a1ef462a4e59849611344268e4318a9370622e8d38909b20bc125884d08be34e475987371bde17ac34d84471bc1092e1258e591b82092c4268ec09d8713a440d4ec18c02180c3038d3b1a260fd45b88b750152093c0f082cf1d7f036407983c51d7b0a6c18b4b6b909a39645b54ebb84e63aca5b5c6030c0e34ec5b58d129b83092c6e08e598b0e180c69d4dc18496181c125884d1a26180c69d8b6b87ea02a40ee483983ee1c8a125c82f16d6315412587bd82f220e464c424b96d6315412582ab109a014c5ba8e590b0e15ec69d8d391c860244019843908d601fc30f8d2f05261b1c20187bd0bfa20743e484e919321afc0878db51b8229c272cc82f1d662dac62a824b105e213439b8def1cc2140c029819b0bd617a434d86491d760a4c72c86bf09ee00742918433010d3aee4108dff05720adc2fe83ab06461b8433f83d90f731ee43554e5999320a4c72c8d3909d21f4c2018d2f1d7311ac01f80869cb313c423685491bc2021c6b384371cb12dae4178eb316d60574125872f1d6f35e442a4b6b905e092c5b58d391c563aca75ace951d67009402e4b6b909a20bc12584f10af60a545b585490d8a373c40e88231d2a1d14758c05d000201d25b5c4331c4637845b5873c9d5f00c4751c4af083138ae3978d790e6e208402982951b9e01d403b852d00221e62711c469107e34ba6f5c16f0fc2375600680729b9f0a542fe4da588c23152426c84d0c0e2134398c7311a25367601884188e632dc45ba86030e6234ea6b1c46b007e02026abc4030f312136417884c90ab0a5403b484d822a37cc423c5a1108b111c2074841807238aa41fc2951afd20e60ae8181103613a469c4831889a025c040803f1d4520be1398d130496113422c845d08c234bc69c8c55030200fc14f8086905b00cc6ce482b80ae388a40fc4991ac5206e0128dce900f113c23b480384fa3aba3f0c0571ba919d63368da48b77199c2dd434385ae0d0a19ec2d7067912d633484b48cc7198c33a46c98cca1b2220ec4030839040602b810081f7015c07d40ff80ae03fa20bc403082d106e201841a81fb015c07e407780aa01da175c2d505d501e602a807880e701540394419880610623ddc3a51aad016e029805a80bf014c02f406180a601823d2c7bb0f491dfe3dd877e8f6320e43f0479790721e5a393c7b10e4d1ebe3d887ae8ebb1ec43ae47518f621d423a2c7b10e891f2642087c88037210400d477390821dca3e8c8070fa110b6423842c8ffb211c422479f908e1e7a277c84d09dd1d7e426875e8fdf200c42a47ad90061eb224bc81f092d1f3e41887ce8fd720c43f547c190621f023e6c83f0f991e6641f87988e4720fc39147ed907e206a3f2c83f0ff9189641786248fc720b431247e190561892277c7ed09dd1f463f784ee892f1f9424b47cf8fc6125a3e6c7e1092d10c63e784308f971f3421847c98f9610c23cdc7d108611e663e4843085ff1e6c17f47978f320bfa392c79705fd006e392801a8e4f1c9c00d47238e46006a6bfc45b00aa35fa6ebc66b1bad36d624f8dea9ab719b46da46cf8cda1b3a36bc66d0dad1b4633686d08dab19b436a40bf85c602fa33dc66b0cf50bd616e82f49ab319bc6ad45c18cde1702326c64d1ab10936338824c897719c425d44c38ce2130a25ec6710979130633884c09cfb119c73e4a6d8cc629b2757c097053e05e4042843b0e99200640f88009b9f014c08f80b71b9e0182125c24b1a5e0a8c6894ead804209640884e9f96e2099c0f38217042a197c17a481184fa085a39dc245042d1bc622384a70b66104a1f7c4f51d3d0a8e05482a180723622125cd1316ea2dc439d8bfd0de2315404b803307de045408f8c9902f21afc03f80bb05460a8418b80f3049601221f7cead10222dd45b8817909ee043c1f786bf0b0e15ec05e8deb1a7634e46e084af0d8e2552408c0970e7620445fe4ead8e762ff404b81431023111c4088cfb04f237cc755c5a1081d37ce0298df29d5310cc21c852087df025c0bc86bf03ba007405d83e307de01fc15083169043200c410435784ce0d5a6fec5a90b5a1902408c27d06af0a7c0f3825d0e9a10ec2ef835701091fa636385fc8f7b12ac2578d3908da13c42bd8dfc8de31bc46898b7516e21cc605483f50c32093c1678051009a03cc14e874a8def0fbc3a546f180de1bdc689873b17fa111c20684a1081e168405487311a7600c420184190f7e1ef4420883f10221fa42d8824f19f6014413c80e90bde135437884d88e9700d43a54731888e045425584af1a7213c42bd8de10a42196435e811f0d1232640be85468def1bdc6238c5b0e621cec5d9473198aa02a40298adb088e103401284a70ade11cc3eb88410e6201841338279187638d412181e705ea08526d4c09d1d511d2e01b83168e77111c0518da88def1bdc223873b17de02746d4473b9a26015439d46f781521bdc7548c031d521d2c47188890af6050c0dc8c01178a05bc4494ea9888e36a23a5c56f17f91bde02a86f71a761cee012805b0e731ce43d887df08ed1bde223873b0dee1034444851d11d5) (ReplayFast.packedGroup 6 0x3b40638461016601cc011815d02d2044c20784a70b3a34e46dc84690a913c06223801919a200347804eff97fa3bfc7814f058062116c0af81191af701cc6bd805a9e0700c422d801919a2111c012812b1bee1cbc3998d791d0601cc0ae815f19321afc0598f01881a1284386481183ce204277fcbfd0032054c00c8cd108b600c46fb872f1af201cc0b48d3902ba1ccc7418d8509ee0094223811516e22dd420c84ab081e10342d485ad0942129428c80ed0c82151c06386951dfb02cc0894efb9d2a37da77cc0191bee334277bc5550a193bd604e80668d871b0c39a4ef38b7e109a778ce830ead3bbe135805c907320e40664edd8caa3b7240dc16f10353a9e0548ea69ddb099c70e4eeb8536097a774c05d117a07e444d4ee788be05bc03b4ee5893a12a2721c18108da390a771c65f05f13b8605b811f0fc13b7e280835502213b76198867a9db7008410b4ed986620bd276bc4ff0c813b4608f84b29d9f1ffc2994da5895e23826bbcd7b1afd358e74a806096df1cbc03048598d121b5a406c3c30d2a1b5a17fc80d05fd20c624c84bc90031d6421847c3865a0bd207fc4e501fd1d6e26f850e86af03cc6bb41b789be2dba045c53310021f0a042ce9500b500660428bfd003206dc0458da4836f00643ad8c5506ae06dc00c475b88c20062125c039009506de4188d631d32344a068c0b7024603f200cc08517fa092c62a808b1d8a03441258c55030234e40bc8c9909d202145fe808b02ba06dc7678c9900ae1d643ad87771b4e099c14082851a2633ec01484311da2006415a88588033006471b82069dab0c5c071c0df01c6008a769c7590e8201ca768c75b1bde38dc2f44ecf822a04fc2598c989d9b1cf40394ec98d3617b2763c6a10c2217ba760c01d009538de2d08d6496e70a4c03a4b6f8aa2143a3e7c02904163a2406647cb8c0217a23d1c6a10c2217aa398c40d00961c0e6d98422896702dc07e40d181a2181c689824b18aa02145fe808b1aad03461258c55010a2ff40458ec101a10566219806681a3092c62a808517fa022c7628731049631540428bfd0116358c69784030e0634dc0cd813f1932015c27280b70fa61d7407f80fd18aa358c69784030f32203c2f485a10bd61a9c34e83ad0fa61d443e58b6f16e611246d3841309420cfc14287a10f4633ec0ac80290b46031c3d880d10f9e12cc0b94731810a2ff41258c5501161cc2381c08517fa092c71b8c548497092c38147b58fe2143a381c08517fa1ed43818ec1822a3b123dac085013a2ff2381c703010a3b145fe4703810a2ff404e808517fa1c0c7608d130f6a04fc64c80b7052a11246d38ec719f600a476484031a5e00e4025840f081a03a42d084a10bd2031c765c75110313b2605b84e500aa1f243e98799103a1d7440785fd105e1f842f58687075e1a84715c33f1c561b22763c085050a2ff23dac08517fa02743da4ec58892019a760c08517fa3afe0518d578502369a426c7b110a11ed60428bfd0e63099c6d34703810a2ff46d48d3686af11742308d390302315214fc0a91b110216042824b8c0e1cc20ecc0a9049e0b3a042c1d918aa0214426808503b21c0c62a409787b21e7c3da408583b2315414f824b1a6e02140ae81791932049c04b872f00bd0a7e13983571a25025e1258d37024e014c6e0408583b231541258d37010a344c1398245049634dc0ec872f18aa014c721846d08d634e469784df1aad0216029809706ae0914730829f00fe021401f846d1a5e34e420184df0fa53a7e235803f10070a4c0434357812e09e467d880306ad076623081d89cb3206473082449c571e9442945ab8b5616cc32047c581e208f2115c5b50ba507661258d3700a607640ae822b0f8a344c139829500ba017c03b80090e7a37643e485070bd51f1609c822b00a638ac40787c500bd38ae0ae8dc11c563262115c15d00a62dbc5b9872f0456344c7158c99024e3702715c0a916e22dd40be817b02ee34e411e84df0f32100c6978dc7807201326e0cd7509ca370407e47c581522dc45ba826704f233ec12181e7042e16842f286a11a760fd43e28ebf059507661258d3716de2dcc0ec8d1304e608ac122c13900bd08ae14a82730e6e1cbc7158def1bfe20846bc85eb056e0ae46e785fb00ea01dc350869d04420ea419186c9005a077e3cb885083b3092c69b81df048a08ac09c805f015209e467d824304f233ec0f38267042e085432f8e9f1b8e03cc0ec422b82721cd46cc822a96d71284287422b8a9e2dac1154e359aea139407f8dc1802e1e625b5c54f0b0234ec350895b89461452417c4e5016e03fa122c11503920734122805f0f8b09e467d824300a11ef620d85fb10421f12122c1150a9e092c69b87370e6a37bc6cc82450bd61a8469d8581045734e426f8e9083bf092c69b895b022a2dac08a87bd1a5e092c69b805316e22dd439b872f0e6637bc4108e83105e17ac3508d3b07ea02a401c81df01d203c407980250946031c00b879909ba137c69c84690a921b1436685fd0bf208f418b82930b6a07ac11547bd849634dc3de895b815207741fa8d3b0c5204e4350856512b51ef608a87bd16d7017c417c0a916e22dd4133827919f6090c0f38215042e197c6f381df00921bde1f186f68f7b045401884030556014c0cd8b6f16e61cdc3978def104236143cc84e309c2))) (q (q (ReplayFast.packedGroup 6 0x841314f8d8fae3e2e74a8dbf804a04e402d415982b239ea1eec32307b91a361a5811087bb08d46df83dc8d171a2c346843e9f1306ec03d81969f0f111c21f4f8587520f627c1c441081d0e4e1c98de69f03115423b8f5f00e91b4e34486d29153137c454473b83ce16c439d4f7f804e09e402e4f7d8ad23dee30484729ef31e6440785ea9eef10ec6f6854307921b427bac605100d1e4e3be87928a43050c27b85209ee702cc35f4f719cc237ea7b7c13300b5049e09384e50a1d10c62188f6d9b3214327b5c025023e02dc02d872f0e6636147418f69883236e426580c69ecf11b40c080809ecb06dc26f8f349ec712943204f6187ea0b427afc7450fbd2ff605b8bfc9ebb057c0394f5b8ad611d27acc7d508e53d5e3e087d89d173a2c28a4f5188da151269bce87100d33463ee84769933201c5b8c84b00b91e9627287c88bcf14142394019803233443d285e71ea22dc262ac2b700ee2dd66bc878096e31e9462a803916ea3594206865d0b3a1e942f3811500ce02240368c55007200646688b7116ea045c0978c991a6e13dc2528ead0c82008c2ef8355017610fc132810f08d20f140cb459d8b3a16640118427084a11a46da4d2f8af2148a67dc469084931566978cfb18a93d566bc8f489ea713f40cb4cfb8f4a179c08a801919a202247a8806698ab33ec62a4f51889604bc69b4f4f8e8a1f4a7a6c40d0846129425e418b831602027a5c4fb1e051e6e6f7879a9e9300c422d80729e8f1d1477f4f45897237d2416c46b0072109441684229b2b11846ca4f438896051c0334f418d4215b428a4f378642198a789c29304c13be629185210cb21a2c3204d39816e3c4a689c69507861b422f3c7a5003211242f38d3709463be4044806702ae3cfc69c87a50112359422480690b42006466882671e6e344c6c18e0f0eb51cc6019846b0e613cfe23681891c913be63d284491df210346b2865d007231542f38d370946006466884a90932108c2348d3909be118402a8f2f0eb6004479a4ef998aa34bc67dc7a508923be468982951afe1cf46ec87a51aca16842d88cfb1e7b09b46c14ef98f4a027c77c80689b0336041eb4f3b893212a279cc1690aae3c1a046c44901193cde04687a49e6b36642184f338e7a3cc66ec8d829e5f1d6c77f87450ff53be614087a48bcf1e942248b7116ea179c77c80391aca103421284a7094a1664796c3ef0c823c0e2ef843e9df3179c3d2844916e22dd47818c9909ee10fc77c8d649e0734bc2f387a50032334405b8f0318aa39240ae8f2d1a72115c2748f130aba12bc767c5dd1d9d3a3e747804a9e5b1e94224808900d23c5673d84f113213c0e05b801919a203b43d2803108b6057c039873d0e7e1d043a487c10eda06b46dc80c70052391c67d4db9898a1062046c08d1b71179e3d2801919a211342f3846b08d2315469c816901da15747118d13052a06b478180769c47027c15045e788721e94224801919a234bc78a8c99028e3b1403682671e5a344c0448c5501da00c47848d391c461cf43a182951bb237fc30382b907aa34ec2bc8d650a46168434d85e69e5b1e9478a8c99028e3ca6224828100d93c563d284490032334405b80ed1e2a344c20684a11e521d1c0638f2d005233ea796ce470f493cae2578a489e5300646688d791aea3c4c69c846d1c46315278ac7a51e171124766c09f1b730a040344bfd80ae100c018815f00363b323d2cbfd1e2a009c7858bfd003233440958db918aa1e942358f1500662dc42238423084a103c41685a10126344c1358f278c0e37ca3d2cbfd0032334409587a49e4b12bc2994e9981ca13023d2cbfd1e2a009c7858e990f4a2dc45ba84f7088e10fc2078ef9881a19742cd84a51015209e11f88269d33006466880ed1b7231542198bfd1e2a009c019827900c21ccc741840f081a16842508df3018e181c0598d130046024c6c547a599323be43d28d368f6b139478985571aea1ed23d2cbfd0f4a3c54013827900c21cbc7308e989df302dc5fe8f15004e00646688447081a128407680c71d061ccc77c47a597fa36e462a801919a211b43d28d389df33be45fe4f2388ba1e62790c7510ff53c7e30f85da9e2b3c5467d4e57854a395a78ec4c703593c6e0c5818d062d3c662d884109e2f127c25f4e999aea13945fe8d2f080636e462a803300a603440ae80810126344c74c87d28eb7155c3ad4f1597fa00944158f0b97fa34dc00c8cd10266016c39a8d990eda1ccc7418567094603b428781ad09ba13940ae8f0b193120ae2238e448f4b058c274882a8c4b1e943124f1382c613a407e4ea1830e3a826dccbfd004a3c4c5fe8db91a6e0064668813300b61cd46cc876d0e663a0c2b384a301da143c0d684dd02ba3c2a789cdb91a6e00646688bfd19323c46272815f10553b4e272815f1da603f2785cbfd0032334469b813302b63c2a787c01f04313c363ca877904693c2e08680b30e1b128c3864f0982d21574783ceff035a3c0e3b687409e03012c027824301613bfe22f8f009cbf057c72f80729dbf02dc0634db99b722ff4012801919a204ac6fb87331d06111c5b88b75081e10342d485ad0942129407680c70c8202cc05b8edf193136e65fe80191dfe34bc6dc81529e0305a40394db989ee009400c8cd1025637dc3998e831e021cbc6bc84470072103425084a50a32) (ReplayFast.packedGroup 6 0x11da85dc5b11f0542e620184df08ae1e627fecd991ff942de2b18dbf0272128c7b850b5813a3b12859c56108e940ee0b4845f0aae137c81d50b188aa3d6a246c465091942b63978d791b29415e30d848e9f3f126425d4f23888200cc73e8f9f037e012a783c4df1e453bbe0138f830b4209cc7778d8d8e6e37bc6c14d6f84d6018262ac1691e0d2df623290568b2f02842cb80512166012a2cbc0a11b1a028471290a118b635bc68c85971a8242b40268b7d045a123c0e48c5519ad42b62cb8d4101d2028471290a118b6045401580391a6a42c47848cd696fb11140508b7b809a173c20745979a3203a40508e252142316c22281151ade099c232848b091218042a781c90aee335c69f8597009a08fc12890ac8b2f0a54230805516f62df401580391b2a34d439e87430e82100c6ec87c91bfe20843b685e90bd6138c27082b720e20ae42fd81ad0b2e192421683cd0442059439250b3807234d48588cd70056028471290a118b611146b78267045a093c68c829518aa36546a0874308ca37fc2458601056d42c60508e252142316c2228115027e327c05b90b3039215fc75390b0a167122424784650c3642c66a08d19215f0a5483f50ad9a32316c14a88b105520c4407a50a1806639f402581b31d1d3156230829504ce05a43038c54832b42840ca8f369d47115c75150ab81ba03d2854c6830d55429e3308de68c8b1914852c3290cc5428e10f822ea143191c17542f38cb60bca84fc14f211d427632586aaa137075416850998dc2425e33f86c8a12b316c0b78d40a12710044d750919af20044039503f88c240fa6b5cd6b04113ac623c87d70faa3a546bc8eb0a11f1adc2914211865a197c10882f6a11b00b40178796a117399439a4d4d8c1a11f20bcc179027e3534033801d08660202844c12b00c1421e0508d6ea10b0cd407a508388c63eba6cfc2bb1b3e017a114c2290551420636681830a9140ee81d8532a0ff05bc3f08d731fb141f61c683fca0f701dc5ba82b89e4b137c79250798266017a83bc2ed048e085283ac54f0a91019604e8064a0e70d4472e5071856e0c8c15c506f850e2682147c151051d41b60a3806ca0d7158c23c5069804e3bba833cd790faa3fc2346c4f70d191ae635c8640a0c713c42329062a0cb13dc0a48e26a0c715dc2a45061826e018282fc0991f3d3f7e6bc8fdea0bb2dd415b505b888a029403350598ad611e2147c28f00d9415e2bf8488a0ab0cbc178505381da06b2828c7dd104217e281fd03f00e905660198159036601fa827c57108e5413621b8262a097410423e50498fd61f62823d04108ed4116016816500e5410e31488eaa0833bec3eb4a238dda288a81fc743104217f281ec4631ac140ee402874500e540e612e90378042044281acf8d08ed40ce17488c6a063057c05b80fca05f044c010825c9b43368402f4e2987d238a20bbc0bb02ee0432816c32d05e101960a580648e9b0a0c3a6502b8476079410a50299b36017a813cf931b7d40962a9847aa04708842cb85ba9f8b114c7e25021869609826cec45b1b39407e2298476a03b21443644f47812a00cc7478e7c8f8f3abc0188f470f8d406e22280a7051503f6272811d01f9406609a855709be3a9280bc2871add40567478e489f6f15bc23a4d9d9b0a35e40188d9d00e612ac7db501383ce0d2c13150118aee1222807c27300b940362cd900b9e961902800c3d520014026025842301ba37d27d9c0af091d3bce7d9805e80830104779500788921032802c02500b6212c403500388b21062800c57303613ffe3b68ffd8fb611d26eecddd00b53fee17489049ff300fc235842287f70cd41fd4ff788ca12227fac4531fd53fce74a87d71fe3114c7f7c60d08ed3fb62278feb8ae211d27f4c45b1b393f9e22a84749fcb04dc7f0c27500c13ea6223840a935f145c32c86ba8a8315044d5c3c90da92686225815100d924e625f8cfb097924ce309860f1a310de62288fa886d30b741bc893913560da4499493986f20d9c1b28938926b0ba4599437985be0b744d789a106f224d27e4c2df05ba3f8250fcfc917e128760a7839c833303640cc40db943e288c2648a1c81af036c06b80229fc7115403a4fe1829e0fb435b839a9fbf1f5423b4deb9aea35e422f8dea9fbb1d643ed4a4b81822812453c66105ed228e13d827919d9228645188a10992229a493c25300450f761d382b1043e0f72490c921099a248c2648926899b13342658a509243291c49084d3149536be158821f1b5d3f6e22a80769fb300c422d80789faf156423dc45108f53f56139826d04e22f8a79bc6471e6d3f467e882b89fa7115423b4fd19d6a1e0a500c2e914013f3e15c80711bfe33427e6c2b916ea35fa773cee71ae61f827e5c74b009d3f262578bf69f8f1cbc02e4fc58c0a11e27e1c4a31f693f0622987989f7f184c23c4fbd8b4210427ddc1411f1d14de0ae84ab0a6d3ee613986070bd53ede0ae85449f6b04e46df8fb39b36143a7d8cddd1bed3ebe01c84229f5b137c22887c89f5700c420d4fa98ab211d27d3c56308e93e9608c827300bd3e4674a8d791f22016a7d1c44509153e863f885109f3f119c2444f9d82a20a340354f9b9cc2208a705ce0b00c13e6627e817d0a89034627280d09f2f128c0db4f958eba1fea7c9c84b08f13e4600080729f1f10dc21a834b0222)) (q (ReplayFast.packedGroup 6 0x117486c51419c1e17ba89fc4ab02ba3e2a89ec56322423d6630284531eb144ee7eb91399eae3a8a89bc6710cda151a89ac82706ae0142094c6a902521442383c7071ab544ce1d08255073544c621c8433214e0e4c28f47f38d6e1c82394c6a90fe51c963948724a25f11643cc512d88b21f2287cc0ed21f144ae13886a91ef11e1e3b68786a25309c465b512780163c1a892c11b0361448602b91209a5f13c46974e1d850a3872891c5790a3d0bb60f3828305da086a890c4e51f81447e1b78194a23b02ec011511b860603d288cc2dd05c2086288bc44f08a2347a88ac56b1a51444e00280fc85e3083c196838f05e1444617489a4848f091c11d8316a21f12bc87a4cd181b20c5a414c271105104264108cd081bf037c0844e7182c639c2886c58d149d3a7e0ae8e9e9ce3046c73850e388d6438a73fc2711cfd12ce08b84b2a20f139488347f383621fcc28a510b8ff237bc7634f798c0e3de23d7c7af1031442600a80cca20f0474287510581b202ec35f5103889641b287bc1e721ed440602b84e520b243fe7e087d4a1fb41646e087d4a0eb1f5c40e8fc50bfa1b1483a50fb828e13dc29250f9825a06c287bc34b0506097287ac16309d214ca879c05709d220048634f8f850e05147c7806ca1e3051c877c4f7021d436602b90d8a1db3be421f50eb8292043a084c3c10212064a80ac03301124052874c131035d439e0198e0c8317047c095813918f500ee01d818aa1cb0fa41d050e38cde19c401f8428a1c304e409b8cd29f6f114c7db4b7f87d20fd45bf4b7196e211da86fc5530ad233aa86ec66f0851436e099875aa1b313a43cc50d789ca137c65550d585c60b7c088508b80c2422c1be4ed78a023b5a869c11f00b511ee2b0847aa1a31f5c81250cf9f26016a866c46d010d432e176821ca18b0fc416650b3823e03ea3f4c45d0fd136be06c80f48f8b02a43e24633864636ba2cec6330b392ff622d8bfc9cbf045c72f4ed3823a3b4a71ac0571c69370602b8dc08f8f116c3e3481b89d2206a7bec4531ef91ed608e87b49b9f181c6e74e1580a6385240fc671103d3bbe0558eee9c9300e4724419586420652840c58121013abe22d8eae914709cc4514f89878a3e223e6c4050f99125e2028496a13311048614f2381563c8a80bc3ab21313eae22d8faaa0270a0c8094f9d8142405a6dac44b1f391cee13e873a905f048c417428f88960a3a209c4490825229e19788a68727196c1c9484981ba2122481c6711b69240636388df9202237c3798902a14313dc0a18522a1370f5415c509587720aa2804c7d71fcf15c47f34eb781563ada7eec6070bf53e9e12480509f17137c2994f6782ba044a2fac5f50a693ca6350843085af02b46c440ff85b60b5c07f4eef9d4e186c127909b091d3ba60bd83e303b93ade23188a49d0b15a423c476b9d061daa145c09f08920a2a724c449014240f402685c92185365e27b81490a491f166cb804b0f8a01326cbc037006a0d5c11e80509a7705f469d434584fe0d1414e825c9a7713f40a0810c9a33137c7da4d0184f20182601c00d0ed21d2406343798aba12bc22b8532811b2dfc68c83791a76023460190bb1dde34025bfcb7f06f2350469d46518cf618ac32885c10ba93506056824f00a2186c2208f831b123a5c861865d006e3a6c69fc3390cf5335e1398c5ba0b2212c83c43799a82335c69f87d71b2e316c04883789b2f34fc3eb86051fa50de60198f6706f134fe0468c031a7e3464139808d1d6a300a69fcd4119ae02a46cb8d3f1d2a111c72480f3011a300c012840f0b62093c68082f11dd139261278d4119ae02a40284e2588aa3e9a6cbc08d1f16300a6a0c08d1806327e8208ff4912715c4829408d9126022462d80a10032115404e8cd70ae211d40468c9f013a335c0448c5b02be028400c8455013e346475b87d4924708b41034893811a327c4918da91a7e365c222817916fa42846a090950aa2224c0dc88e29b2f023464f89231b5234fc27280190ac6238c2c58e4318b6115485a8475022a1f5c72d8e909247335c49180190ae2238c2ca8d3588963a1267dc519200d248e66b808d193e11140bc90a118b6057c449819108ca12242bb81568b2f210c7ee90c682070a54773408d820604fc66b808d18b6165c00c81471a7e11547ad87df0ede431408a859501da238c49181b1013e018c0238d1913760acc4cc4933814200e42319008924f03742114103811a316c85a8cd702f2006422a81031a7e112c033809f124e24cc827492782f200640818d3f0896019c04f8d1900da13dc0468c5b216a335c22a87d51af20a546cb80771a6a05740b4810f1a82096c234843e82f302847124103811a316c85a8cd70ad611540818d411e5224cc23c87dd0faa20846bc8f29126634640468c5b08aa0a546ca8d970bf600ac69a85b519f5040e2b581691f8a115402a87d70faa35e403980111f5902360448f3f02f2350466b810300ce389422580190b221584046861f126623d2081d0b31c9202240198e7b0206249c6d350b3811205e479f843308ce019c00c8147218a16440468d190c1a187c47a4dd1852637421bcc3791a81210e22890b28d571cb442186aaa19313dc21f50c7822e34e276fc1171dbd43160a3813f1a7e15ac66b50c388c6122a860cdd90bd142fe13c805d1d2a1f5c85ec4530c0a) (ReplayFast.packedGroup 6 0x65c03d919686c7146449f435d86820cf4238862f0c7e15e47068033016212a48034341962a0c0418682dd01ea03b443c433d962a0d741b5833d0ae22a8458a8341022a0f2c6b48df686832234099811916be24fc57b433d962a0dac550835d05be0b741b188830f722d7c2b58133119e230444683a5068223e444787bb0f661e74442833c911f18e431786d90d750d0616e88c105be233c1d28aa1162a2d7c099888d0c720c241a0888f0f750d0634187b30f3a0d04442c0f702a91ee658a835d06d62a841b18883169a0b7c16e85030ae2233c46088850d06192c44887b90f75224631c8309111f1b6437086d111f5221647c86b716ca3bec3eb8e4a910715c446b4363962a0dac550835d05be0b740988883119622ec1b1836700be1cdc6f7916491072c541ae857105be0b74467835b11810dae1b58b4d06120c041fb835d162a0b7c16e888316be15ac46788c106b6235a441c35d06120c041b583f7169a2c54096888305c20c3416f82e3028e221446788cb034622440118033031d22161ae830906020dac1fb8b4d162a04b44418147061a0b7444288c11176068c44790e7031d22161b1893506b60a1444e488385be0b74442888306b6221a1b5c35d06d6251e0a8844b00cd0dae5af835d162a0b841718ec5004605140158af7016e00cc56b84551da50d7658a835d06d6250c0448ad708aa2d7c0978e0d0056112420684a11e5e2d844a38af7016e3b4a4a3c4fd028a43524a1c471241d0dae238920f162a15c41ae830906020544225893f06d613c429186b707fe0a1c8c2436b95ee2c5408b836a927f13dc86a436b96c22c54184830d15ee064c0b1893086bb2c542b88b4d06120c041fb847105be0b741ae89f914220d941b18947242226c21aec2df05ba0d744fa836d06d6250c90889ac86bb0b741ad835f06ba26a449f921180c6483e87380b0a41b09e47bf920b9ae2458a904c619182943f608e90fca40f0dcc0d8400b801600447e051bba3762faa764c5a11d92147a902c7670359480e40787f10bd2386428751d5826a4752900c6b523ff1c8438e86790d9a0c5a8fec27b23253fd674a87d71fe947ee3028fc50fba1f7c3b78821035a3a7c8a451f98b5216b47b151f783fa07e48b1504788a6411a81cc27f207147d60138c989b37366c28a51f384f632da8f8c84b203d149621c8524a1a33eb486851ef851a369a8f6c02b0831021e0c480869ea313f40c48f50a3d715ac81351e98d3614522f3c139004a014c1228e0b0e5e3a543cc87d70bcd1fce1f587f2a3cf3df47439190a3cb0d2c1cc453582c6431c27485348f5f04b417482770d461eba8f1c3ef088e15e428f871d094a1b2c32051e1804e478277ec15d1df93dee2ba8f7aa3c3181413c8c98a3bf1a848c551dd87d61c828edc27f20411ebe8ce87af0bdd476678387f0a3af04ec8eac6a90a2940e627b81492071448e35b9122a113009484451d3901e458a87acf231e8d3b4687a90c69d9f13a47678ed09fdb37dc74a87d71fd9474609c8245239f366c7cb51cd804e3f82532c55d095e299245fc2e9095e22fa87ad0f5100b1d7440251cb9b821fc27cdcf9b0bf5472631b86bca38f00a409682e9018947162578a66a38703742604093812600cc6c44a4794aa19d4523420985d208227d8c5711f6135ae09b82e91ad601828e0ce8722c500ee236803a8a6b17743ff8534a37f056c08651bd8ad6154c5ee51bb8d8e2fb28dcd05500a146de08f8c9a83c30fd42c381e0a16702dc85946b98d621ae276dc149220909067c9805c84733b6c1208239062d37560af8dd501f90c5618a830501e940e61a59038a36b0d2c08951b38f621d8a8d8c163184146be2578a6b8ab61b1c53551ad95ba2b7c3204651891e46942c186511d353a4e2bb8e929fd73a543eb8feaa0133a5480451ab82d23d228d4c33901e90fee1f883faa34f464c7438fb685a300dc12791a504fe0d141688e9b0e960fac317867aa34b19bc33585d8a3470a4c8cf421585ba0b8410a43e1853a0f84165468d82921a322f9cd7f0be63eaa24ac4950d5540de1a5902104ba10f481b464f8c9e19ec3298524a28b0b748a251a1822a043a8cfc619233d210e8208842a33f0fac16641958db606528cec6a307a60e02725c60f1c9539363628e4d0dce1bb447b519b87ea18640ec5199a1b21f528cbc2df05c209928cac69b0731464e3519176a3231a848bb465f8cbe379a8c7cd990a25200602984e910023b828c6c039084d20461218810a317180c2f251898b0a110c2915187826e006287fd0ff2179461616e82df072d460e35188fca2f7180c8bd51818c1e45c28bfcd851b7145f62bf848ea2f71a8c70d5179889e11ca8bbc6030bd545d608a8df2a2e719ac336871ea2e311545b8516f82fa05048b6c34b1cb9459e30e9166a2d71a6c8b4c6c50e39459e0578588a2cb18142f551638c0a17a28b0ced7022516262c4848ea2bf10cc2a2515d8e7e1f04757515b8cca199c2fc481789ee0524291480b8886160c40b41ed84ca07b440551598492387a5b7c11f21b22dba8abc5b50bad3c762ae910e898b131478e5155806602446be5153828643ba8a8c3ed0282076a8a7c1390d42382a8a6c11f1be5452e6c188191cc2403a84dc6112135139e2738798a293114c2fd51478bbe097a8a2c32b062d450e39c8eb2a1b3)))) (q (q (q (ReplayFast.packedGroup 6 0x37dc0148c01081e33fc84385a12036099c6c18d169ec7057c0cd87690ece3a546bc8f491a6637dc4998c00925f2ddc64e8f4d18b2057c0cd8191022e110c497878902a53d360cd8f4696ef42ec67f8b7719aa3e0c2d08ee9180204ac13c8df30c02181c3018d17011a02b42c1848e9dd302847a14697888613dc231843f00723ba47a684230d2e02ec07281129dd3110c2078e970cba166c7b14b778156050c27b84430b0a148c34d8b7916ee3b1460080251f06168424786010bca20647308ee9201e345a774cee90f89417605585898c2e1622829c27b23a1413e013805ca0970a444504d77803a0132540c3c5033129fe00f804c947b35dc8344a398df629ec37ac6fb0de91b8e36e8a7b0df628e236ec6e30dd61b7451e46f58dea2a0237dc6fb0dce29fa51cc6e30db628e253fc6f314fd410636d86e5145d40ce186863f0979404682e8074a01315748294f39825e3ce26b9c16f01a235cc7a44ff39b7e04e48e74f2fa1b604cc79787fb000239847b74fdf850e152a7e9c11f06793e4689c84749eeb03b47abc12b1b8637da7aac0891e853d4e2ac84751e773d5c7574ef5827e3bd277dc5a108253ad613d8e63826e37ca709ce9518a938360ad8e5c9bbb18346bc87d520b135a62ee8d791ba934de2348d19807210942e3804c98ab1cf43df87d70be63f4a5bac2871b4d2dce3038e7e968b11948084afb82fa236a57ac1890a912b7630990590fae2b2e6ec8e7e951b159c7e14a7980664332518c15f1e9128b602f87371bde17b2045c45f095e022c7f449f78ca63cea37fc6f3223d1be6175879304651ba637c86e9145a1bac53c46e98dd21bfc51f46f98df61be43718a3092872ffc0918bc491f7393447d447d8c1a36547af847c9183020c1e280808d0f3c3c027453f8d0e0cfa29cc53f0a7210fa24fc49f01c202fa3dcc6530cf5179e0139170824b179c46085e70c0a0b8416f82e308aa3f4c3eb87d51d2a35e43dc88c51f0201cc149815d232e097421e826704fe044c02f8b37024a2bd23dcc7b905260b8416f827d04b91ee67e987d51af2115417082e30f7201d22f3c6050bcd134606684d10189179e13c802722e2030c054824f1b8e2b74201844f0bce2ba422389431d56453456549b1807e11ac2124085823e021248fc4fd05be0b8c48f49ad8fba407a4b3c02b16e5250e0a1893e927b112409f8066923f05f408943658aa63462085ceb50fad030e87383650186247c0858295150d042e061893d159e09cc4a187d71d2a017c7d2811502162b2a4a1c0c3127a184c72a8ace927b247c14a80c2923f030c15588bb04ce184c48f893d159e3e040009170927b15c449e8d4d018524f6820891f8186184c1b28a93150e115444780771af21f54827488f950e057c447491b8dae1c5a465cff300bd0d9606182ab11960d9248cc1171125232e7068287006622ee185830905c20b7c154825c908722ec465836711b90d96061836505560c24706844906160b8416f891910f200cc154825d04ce184c31e86390c5e18fc42182951d5646b469b8d829233030c3098e0d005600cc56d82951f0124265ba882890870f3c7e743658186184c06190e7159e21e458f834188aa3f7c41f40c381860d04421836512123c2c543490986ca18f431f862f0c7221e48d689090fae3dd2484c3651d2a3dfc460c88315a90d9622a88c106ca057c08c8fe70fae3e443ea436586ca2304804890900be0454085436591821154133827b04f20d9457a8b37021605244898b44922b057444949138c0a47aa484cf7f15ea0d94144826715f604c402f48c19e162302464ce13022508260148208851b0a340ab48c191821154546888f021604544848d79119124263b38892912322443ea90b0920f115402a87a4919f112c76648c182be115446088c980e623160158e0c918335e42b88f58912335e46ba8dd4911f057416f82e3150e2a340b4811309fa2b0a085c309061a0b7c171810b1ea64352446cf550e5d210e4218f0b0185221635490329087030c4218a92910709f41b24843849e0dac589851b804e42fa1b5c2e105ba398a1b2c24304290d0604980c285830b041cc433d804a37720d0c58d11c5030e58a834116c20d948738b1510f22d4c1a08b6103420cf42a78309061a0b7c1718ad7032e05a40188f490e7a396c2ee836b218e315457b80c3022643c426e850f16bd0dae16f82e3022a045c0858af686cb210c5504363828e24fa1a0c34116be2c5431783010c7e0c3425480f5094603b448f435d82ba39ca1a0c33d162a0c24180857907fe2d9407681a1067a2c54180830d01ea153c16f82dd06822d341ae839b02a22a84307904a86bb146c49f8af7022e24221a0c2df05ba0f4c489891912360d9428d890683430d045b2830906020ffc16e81a106b906960a4893e83430d04184830107fe2c5416e894313ee2d9417082dd05c602240118ad70086245417082e30046115401583d3169a06940d080731af21f5416e90b1127a05445af435d91760b7431c862f06120c0433d88c50dce1b444644341868211c41ae8e0d200e00cc058435d86ba2d841a0833d162a0c2418682dd09420dac5af836315ee064c0b1896690f300e4706436b962a21e408a811d06d62bda43ccb61162a0b8417190e715ae3cbc3dcc02b00450dae184830d05be0b8c86a810b087a) (ReplayFast.packedGroup 6 0x3a4480384a1091614fc64a80b7216a052c04681150892027403487f51d060a143aa8cf68a6b122c29f8c951b5234ac04e88551e4634b46288ddb08be05bc01c85511a4212bc06888051f15122e29a8d2709162fe464f8ccc8a6b14d4695875d168a34b4666848b17f204ac3ae8f8321ea3a5c8e78c5101da34840188f088a6b128c666848b17f204ac29a8d271bee15ac7b845358a0614d2386c15d236914d6220848b17f233347c1870d0819122e912875d1d8a1124803848b0eba369c9128f830c0243d462889331a42116c80384a10b423b1408a8267199a170c2e78051109236446958f43168a146464a8d2d14ca02dc2ae85350bee41fa6c8c40300aa159c2f4880f102a44bc6cc84e523aa414a245c48f091614646c852259a4e1d747628ccd200e15c4912922d8b2a238a912c51911c548762d08dd5a3823f123aecccd244a349c3ae8089193e2fe24a4d0b717f11d763ae8d2b199a489405884491a4e103c80384a10b4215c4076882b19ee00a42248fc50fae37643a491631dbe099c8368c948ebb48946938ccd0ae203b40588c510a0604bc251859508aa42c46fd89490fae1dbc3a2875d00c6396c0d88dd51376145464a837324394896666922508823e0c050840d17f21c3632e8d2b1b7e1cd46cc876d0e663a0c01284a1025e2d945b3870d01da159c25480b3016e033c28a81ad036218ec64a815d06de45841a5808ca45705a48045225814248946668bf9004a04ac6fb87331d06110404a840d18a203b425080c7001a3c2469692298aee489e2328486a44b3e0c24084411d2e2d945b384a5094e16a4781cdfd07de3c0a911c2791be5488605b8121018d487e05b80d10fc2057473e8c50a43b0514046521b888a2df2829cc951f1e0232770c0ed1dbd1406281811521ea3a5c62884a11e5e33347cb87f11aea3b8464a81411a56414c04644ff8a0213fc6fe5219824604bc09c8c95199a14fc5fc5217893a126c0884a758d5229d253dc3a914f536b619682f290b3199c19182211b590f7e1e3885887b70eb46db42fb87be0bec1ed521586aa07b2909c43908761a6253dc3d71b923cda37dc6e314f61bec51d5211814202b4907cfd511462fba8e7c039049601346d991ad8b8e46328a7ceff1ebe11ea8a4c44921bf022403350db8072013a398ce430e61434e22290da8f1311043c446e38d8a1b8a820c6e720813e2601290d282b302240ac43e184fe0f826e7c56b21bd24f62308dce8a7f027449e43af875e14fa5a2c443168920b6873882c9e2f03647c440e181c23c5a591c0c3164520e60148838a0a311748284ef9887a3be286ac691087d415e09f905a9dcf02dc0918ee69f230f547e64ef38ace3bca7bdce9301093a462b18e909ea71034207865d095137762278ddd107d38ae22a8f529a7b15647c84d3388be01546bc879900223bfa68bc605229133fe22e8fdc98b3100c897484b90963892600cc8b0126307a42ac44101562df2398c0910e6102160428cff1a2e215482b8c00810b021400c8855180233fc68b809318b234cc01291709a670214302801899ff021400c845310aa3004029860d1a66100c7158f7b004e33fc4158d3d08ee1f5c74a8dd9225a017c2838fb89ef7021400c8855180218346998c991c5721541398c009a6734cc66a8855180209cc6998039010a006430682ab08a6014c67f829120d2009c39b8e951cc2386c6f787d722c63f142d0840f082210cc2238425084634f46d98505009e1f4c2e4886299ab00e412485b1009e1c0e207841108661c0a42ac85518b2022404284490032024c68b860d193b103c491ce770b9e239a42ac449193a345c14a80850032183442a826719aa35e43f68d95107e4524007802b000234cc2da8285081e103467f85a1084e360c6d98813009e1dd44914cd58faa42f264ec28110ab021400c845321aa33548a78d3d089601a4036809f022a051c68b8c9d016e057c42a873d0e8635e42ee88210faa03ec2598dcf1ef613b41d78e2aa29f435466a80850032181422990590fae1f543a48d791b4e027c68b8d95000245360069139825e1c3286ac09d1b4d35a63eb8d690fa924c60af8930a0af09e439d8cfe8f371e6c6c14ddb82f23e0c026804b0392173c2474d8d9b0624be6ed883e8b1f3e0c2318d18810b24bc86a8d8d180211042c7826d20ae205440c8d990eca0214046861721b7028424540859b1a300480384a1010a34f422086a121b61224762854f223f045428a50db9b1a30042c780a5011e335462c8295213543566c68c010b1e119c2318c591a6620fc39e8dd920ad43361429086a0af163c85d8d6519fe168479e501b87aa02327b1c40f0b4217b26c6c4410b1e0aac20785a1217633fc4518d8d20d1163e68b80ad0b1e24be85d8cfe8b1f355c6008279004e021469e892f19aa04cc030872f1b0a35e42c7861d08824264699848b08ce31642f988e69a8300dc01a805123523a6a2c7c92f19aa021469e808d0c5215b4350858f11f12de6220848a8c5718ec31584a896ef09e4301914e925f2de48b38d40810b24bc66a8da91802009475b8d3316ee327487a8c591ec6345c41f80850e793d8e4978cd50156161482b4f4d88c22152497cb77193a3d3462c815f01da045c7b181ad0a9e02dc221892f089a118c6998a3100621cf439f8e951bb21d243e08db9018e)) (q (ReplayFast.packedGroup 6 0x22c68a8b51169a1a5a0a9c57d010a054c863457d811634540bb8b4482a70de45f7811901ee022c68a844703361d5c7418153004a03b405b857d018e058c2508f7a8afb1d5c741837917de046407b808b1a2a111c0cd802501da02dc0a980c709423a4c0428d750ece40221bcc08b1a2a111c0bb8ec5028e322c2be8949010a058c27490c70bba1ffc1bc8d1108c63a5c28c84888afb022c68a81771d8a051c64580190ae215f4623815f08aa3ffc48c457d803215c40458d1502ee3b140a38c8b088e20b4688844f0afa02145078805221d15f60bb8da701163454278846d1f0e095c73d422382f2421c08a826722821452045c08b010a088c00c846502ee163c244857d011a1a8428190428b1f088c22080188117088c00c81770116163c688408b8f56311c0b4855709be022a3d5c22321ea0062111c19b02ee1eac762850302ae04541118c47105a3cfc04291171eb61f5c72d8f968f5742dc5f743b19afa16c41248411003e429c10c42238f56344409784550ad62d3c5a590b1067a1f5c3ea87d90fbe2fbc72d8d791b0a1fac3b79007094214547a48d7f0762115482280ed044606c23d5c039033605dc125804d01d20cdc3d5808508d2249c07a47ab825e15ac26f81691eae06b45f78769200e396c5b545f582d2137c22a856b0e7a1f5c3ff80770bea41620bbc1771a2a22a43eb8e950f5602746df8bee8f5705dc68a87cb0032158c3d58c4708aa22a43ef876f0fb21fac3ea8d851af21f5c72d8b4f1696330c0589045094604bc7cb80ed1126145404281b102ce401c6b2865d095212641118d1108d23eba111cd7f1f56136c11186f3064e36023e5c0a101561f2c66148a98f56311c4548cc3015600640bb8e251a2922a645487cb97de05dc68a87ab188e066c0588e9709423cbc04287cb08ca3e0c2d0844102662d445a6815b1b7e1cdc6f781e71e96477c2d5808d093a159c076857d0046010c48648a98f56311c0bb8d15014242c400c47cb99da066c3d58c4702ee345402c8133004e02c47b78f8308821cdc39a85a11d2e37bc6cc84a11e5e021423281771a2a48447a0808d0afa1f2c24347ab81122fbc0bb8d151f1a024404481771a2a025400c8cc30ad62fbc3d5842b1f851eae04a80190122330c0bb8f5b1a291a462be87aa8d1f1a8445441b5a38242f20bbc1b5010a05dc5f7868f0032112c2ac8d650b423754133854b20da05346458597198506d60bb8bef036a34443488da9198616840bb8bef0d1e00640448c470062112c85e87d70faa37642ee8d7922c6397c133906d19151a460bb8bef0896103a0dac17717de35940bb8bef0d1e00645b29007094a13c42258b51169a129c234843f036a166c6618ef90c8215c40a386911f8a322c2a487df02ba1dbc48c4b6582ee2fbc347801919f6153c2a582671f8a1f5c6ec8e3722c51a3e0bb80a117dd05de02c844702ee02ac04a8f83081a330c62384a1094e1294012812b01da1a3c0428a6582d23c2460190088d1f111c5a88b4d09e21194806843e82ef2fbc00c8b51169a111c5b2809114ca311c04284551c561564688840f081a00e425384a5067a045408f8c8b09ee05dc2ce84bd0c8246342e390db03a606ec291868f22a52d965f78019198602c409580ed16ca2d9e7f68d1096cb15c44d885b523f529960488c4708aa2994688846909e2111c5a88b4d081e103425384a51f0e06d62bd84f10876166c77c8641036a1a442a44a65804a111c0488c471c5600c40428a2f1916050c0be8de11cba1a3c2238b51169a103c20684a5217e16ac6764a2f9ed63f4a507c0891eaa019c64581151a7125262bb84650f11241e3e38c46912311540af8ed300e6005c483873c90030224034475d82d23d32107c20f1b591d5634886ce8d1315ac7458f5a8417482c02f42058d9a0f142a440078416001c1024535941e0d6c5174501a31e205220fc3a5074e22b2073c9030046107c07384c089171154448444d9f823d620e1c48b0d1214046958447081a12940e18d271d6e12ec2c2840f0156123c2e6892101e622946908403089a3c8c6288d2d0a6a2fe45b28b670b9e20040268d77192a1d2c0bd88da8387140469586891a5a070c69084af088e103425284bb08e2187c3028a4883871a242808d2b088e103425384a5081e14d45fc802509162d945b38731007231442ce83ef0c82473c0e18755231a171c86d81c503a6148c34d86b1011a04dc13d86051c151d5669685011a561564228853517f2122c255890311b632540b78ece838700e40e181bb21b617442e3892101ca24e2344c5011a56111c20684a1081e14d45fc80250916390c42a8c511a4e1154344875502ba05f464a80b7023e3e2439787331af23a0c7a48073018e348401580e908d210942e3804e8eab14d45fc848b1c86314442a8d270a0234ac278857b0a92151c23480e11a42236c62a8c951d2a3e22344cb6716ca14046958447081a129424588551a4e103c2d0853517f220ac6fe8cf70d12181413c91751bc114063aa8c950a6a2fe490c850309161d7469388551e463e0c74b8d2d18a2197426f845f0aa23e5c25485010fe2127424d84990fca04340ae8533095e420c690475d8a6a25223aac53517f213943aa8d270ac63f0a3aad21909162154696921f1f2a3e5a29ac48b1b5242d429f8d2b022a325427285351a4e) (ReplayFast.packedGroup 6 0x30c59f82791565028e30c804304ce08cc05180c28467069402182670c7218bc17082df05ba2cfc13b801904ba0b0c16283991b6a1aea111c22304f209ec59b40a38146369a111ca9b04ee2a9a0cac3e903290696021826705c20b7c0d241958c7218bc16f82dd07320e5c0a786ba8087010c0498194842b16848b141958086186c0ca8043042a2acc1408043032a0854559809f05c20b7c8268068842b0654021821511062cfa10ac0430c020b8416f82dd004e085400c827f04ba0b0c5b24215804e010c3008e1b0d4618645d241a5842a0afc12e41958086049406180431d7e18040218619158e390406182df05ba37648b291930d362a9c1f4827f073105de7db85a1238104fe3508e591f71026604c846702ed010e873813f0c2e0b7c170830b06120aa41328437087622ec0218ad700aa118449a813f0c02070c43c8b531f060dac20685a1166612840ca8b5f0d4246444698819162a39842b68f7f04462a820cacf830b421e2455082911be6069408f8af68087010c09f85c31f05034e15c86e11279010e49a830b06120aa409f86010c720b8416f81950652185c368826501a62bc456a804300a2028454381fba09e1cdc6f781f1947a360a021c43705c20b8c0f884910086008a0f8c6170c7212140f8840d135e235447586e111bd034e21e8437061218e4368830b0552034a0f8c62f060219ea069c29500aa40f416982df05ba0fe44578051115622d445688b71132215c191841f06b6199c11083af0f421dec8468797046636540fd81f10e7a006c069840d109222ca1fcc29505be0b8c05080ab07f23d3441f815d163e044c0af8afe87f31cf43a18e951bfe0ae41fc83d51692413c56343f99626413c5494329827e24d4185830905520c0430b83ff015601440ea8491232d065609f8935223225040f7830b06120aa431c862f06020b7c16e86170b9a0fe435e8195065226044e889d913be278418e864b0f950ca616f82dd06520c8c37c89d713ba27cc4f8835b0c8e1dfa37cc32305be0b7437f89ef13b6275411083610c961be237fc2df05ba1bcc37f808d06c2273a194c97f13061bfc4c24195832a0ac44c3829515b5065618486390da20b7c16e8195147e27fc5208a15146a265c19486430f970d9c3bfc2210df106560ca877f0bee28ca3bfc21f05be0b743bf89fb14260c7432583670df11dfe32187cb0db61dfc41e90a4832b0b7c16e8989131e264c4ca83670329250649a8283042924d609f85cf1f050d8e14a8461202104fe09f85cf06c5243e31f862f09510d8e185830921ce103c1548437232d04fe09f83630186439c85e87d70faa3a546bc890e8a5b114c40787ed22b620643b28d79052a24f46ca8077057241c41d5800b0a5a4234342901c921f219c7598a87118a365233fc45322b635e414a893d1b2a01dc15c90710cfe0eac005852d211a40721b1c98d027e0c2c18482e105ba01bc1548935172a0d8c59f82190b4221e46c1892f17050d8e14a806f06120c0418681ef128236a41b18b2301ea2c0c0c780ed02be243a4a0c06f10f2253a49ac13f0a060a54037836b10f22e0c4a7883f141e1cf42d08f3090cf2d4480348658b4236321b4c5631f89053673f8def135904fe3008b590c3e2d9c1ac86390c5e0b7409f814d16be1b04354813b12820dac49a414d818636a449f8af702420d6455080251c161a6c5b58368827f18045ac861f16ce04fc0a68b5e827f0d6406186390c5e0b7428186a90d82459440788191cc20914550813f15ee44844338865050a24d25b3cb590186022c7e483ed16be2fbc08a814b02822a8457b84e516ce09125f7cb5905be0b741cd83970d36459440c8e61050e0914550414d822a2d64061814d154200948f8806096d70dac1484b678e6a36647484b65a32a386a4c6d0e715c5261e16f82dd131a0b7c16e836106de261a5a8c62f0c7e36a42544b4f8c5e18fc803878909512d2e2279142947b16847c1478982f233ec3c44a0f8c5e18fc2548412923f052c76248d3880617ac40790b90f322d84272891f15ed231e463835b11a5257e7438fbe929f2d645598b83167e28f4571476799961d9c66449498b9e29fa4a1c94f12ae14244af418b831622a45e5811717b524c63508bf8924f18d4254490d9af21d1a483c11d126122a60978dc48d870094361489f87760ee403f423b84e609b45f441e5847607921f9c3f3009920162b28551182d1b0e09c8dbf0d86033a03fc03300fd1f2e194821f04651eae01082648ecf155c2a98cc68a4b10cc29247578ab23822398c433086a15220f2c1e5042d163e2c78731027246da398c58f12851a5e21984248b1f04dc0908dcc8afb022441643b188ca15fc0bbc4410911022e1d8808b02ee15f21d8c17704920ec4028457d8522483c44f4417a242474a045c08b198611246d48177082e344401c8f53081a103c02684992359105e20b8c470116330c6d48d150a7e322c272805702ee3b1408a840308b635cc042885500323cd474844178116330c6d48d150a7e322c27281771d8a04542248e430e623c8c0428d11003212bc22b85531d221fc46cc8d850fca1f6c20b85310be240921bcc15f1bd648120a9cd37239d022e1bc8bef011600645b3837917de022c00c8153188e11547d8415382ee20b2045c57d010a022c68890f5120d022e0a98c8b0afa))) (q (q (ReplayFast.packedGroup 6 0x2a446f8e4d0af6153c36e824f1166114c23c87d71d2a01741338a1d077e0b2a459c0a912022c343e248af8dbe163c0128447081e168445748b19f2641a2457c61304e622b66f8900e8b3b111c20684a5094e103c01c843909ea215c43c859d0c811b7e08f8025025608542c781250dbe307422a81370116045457c88ab1056153c2c38c7f03863dfc3078f929157111c207840d0b5216b425283ef0d72148a36fc0331c86024464984510ca632342ac84af1bbe09e463f81e70046127c470458f8132047c09c8ca90b1e324430686de8b1f04e408f812b042a01642c78b0b1612220e054824f07c21f1236fc139023e04ac10a809919520094139900f0e6e1cbc74a8def1bfe20843eb86df100e328a36fcb070ca6308c8b2893d1a9a1b7c33f40998272220c08f8099192204ac10a80590b1e09fc77740998272220c08f812b042a02ac5858b09013215fc6578f831d2e1004315865d0c8212648418da5194502661398099184602ac759872f1af211042448463107e328a44ccd790f3200446ca4883888604ac08f82150b0a04dc08a80ab20be229421c8ea911064622447c4af0ab61b1c5234883891e186c02188831f0612942d085a90dae022c57c86b89107307c56686b123f23e0a433c3ef21d9215e338866f084120b634d8fb88b3f42b480744f3888e13cc27a8dfd0816129c21c843d07de16f42cf801f0849207e01284530f9718341398b70832f0c1c18181968dc31b844da86db13651b8637386e113911f0e4e689b70de6272a10dc28503ce086c70e478d8b9e01323c4c4df0d423bda036c44b00d908be10f82b1045d10c626f845d08611dfe278909e8dff11540398f5f21611be627e91be8daf09cc6c1880f103235e47308d950002403a35ec26d011519562a78dd48ca70244416463d86a20a744644639888e211446d840d093a37f22f8ce8d1f7d15b665f8553204d155623284f9087d123624689610dda2562246c6e70dfa257210dc7c3043508562aa848d042a31cc723826d18e11556246821518e609cc5df41939182064a246c48d18e2391c2468c71177e085463990bb105631e40c588ca8a53137c76386a10aaa3db440a44c3852a184c40788191bde14b43f687650fba24f415c86ed1f8912362468bbf0892103c2d09007098631dc201821518e6181c22c856d183202247a38e77006631e42e785c7009640548b1886b103e11b44078def1f82292463e87dd0a5211ca2b6c48d177e112420785a1098631dc018821518e60a54303883f1f021cf43a18c791bb237fc7ce80a1210e17bc15c8c75116209541b088cc898712345df821518e635942d08e4918f2458c7438ff0891b009c10a8c73091a31e483487371d2a37bc3eb8d831a9a1684422856318f5123610a8c73072f3e0c145c5a122950856785839718f20a2c6388bbf004e09e402e87371bde123410a8844891b024c60c839718f22efc1458c7104f2009c22a8c7b0ac6377a146c09f0519107e06b80f485170a2c5df839718f242dc4158c7a87ff04dc19e43f987d61c62146cda7051a3b121cbc39715e602b430d824f1a8236221cbc61b015a426211cc0bb04710cc616a83a90f1a0cc21b5c1bd1b5d06760ce8f8486bb0f1476a435b878a3342198c64b06de0baa194c6531a7d0c3632a8ed88617195419882f685c3126449c42df81d20142169c6a922c90b462508efa858b118c24342c3858600dc01a91348587012c026823f06ad0afe0538fa284bb11843e9412580d6026e04d825d024a0094441824f167e09e415f8051058a03a400c82e9026e01843998e83018a033c00a84a11f7a35aa15fc09b04ba04944418b3f04f2093c0498ae306020c3416f82e30152413c59180f50e5e436c02782bf1af235d45c1802b173a3d2472f82c2858b010c18082e11b1221e4168412581260492161c35d16050afe6bc88c51dfd097602180ad21323a5c02180ad0c5e0c2c180863f049e194425442338afe1232111c5b51a2d0496092809a800f1684003409b84463c2c55980ad04463c2c0218ab30882026c12e9229158618f431c830b061218fc1869099091e2aac26185c10dae16145498197111e08ca04dc09b1b2509761118f0b15661104487840c846712bc4bc897b0be225da111c0c310ce220c54d824f0c0a010c16e8a0513360ba40fc8aa704fe26f2035c06b166609241b5406b90f22d4c185830905c20b7c171806b0e7a1f5c8738ad7055200c47a4822302ba2c54132843d02262bdc0b78b6110aa42f45ac4195815645f2035c06b21ce2b5a035cdd91d2a01ac133804306160c2417082df05ba01bc15482650876413c5508287169a06545a78b590c0a4594461836711a10656050809d0329088e22d82df05c63bfc0398a3115ee05747398b60834b1b8c51c8a408147180c0e1408f888648a2035d0e71175010e02182670146023c11181a5166609e413b8aa10116111403588ba8447028c0478223034a2cca111c08f01462d64061804304ce09e413b8aa10116052c8c283ed0c3d023e11181a50146010c13382e105be09b41388a9b166e22ec131843700d62cfc03280c280d7028c02182670c7218bc184830105be0b7430b808f00d605440a586bb07fe0e62111c27300850696021826705c20b741b585cf043506560618b588147186c0d2804304ce18640518223032a) (ReplayFast.packedGroup 6 0x178e22b8f1c874f00941d3459b88ca1a421b5c33506d515162218e928a57029490d450b877a1c1a273c60520e9134e8b991fe899f00945b744838c0a44021fbc0a51bb50f6613a8d6a878f469474d43c58c021bd21d3c27b22f50e4e22e84e6871f100c8964105863a041217ec16f042908de1438d66846308dc17e823087170f246ad438782ba35ea1c2c4e518b10e0e2a78d9c86e3198417c43238ad60c8a1b6cd6920b1080e00a820286bf052c82d423d847a43121adc7c7180d0b8e21a84f91ea5089e79d8fd6817f2f240918c0c804302fc2bd81c9037e089c1b68437086a10cc0109073093e0d6c2a640bf85c603c41af843308d210341b680e1093a02fc0be9153226e151c34a863886bf0b8c078835f081e10341b684a7093a13c47c380bf1c5a166c0a1886686bf008421b835f03061cc41adc3c306b50d7e717843505c600741ab835f0376151407085bf08490d7e71782e30585089e171801d01e203cc2bd81d3009a089c1af836d086610d42a68d6101c10db6207840d0cba3b921afc2e303a619b4161435b878e0992182c9bb137213244df42f389e2129c25286e085e318b48e442dd89ca048c74842b5a0ce20fa0d9c30505ea40aa0d1c1b3025a068a159c7ab02210ab68038d65094216848a08512846b181c1398363052a00046d1422f889e13548248474842737643d1421188b21ef2107cdc90a5507460e88c96841b181c296916483b7079c1419076836743840d1813b17b5069e6648563198d068e0d1812b025e2ffa0d1d0e117a9067601a911c820f13f42368af4820b192c0fc82eb0f260ab206cc7131a7d03563878628808f2984512832701b2281c023883b0efa035408389c1020a0d640ce8a6306ea0d844a68a1705e241544ce81ef045e076a0cec32f06b20c9c1c9820f05e625344ce81ef06be08d2082c1071382036450380d514c229540ce8391214e04120cec1071382298406c8a07008e20d43fe8a2514aa1bf4531871b0c8602341c1838f142e253428590a8820f035453080d9140e011c41e872b10661e745128a550dfa0c9c083819d14c61c6c04681a3129a0e1450b83a51b6d068e0d382fb0566178c4ce821114ad0676083832f05ba0e4c4a681a7033a0f6417d8973074e0e9415989e9142e2674476835b070e06ec58d410786e60dc45318393129903567108a54808f29541fb8a2514aa1bf42678a450cc20cbc45390a706b2011c4ce86450426295c4e0820d056613243af841f149a06ec0e284991b6603543988de1095104162678a44808f011c47640d994c2289452a86fd1e6e29845128a5509a624a41b686470dfa0c9c41a883d0f1e1cac17580d9129a069c1ec83a7074a27a450b88ed008e26740fc838a81b320f43958a6109a624a41b686fd064e041c2958d5d05f60f5c3dd89e912e6066c1d18a1701b20412083ca61064e191c1b688350f1e0bac41e872b09a624a437e82ab0366066c0d188ed12e6011c06c899d056a0ac40fc8a5f13d227041e2807b1e2e018c058818f08ca120c083899083673e141ec897307460e9c1d281b301b227a450b8105820a063c03d88ec86db0db41b7894d0c9a298a3e1c51d1b6119362678a450992147432c864c8427133c3228a4514ae084c453475f8992293402680391091083e1c8820e87ef134c4944333838e325a163c333058e0fda326c4a909322932295c3a707ad0e2e12a89c0846b08bc50b81db84aa27a207cc221046903564a683cb0a9e066c4b981db07521f0c526852b01aa132453083290db20bec3db87b30f221d7c0b880f9142e0e2c1c389c1140e0b543268a570ba217144ce885914b11f0e32c88491b6612642348e5109510ab615690a28e731ce402f474b9462243476f46f3804e3f92370cf4b1ce917d602a8fad0be90c8e22a8d6908f1087e1d3821f06463c3236ec3cf0262367a2c7cdf11efd122605b90ae87eb1b843e143e3887210d424443bf8ad2257c763435b844a0d6a120c4550481047e2c3908e813302641df811f07c6323c2c78025088e103c2d0827322950f8e09b8099077e00642c7812b023e08541f48b0516060454223840f0de63a9c41587c5081a16a42d688a7094a19041a4c34907350efe09b811f025608542c788af0152024c1fa824b077e2bf45668b011c5238ac2bd8b0c877f04ac08f8215115e045409b858f055604941df83e30e950fd608a8137023e04ac10a858f115e0aac09283bf07c60fd41df8137023e04ac10a858f115e0454155812507c6375c22380a907d222cc3368b0f0ade1b7447d48b3915e0aac09283bf0b1e0454379474b87ea1bce22388ab0dbb145c20643f585563004046860f08aa15bc23c87d71d2a3dfc37943e38152161c0f086b707ea077407983e3078a466a1f1cafd0e960a7a1dfc115026e047c09582150b1e22bc155812507c60efc054858703ba078404984471bc22a048cd43bf822a047c09582150b1e22bc0548093077e309c2238de1196638ac653840d239e103a1dfc137023e04ac10a858f115e0aac09283e3004a1b741df43e387d20f8c57e87c48dbb045409b811f0256085445780250ade1b7476e826721ca09e4379c73b19011b762298dde877f0efc22980a90ade1b742bd8dbb0152093c0ec82cb0c02099c12046dd91f223dc37988d6877f02a446f8e4d0af60efc4808084877f)) (q (ReplayFast.packedGroup 6 0xd640978fc50fae1f543ec87df1cb635e43f5876f0a2a3d046bf80ed09b6083c0d849398ad61af46ea448b891615ac80384a1127237747c7897b0fb747546cc87db1f8925ee785808a92730a346ee8c7e807707d449c8449019615ac2278471081e00ec4bf897b200e1284224844f0d133b347c7808b0d5204d4344497b8b4225ea4bfc449081e1684227840312f60a342418c1c92f715ac4bbc6131f7e09b486087d692731124065856b089e11c401d897712723b3461c493995ba24e24bbd007094215ac60d811d09ca17c41468c3892e719e420f4961a03236643ed8f5a92733e3c61d403b811200cc471858d007637d20fac0cb1272112420785a112c23b344b990070942253413386bd0a963e3c08a8c91146200a45fe80b70e7a07d43a480cc92e72584224840f0b4209b46c64961856a257e7858cf2819f00a413480ce927324d4224840f1d9a257c49c8c4c92bf11244acc0cb081e16844a7c26d129b15c46ea4941802a082249cc605124702244914935988202240498cf30c26112464e49298d521124803840f121f12842d08e9d23a9243626f8f4f23551d462b584a301da37ec3a8800485a709dc16949098d7a0b4c04549018e16153247dc00b1d45033e09680ce91f320fc14a890891ef0f3c89248df81d2236a173c2e714f5236e174800491af0f3c87c48c580523b8245ac3cf20351e9613482e90d4a0e020b8c0570f49032e45a817101962f5c41588451972168490648b582e2336c2b180cb02e22f5c45a8fc50fae1cec74a8f7f197122d60b88cc5019605c440f8bd68f1f11b401980c308e208b4128823f056e3c6c149878f010120ce1a79212868315646ef4219849e16c410b841104320a2485341718682024c06581710e7620cc45a88450b42181490680250062113c64c8a2f200a3e04133827b042a04541499037196d22d685b91e1197920ce4198c28892709fc8cf41718682024c22784030196030c54b8bad00aa00c43028e2b217a3e043eb87d505260a646ec838f1af2361439d8f490832106c5e884b1092616dc0b88bdb088e211420685a10b5a16a425291630c8239b4133883b069a09820b8c73b17a22a4454a8563227a138c45a8dd502e216948d948b584ce20ec302824f233e2f7c7be86a10fae1f546ec91210bca08542d09021086e103a3e4c66f0cd6175a1a0c341116a146c65a882b0f9122de2d89158916b20941a048b38c1a47d23dec2730c1a450a282c5b1049235f47d38a7f1e1e139e197841e8683032c5e9861309ce0d045d644e7819614145e985b1049220ac27387bc8a0b032c5e986131522113c2018bd104da22cc5d68055107e1bac261873d1af216848b287d5108a3efc2828bda9167032c0198bd317a209b43098a970806030c85e87d70fba1f646ec8dff0fd6458c2d0840f082221142198bdb227a085431588b3100708b411f8251056e3a8440148b3819621145ed856308221284019804f01d208bc26d84af0ce62f742eb81891ab229e2273c613089e100c5ed8e7f101e37bc6ec91210fba08547df86f108da13f40c484e7052629e2412c61304e62d2a0a6d02d2371032e0a68d570195201e17c88bc899b129c2d68412829b027c065c14d20de032c0a6844b011642f43eb8e47081e376465a85a104ee458a065c14d20de053422588670196333c61782710c262c7445b40cb9c8e05342258807104a235c138860d0062103c80385a10b5a128417c883f0e7a1cfc3a487730f820ba4014820908fa28147f480150a9e173426680ca904b183465b8b111175201e0a68867089630b413890bd0fae376420bceab1b0505360a68417199218146628403100e20943ea4417882e053234ac5630be1105e229860d1166105c02a88b5118a226220bc867185e1a5420184491c8e103c61485a104da105a462c4e50d2922ce43388b2829b053422484711c8e103c65a85a10d7a069c6ea414d8c1a053446d8b1d199e231466d48db856a053246bc4490c1a2c64723840f196e1684469c26d0dd5053630688671866053461648cd9e420332465c00f1b2922ce22988b319b523264de80631295231673f8271098522ee13888b7881e168437548b58faa41aa459cc33107e3d7c7f748af8c2639fc6f787dd20d5219e0448da701af00cc0258df51d1e035c129807e90b3112c400846d1e2920f63fa8e83000920ee13c827717a920ce28d8bac904b448434a46f1a37a2f6a10dc6f1051e16c410d47c9a16e33223dece1f17a91c8e09e8ea4843b05740c480d1042907a610b821d03d21984320432d812201fa16cc2d905b61c8a17bc661065a0bda3ddce8322111d4e32e87528743420c81e8f831d2e171c6d990da819f0ba488482088193146428b83a0800b033c00280c88f5700c422d8ed3000a3c123c9cf5f0eb91e3e72780b08eff111c23682f28ebf00943af477d89e20b8a3afc09900c11516221854508ca0bca398c3ed0e411c1e08680988d7b09dc35e46f5826209ec02f46eb898617a2193c643064d1a567c78214864f0c9c3318825202d1a46018903a8d070c1c71e464d980e3eac5dc4647904e176a107c643064e083c33145058a0a1f2204bc3a5012e0cfa322c66b0cda1c62112c22521290cfe34183a506c20cfa31ccbdb0d522f521ecc02907b110f621e8f76823f053c08f45798af21dfa1e2c6eb0789) (ReplayFast.packedGroup 6 0x15c42a344778d9637f2128c059082a0b6429f801a8437054486f401b84a2086c20a847700b2006a23bcda904a3016420a82d9013a369c142825108ee257c04e8da7050a094423b82b5126911de04e90b50296112412881ef08ee175c64d4477813a42d40a5844908ee3b340f784490bae022a23bc0b7013a42d40a5811504a2113c30984770fae1f543a487731b0a131c15a815918ad131e014844905d2176406680c5045a03a426391ed0091094602c841505b23afc72382508beb15ac06545d984d20ba43e7425180b2105416c85d9013a112448f808b04a2175c63f45e382963f7a2ecc059082a0b6415a8251013a112448f81591836175c60f4251889e0b720acc03321ce0274224840f0b5a401c73b804b0952094407881590c6a395a16ec5631ffa0b722ebc40f05d216b4403454d8c323d8229cc44f1a79021e236808685b300ec20180cb05b2391c29c80310a9a15ac4488ddd0bea3f143ea8d791afe3d24149815d0e7611c40588bf7178635f487b801d0df1153629c860500623e0414a873b17e914e62278403177215ac2418fc50b622eac3eb8e5b081e104421b84a123aa13ae8098bb285a307cc16891d489b70c342eb447d83ce076c1e9d0f7033a395a16cc03b051b16c401982490822013c117ce1f214e3a020f9c6a90bc900ee065803b00361814227857108ea1f74410915b0fb21fac3ea8d851af21f5c6ec840301860a340f9805500621f1c5188fe91f560e3c25685b7088e18142b88503081e10342d084a10bca1a043e8802901da0b6426d86430fc507ce22380cb089e15c423a87d70e92376411783d301262eec25781f287a7111c065857107a6287c0f9c1f308190f4e2238958845f111c3028571018608bc544840f081a168425084a5005203b46ea85e51dbe37f413b869b17562ecc17985df06aa205c29c9212845f111c2b880c3012621142d08dd504da2a8c117428d8c0a113c2b884750fbe1dbc3ea8d851af21f5c2758baf00aa00c423e8a311e9235fc7d5838f17c22f040ae82930bee16d426e832717c643e41e9824f051a2fb2275c447153e113c2b884750fb21fac20684a101da1354257877f17d512566bf834d1e2508be3bf840c83e71284076822e803700ec2258503089e100c065860503e60154018849500363f9c7c087d70fba1f543ef87490ee620846bc876f22b6411476684ea8a8f487420744eb8ae200a407682d920de022c35e82e921f2471c10f8202892b00c4225840f0b4215c47f38dd508fa1f541338d791b4e440c518809f18fd07ce065844b03e615c4766844b081e1684245cdd505b7099c4d086bc81af112c04480d7100107fe7418775019d07ce30280cb0896103c2d089230ae203b47e28dd50fae1f7c1338dd90ede152c4d085e5022a481c61d401b8c0a00c402a840304da0a5441f88f906c6363481f873d0e8607fc2d185a503e619946ec838f1bfe006c8b2868521360b6c24a42e7916a070c1e9808a859313c4236843e858f1d240024107913e0b1a01dc10701960b2401d848b089e181482c87d71bb2377416982e6891700c42b58471153a2a646ee86051f8a2f843ee87d50dfe3e043f78d8502ca3eac2da85f7049e0a342ca8bed13321a8410f8700864f09fc1a5902e859300ec083803100de032c2388605229e304c2b88fe708fa3e043ea8bf5052635e46c2824f1e9219347f4815d0b6a17dc255828d0b2a48b45278ded0a8e0b246898260851b186452785d90e12297a083c0cb051a00ec0838baf089e3d6c3eb8dd90faa15ac20182d3064e0b9e2278f5b0fbe1dbc3ec87eb0fae396c2b5812f01da128c3a888930362136c7a082e6864f181423882ab04da1e8c0589165177a239c42d88e30e223c1c385871511d223b419388d4820f032c146803b089e100c0838f5b0fae1f546ec87490916024c5f0856b08e224241a5854d17ee1634275454d89fa06242a6448b889e024c20184831785041e065828d0076122c065856b089e3efc3ea8613018611c4083858d03ea09b46ea85a1081e10cc2f184df001644ea2f1c26d0ad6113c7df87dd1bfe1f5c6ec8613158a083c4cc91f7025e1d420facd8517d6137c47d4107819615ac7df87dd104237fc56e8613018611c423684fd031229e4718829303ea09b41078d170bfa37542da86c50b42175408385950e22175a2a6c113016600a489c41f589fa2f8c2fe834b0d8a07d4089448b8ad6113c7df87d5080611c4245858d09062f34275c8691e0d122e245826d0ad6113c7df87d90fd61f744108dff0fae376430980330126100c241915b1baa479c8b28a8f151616842d185a50d3a1e3c208804f0942229c07484d509b612b42168835214a3cdc4c5448b889e100c2418bc0851b00ec5dc847101262fd4309823b00662afc5f480cb018615c472a8dd50fba1f642d085a30b4a37fc3f5840f082210cc21a84a1051a2f2c107804f01d2212426d822f0ce612bc2ed8c130c3e06244808f50851b11c42b88dd50b421044250809317ea184c72a87d71bb217ac3ef876f0fb21fac3ea87e50fba37fc0198abf15722af402b85e3071e304c27684eb0f1e013c07488f709b61aac33986d91e3d083e019880283eb03842a6403b819607d401d848b0892113c20790070942083c34485a10ad6113c4bb420fa00e1284224840f0b4215ac1468ddd1272))))) (q (q (q (q (ReplayFast.packedGroup 6 0xddc08242bd889e1072112c2bd044919fe303867e8df319148f146ef80aa2262179c44705e51b7613786dc86630c6c19846e38c624852241c4530905097602a825c839b07340e480508dbf021400c84db1a610d9604c83648da7032c66c4365980e048c5e341d79a362fc41b28d1c808f011c0eb90411445075e52a8a530db629420e5c1cb03ae148a344c2fd236230c22bac5751b9e157c6734681979230347738bb68cd31d9c2b091148c871e2c00c45358d0642121b3c67121b90d861b0853514350d861b0836f06ce28421b0c9f506c227e231ec843118e0d841b788b88bef3b5c08643c58dd236ac53986e71455069637181a50df60f143778a3e86570e7c1ce832b1b7917662b781c287930f243694193832602022ebc3cb22d116de0af890700c6259229cc26b0481141e0b48f5689df0f3c874436d88aa34741b68c8c84070ba409b8202899309d426444eb8ab2090226dc55309be3a34812436586ca347a264c26b01151076228845518c10fce1b78a5c87bb05bc06843a385d21bcc1ec87bb0e650e0e25188cc86e73da4287434589ca3082003c22d000d080e10180cc867b0d5c75342fd82d20bf2123c02520c107963e38cc6830f04cc7794185830a061c0f28ea1048e432a176c0891b4d0b761768e570e990b6613d8eb285ab09ec139808a807716c41f9401b80761cec00d425183ce0d140ed90f7033a3af200dc03b0036094416e82490b6204dc70f808a84a3006c01d844f04a220ac2d8840f086610d416a802500b61cbc16c8e2b067a0e0c69442d980360094425805a85ab00ec415825100360b648aa82d485b300ec2d882490036113c20a80cb1fd60b62128c25100350c7625589f708390b76412801a85b33bb402f42d5a16e3132118c5e506e643e200dc03b1056105400d819b05b1087e48c8bca83f313945e1412989ca04a200dc1f90035086614f801f04323a9a0fcc73b0075006e20a80cb043e07e400d90bd0faa361401d85b10492103c21b823117623eac2da8e811c3e136a118d0bd0faa35e43eb8dd90036181401d8403107e2ee489e8e7f09d62eaa10fc82b007507e68aa803a83b305041a7810e83071f5c74a8eba81f305ec31e40d5816e0484066405d8b1623d201dc0d5003608c402e84150076024c5d780310152093c54c8a9d153e0aac092829f11361bdc46a8605217a3e043ea821f1b0a12c47f440d580ba024c02e8415046200ec07c801b01520a7c0158539049e29fc6bb889b1d4e066c227818303f2158c71288e30faa07546bc88d51afe0a4c1ee82cb03b21a8413f80d511d507e601580a911360aac092819b157e1f1437b860507c223547c08bff07ba09dc8d34183855604945dc8a8917761f1416e81830c7a2eaa07cc415046200ec02e8ea701e602a4127889b05560494223829f108a07e420680370b4216a46de88490b8222f447088e505aa0c7433484b1044203e43bc879507461f1433588e909923752171c7c5108a29fc20685ad0b52129432083530bbe0a7413242319fda146c277805d082a032c71585b70bae093c05485071aee3a9c13d82e3046206fc0e487071111175e85b8d0e8b6f38ac02e82ab024a1054065850704f616dc2bd82318556093c054889b11c608c42b7877b16fe1edc17d88d48b6f2d1c44180848a0f384c75944ef80ba1054065851b09de024c2eb44ef89de141a2d3c1370109141e2278093049e02a414f8c431aee00ac5178afb183513be14f802b0a7111d6074822a83f302a4127889b00a210340fc88a7117908ae1748137000907b61a981ec844f113c2018559233211d20fac5a10455017620a81f500ba00ec00d822717ea2f8420185f7227a42f45fb8bc30fae37648b78908844f006c5f0844700362a8c035840f0b42181485e85d90fae2ec46ec822722c62fdc35e857b0837053c45543419f1a407a02ec05d03ea478485b8cf280bb07d422784150682017467a8fb10c0a032c20d900480bb009c223827900ba1cdc6f7864c868307d42278415068238ac61c8fb10c0a17640654341804e09e41a0441b8dbe04dc8b7808a83eb07d420d826b116512b601980910c85025e1b08096883707d4306901f0faa35e441f8d850fba20843eb8dd91d2a014c227840304e61f2c87f916322ca1ce48ad80010d021924283913b2006106c25685b70b4e2024277872d1f4a2b4c5a185d916211a168b78098865b15ac09990ce83eb0cb40fa844704da42f43eb8dd90c9b3aac8b1432d83ea105401d832d00362afc55d826d217a1f5c3ea8dd91af2458c41f85a11772103c01980910866190a196c26d089e158c23a87d51af21f5c6ec801b080620fc8f3913d1baa0b4c8b285a10d360cb42fb90e7081e00cc721809108662b14321c8c1058517de227856308ea1f5420191270a710cb65de8bab176610441a5814107da485c1cd866109510ad604882c302ff0a9c0bf832c83eb105401d801b0c1a07d45f482b5175e17660198091108a1e3447341f58036183422782b520d62ebc3ea801b1c8607d21a0c44f0681175e85b8c408b5f185474245699f62032a20ed157083913e62b48fbf04261f5a17ac43509f237f42074251889e085e13986130e7106ce13c8cf280db079c1428249042e394c2d782f503660c0c15491471c2239a200dc2510036051c0368267082a36a406584c78896) (ReplayFast.packedGroup 6 0x61c1c4867d060e17141458be7176e304422f829503ea081c7d784330872103c20682c70b4e16b40dd81c509521a0424e810c840f2adc55989031b66093420684110c5a18ec21984471a3206ec0e285f70d0107d614a90db045a0adc1b187830f02003c00087730fda081c0fa85fa8b8b172c86d85d11b663ebc8c684330b8a103a2e8c40d082210cc2e28d608b9700e42e885cb0d2e103a145c30707120a2c7d78433081e1684374428b87121bec6d980250516104237dc3070cfa0e2406c818721b608b437d8707088e16742d34707846a1c068e88c64860f061c18386ff980a12bc5248f9f081a290c223851b89463032183c187060e40cc7958b82860f0e2406c8187060e1bfc22388450b5216b40c38a49095e146a37fc1870cfa0094807872f1b0a3fcc6a18eaf18c90c1e33891c31f3e1304481840d08220c1c1888035088e16847e58023045a078c6b68ff31a111bee11a8c688cfb036404888e68a37351c5c383ef0b4d036606c85b10492176c14680b11f4e29fc19c841e844333846a1855d23890366110851b088e10340c390e708d63e7c223840d006619fc1c490e7094a21142d685a90b42140c06c8a5b0df620d43fe89bd05220d6437f8c0518222adc25786b70c82282c537867d21391bfe01288ac8df73cdc50240d9888e1034019867f0712439c25288450b5a16a42d0866b0ba2190402783390652107c35686e917b230142ae84af14ce271428c80d9052209641cd46e9804a452a33fc8a705ee013a28dc51b19c2061c2f3c58d0bab1574527451b830e1544886438984da09cc5f342238e6e1cbc6ff88211af200b2110c0b111cd082e6d98410830f061c10582210446006c2418d1e8447082c0c38bf70446313c5fb801b1a3e335467a860504f2009c7bf82410e6e37bc2f485a1108a380a111c01b1a3e26c47fc83890a3633d2105c223044236a40c382230416088215ac2911379082e309801b088e20ac20785a1056a17542ce820b0b4e1b5c60b45a7823e0a447ea89bc841731bc5dd811f04e6169c10545d58c2630246308d0704e6179a15ac65321ce2e4415a4483889202741634223844608840c384490c2642d404e8e47058e052c0a680850036230c1748d06857b16a43744223830e088415e865319aa120c22a861304462fac68782730ac614e614a8eb084470a5429c8e0720d21b5c11a87370b4208b441082230ba914e613684550c2614e423c8ac1041b1f7410687d48917158c29c44838c2631ac5dd8c4308a6158c45842bd830e0884309801b171e30246a48b91056a0af481a4221830e088424184c71996112c415840f19ea16842b8848a898f1814334910c8907120c33f8221030e131c61a8b2f0c261bec71b86ea898f061c24184c704411bf64a091c6898f131c37dc26704e2268404246ed852a345a241c187044219fc3098d650b4211247228483165e30d44698cbe890711246b28e450c2616343ab8873243a099c13682710a96343c04281450906322233fc22101ae061c33f82208dd310041bb46938b4209b46ea467f811215f4065858d00363524309856b11e908860c3822117ee19fc62780b10d26006c29b8d1e8d27332c6948455122519fe665801b1a3e2fdc06184530c0a47ac2358d288a6f111c163c40f02a61032106c20d1bfe208433f4221830e184c11085370162006c223882b081e10340a982c68a6f184c061882b08d6006c163446b888e1034252840f0b5a105e2ce90e308d60bfe7368f86858f114c0658d07181215c44584221830e088466a82ff0c260b1c1dac58d0eae1ba217fc613197e343c5f5845319ad0b1e0c382211ff2184c13680e7936216343ab80e7138e094c75c80e5097a126490e84108443184c065801b1a9230242fa82731c7241e2016c2730c0e0a5423086d7046a365449e883f1e9a41c42fd8221204600b41da82fe830f061c20b8da9082e34943038ce31c8e342c80384a101da035c633829520de0214414812d05d20b1c3c144179a4a303c13984471056342c83481ff8e6e37bc20b41879a9e061c29b81fe825304a46dc85128a6f391c29f90b51a16401c65590d7022a052c2508085005202dc17486a9067f0334790851283ff353c69290070942391c685826d0892103c2d08ce3067e02143548135079e0ba41c081ff0f510cfe7238d0b04da112420785a11b06203c6ba82871f1e200429b41879a9e349460781870c0e0cfc349438983ce039a19fcd250c0e303c5d08b9d056a319c36b8461052a08d42d0822d1c3e175468585b51f3641a20c3cd4f1a4a303c671827320f21cdc6f78b730032360c2d0818722b2342a0c3cd4f1a4a303c671827320f21cdc6f78fb90d4e1a745b980191b06168430385a3181e338c6a78411094216340c38567138d061e6a78ce302662e6c5cf858d0ace061c4ab84e1071a0e243d88a2b14321e8419f46e58e8a0972349ce15010914de655903118cd10a63aa86cf0d2610fa01fc46b007e1b1c228855f0faa1b9482887e5052616d475c853708511ba605888f48dcf435c2748ca88dcb1824371c7dd10421fa229cc0270a710f1637483c50dc61bf43768a7c8dc70f143748a3b0dca28da087c141021d0fce5108a5b0dce297a17aca2107e6281210ec4fb05e906060c0821c8aeb18dc371441d8db215d201dc24900750dde3388752820b)) (q (ReplayFast.packedGroup 6 0x5246cb9009094205747b980c6864b0c945f94159812e03640e1818716ba04940ac8d23077b161c20d415989be05645f943a3886610e408f43259fe6348a0acc5511f85036604b81c301b2061a0a5c4470a6503660a580d90116006c223815917e2156420785a11baa09dc66a8be0844319bc213415988a2022c2ac83fe829703640a5808b17e6331c09882d5024a017c39a876d2456312c235808b17e60b542238d1b095e20ac1488cf102b210320a5cbf305aa022c0a58587088e2d740928653081a103c62584a1094a1684012881b040e323c67882212141052e5f982d5088e2d740928d1b08ae20ac207814b19e1036604580d907461144334832517a625845fa432581160c9466486f51d2a1f5c7e240d9877a0f4c5fa855309be022c00d8bf119aa2f84148860504ee03621e9c3bd05aa022c00d83251a3a3354329860519e6313401384ea877b2fcc16a808b1a46137c2a8845e8747022c6918bf3198e137c16a855708bd0c9616a84df0aa6117a0e8c5610649010601c8da909ee051c8818ead0046067448180bd1f5e01048c6843b0cde16f40e890f104ca065c1ae41d186aa0d444068641104e19dc35990db03a21c62039c2fd00e50c963c98d4c846f00dc1e341b98e420ef438b417f8dca20fa06cc86310c2113204bc0d9030e0e8c0bf809720de06e46d480cb0c2611ec3ef876f0faa35e400d85610eba235c62941b99b52032c3098561089202248a4880111ea099c28c921d0825025e1d180d90c26061c04b85e70195025e1d1817f200e061c06c8f9f0c2642d429f809d1b4e15640cd88f111ea06e40e781c90b16225c46c887d0a5e0c9447f8705046e025c47e43b58c4e249a1d1c17f0892061c06c84510afa0f64207809d0b420e8c41585591f7e1f546bc906f076a1d746ea826d04e230ea1dacdd504da44a21d1c17f0892103c2d083d9013a15f406c8613030e391c88686130aa6158465e8b2911a630ca001c00300124342110c6ad0b5505fe06c818702fe0e8c11080cb00360ed45f2826d0ac20f4c1eec4470a8d0f4e065801b0c2611ec3ea8561180e137c2c6887110e63f021dac0cb0c2611ec3ea8d7900360ed43ae8bb4876b032c309847b0fbe1dbc3eb85dd0036158406188d717f62abc0f381db218e0f4c5e3422182fe03643098221016214dc1da422181b205fc061846b1ff2088466a817f01b2184c11d80e6844305fc06c86130a060ed40c384df01b2154c3098ff9136212ac2da902504421f521d1c17f01b2061c22883dd02fe00e421780b104960ade1d18153056d10be06c817f018611ac7fc80d902fe184c13980e687bb032c2b08182856f36cc33e840e82ff03640c385d1056e10bc0bf801b0ab2184c5578aab180e2f94341826d138e106c148417f830e036430984df02fe3f5c3ea8d8511f505fe0c380d90ba20adc217817f09be184c2288bb5204a0ad637787d482ff174430990e701221a040bf82c30cd62b2454f8abf07ba09b415a46839816161c60346818122439c309850302fe0b0c31386350952128c521442f830e036415b85d10c26006c7eb87d71bb220ac12485b1180e387c73f8bfa856f174430984510ca633542ac82b704da3f545f68baf00aa17147df83dd0faa1bbc11d842f21a10ade30985d10ab211447df87dd1bfe1a0415b80f1149e074c16383a3086620c47d742b78ca6436c527822d056e0a545de858717711a0626f84511f7e1f54309886d10d63f0233ec433084518ee2b086f08c5b3fe489f8eb88307060c7df45f789be21c42ebc87321fd174622887bc87bf1c841ef871e8b4f1a6c2eb453388d602c4163415985d2056225ec8d7004a358c3b4446f8866103222fc13d20521c8a1eec5870d6e1cc21a3c80d0735043e0bd8347021d0f6622482c68667227c19943a3881a10cc68c841086c7137c2a886a90a190a2e0968ffa844311743f287ed0a663a7c67f4159894e3e7c17c89a68297161c22380270b4216a42d683ef023e006414882f905d2081c1ec86f31352003c8bf872e812f025c46840e583221a2444a40d9830e03640a584830b8a0394281858d0aa20882072c15909060d8c30380e483eb1dac00240e58516391c22f84831aca1684072918d0b6a07d465d82950bf62074411906f0ee61d1400c88cb041107d622f816920de00641e7829520f503961459007094a117c2418e471b6612f4072906f00321a0c1d181f519750e8e0b483cf12d50d8e2c68ce10aba08863038a4e82b3112416384830afa391c6188c3f18ca09b4303906f003204b4464414b81b2401c2508d651c8e061c11090b50a7e02746d4811502961b9c0a6815900323e7c200865707461aa428987f11aea0d8c23783dd194111be35484af11e50d8e61f836305d228321d1cd09117e350a110c60704410c360969008860f25d4495822f832e36ba110c0d9200e391c0c38f9f045e1634110855114ce0c34136830686c712bc62e43079aca401c2008306861b12bc68143078aa2271c14380190cae29d2117c0d9200e359406b84a508de08ba145c26704e2268400c422f889208bc2d685a905162e0c5c38f0285171124837801911f22c9c5918f2c845f16b42d48ae315ce3c0a110c58d0441036630380d8840f04dc1d141bb8066024402540d981b216c42088249045e16c412485db0d0e387c18640d981b2) (ReplayFast.packedGroup 6 0x70c113803908d20d9c114cd610efa108c84084b9061d089e00d8e431892009430283411a3a111c2bc82d522e104260a086130082390c18f835708d235842da8227177a115408486ec844f11a401c877d06ce3584721908104520dcc1238a87044e2ee2123c4691ac2390c1148613048d0dce3be8469210200e421184b906ce35847218373150e0c3a1b9c6130b02158c14a89ec86af006c3098e4315522ed46058357180e111c2bc88bb17f50d5e2c0801b1c862ed402a86130ac63f1420987d709ca2b2c5e382eb17f50cfe27285f0863f207c0a0431d8036184c72180250682317c223857900e21f2a187c5bf104e0d5c86d402d971600b2123c29513cd08fe8b992008367184c70a4141828206cc04e891f1b52348c04e80190d5204ec29f8da7191e139405b828519e200a417484a3067d06ce0a08da9013a010472181b318d2354402a853f0906247c6568d4700321394201845b225506ce0a0804102db027448f84490b0236a420790070cba0ed420084a91b6218fc1618311061e0f9c269416b83661fe20a0c0410282070c5f9816b0272348c09b842f003105ae020814103862fcc0b5842f09e2070c2c08b5d00d6006416a816d08d2091c39b8def05e608fa0b6c2d5003213c47218c4b0386160468d8025048e1cdc39787331bde35e46c28e8302da323c05b823f09420334174882b19e108fe2238ec91f5105b6012858107a61a6c2f98e1a82d7390c6258b5716b6348c11f803908d20c7425182eb0846323c25580b709ca009423080531b7e1cbc39987351af237043cc87cd1d0636640b6816b080e004406680c70a2601d418f864b0d3a0a5c6c3431d88d22d74035801905aa1aa425182470e6e1cd46f78d991f5e17b42898d610972168426e85bf21020c5c33c8646847f348c7218c4b08c2014c2c08d1b080600c411f802509460bac64784e502e202dc3cc87bf0e8e1fc41b942eb8b0234ec0be802122a108fe7218c4b1a3600c4691846100a6006416a86a90252323c12387370e5e37bc6c285ed1ec6168421984111f3218ac18e89f7047e17042e941298d52100c27281710f321efc3f88128828301040a082eb18210dd6321916f017d0bae1758e43176e0a5430384691ac21df4840822913cd0bae7218bb7180a116c01884030b02181c14a883f207e1cf43a186c51bb237fc175801907da1c7435b8c0d02e245bc5e442eb8c0e09c415c83cb1c021c720a0c041028204dc342801882830104721814118d209cc5d18ba70446017a113c44702e70bcc20641418082390c113814102e63194217841b003105ce02081730d0a0dd20b9c019026e09cc2c0805f0e6e37bc6ff88210c0e0a547dc893d0b4e0ae20a0c469070604f409c801907da181c7218ae115ca09cc2c085270336017c39b872f0e661cd46f78d751d063ee46c1869b0d4e1a7439081411842139401284a3016e03444178fc3019a031c1d6831f099603ac0b984970ec61e443d885a305d5050628181411f3227dc4a14383827204f400c837587da09cc2c0805f0e6e37bc4108fb922d624f2113ce43044e0e0c00c916f06ea3194217c4470af10dd604c83ed04e6160402f837506f10e0e721838318ca106e09b83d984e6017c39b8def108e360a1e9c4f102fa2bec85080e122bd0e0e09b827300be1cbc6bc883f06f31cbc6bc8737104237fc1bc422783721604721916f07da089a1bccb81170a00b20dcc019027b04f413981b900bd0dd614a8607006220fc81f873d0d8a3764416871c856f0a54303826f0e7a1d0c6ec8dff1f720dd415c42279b7e1cdc4108def0e5e014c7dc869b0e3a1b1449e8c5d070a30820f2c92f16e506e639b81b39bde2dca0c3c0271add05662578f9f1491040e2d0820681cf02dc090810281cb06e448d40d9911a017a020c04101b2039c433404181b2039c04b81c3030e0394020855902b230ac224840f0b42165c60e8dd504ce440a0acc04102b205a47f387df0ede41bc186808a82b31564224840f0b423f146ea87d504ce152c88181151bd60852020ccc71896079468d855d189604941ec80ed20de022c020812d06f2323a072c09701ce131c07380d9012e061c6638d231896155c26f815902d200642c68f8f191e0644072811d0b6e37ac4be85e11f41056626f90191a661fc2073c0d9012e061c0738159090636a429f8d1d044e32420acc187012e036407390b5022a128c30284da8297006c67740e7813a36a4691891f216a14fc6d3808b022a323c05b828519e200a417483831f2d036604b818702b203640738bd30ac2049400d8bf10c0a052c5fa858d0bed039e0ac8605030e025c0ac80d9056e0f4c092814b19aa014c2c6841b1ff2000c0d980e68837156466484df082718142eb43d388a215a215bc559024a02c415b814b03410ade00d8559019631240b48f74800704cc2b084510006433a06cc18702b2036404b812503860adc209860507a6194c5fa8bb109be154c02a886d0899104e0c38097038603640ac82b707ff006c5f842b7824a0adc1e9c3ed0d6e19141de432584f2474215bc32503ae092e1258039056d0c9604881d71fe63134012855919aa33cc30282790481075e00d8d1d0946075a0acc0d9012e070c0c38159198e2fcc09283250d6e111c0a58d1b0aba115c257812b1bee03b40128ed10e661cd46478e830eda))) (q (q (ReplayFast.packedGroup 6 0x6c5f882b519dd0276000808b03ca06cc04e8e471aca401c0a685ad08021b0412441b38002022c0f2801d0c02006c0d98d1c83cb312c6918d1b00aa00c422d81e517e642d429f81150252323a0f2c01d0c0238520dccbf3056a33c20d9c08b003638545f840018002056600e80430c3e00b486d80f100e219bc2e1830f081e104421984351f5e42046d94071807235848c682e108dd01962348f4a805b17242e78d610866103a000c01d0c02187c0dc8001005a36a441588451faa168418f801b1cc62ed2016c01d0c3e06e4000860100e2010c016809d216a391c6b2900700ca05342d085cf0b5a17341da8401039a014416186c1038e1c6c36683c30bd237bc3ee815906c245e462941598ab23812016c31f06ae22bc5dc40018db2180400d80011b5221140ac85a10dae006c554852d22c5000600d86d90c0201c40218001013a42d47238d65200e053408a85cf0b5a173425083b5080201440e682c30d82071c38d86cd078618f436f4001803605640008b691a6208348354001803600045548c07041a0da2000c01b036605b4016800100be0adc6ca41b9803207940dc834918c906e600c81e504e2007430086a9037242d429f8115068906e60f281b9176d079600c81e51b5220ac4228fd5052216b417c882b108a36a419f82238b421b5a0f2c019003a187c021860105ee079404e90b50a7e359480382710b9e16b42e683b5080201440e682c30d82071c38d86cd0446350c65484891a9d088e35490d7055907960f28d43037230120f2c01904460794606422384e600640dc8b97172620fc11182b700bd0d5e00d81b318bd0d266d48447105621145db840d187e00940814345868a0ab219fd11117cd0c7e00d8c5285ef045485a878a837b006c0de8c0a856b00941034249803634744428cee8427126428f41f985d204dc06241cb96762ce41118c3c838b378c62b41bb84463aea0bbc455204a137c15a416da01e00b63978d790e6e20846ff8b8900590566138827317f5052e41f873d1d2a0094834805b02723422084c26f1fa1017635886b906ee19bc8c6401d8212007436c82490b623c642ed8edd06521a1a00ec1090db2007404e8da9123e18a402e860f067e042400e809d1b521b6448f862900ba120c6d4856f0c1e027448f80711b4e099c36c862908e61f5c109860f00360c7a02ec09d1b4e099c85a8115123e14fc6d4810900321a8c02e8d23191e139430182ac80bb042404e891f00321a8c3088a5c803b042400e816d0c1e01740a581590ca62ec422a8039088e103433f840f0b4216742b78be11546183c03584790fae37641638dd52316099c35e869b029e22ac0e580c882b315bc2238bf1149e15ec0ac8bf682970174223810902da183c00e806b0296194c207840d0cba12940bb8b35187215bc22a8025219e11e48c0811501321f5416a8d791cda05020bbc40f0b42183c0bb8f7e829705b400e814b021205b400e802704f2183c00d8f7f1d2a46043eb8c491fae390c68f405d821205b400e86d900ba17640dd8bf50ca62ec422a86a117c2183c23c87d71cb637648f382670d7a477c2d08411081e12847dd81f90a1906ee0b6801d02121b642ec805d0ca6183c0dd8cf31872115481341bb8ca6183c13c8027048206ec626405d82da00741ff816d003a052c0b6801d02121b642ec860f04f2009c12081090db2176400d8c490122390c02e41bb8d42009c13c8e1a82db0424301801d17e633c47bf816d003a33c45f988450b4205de13c8df082db00745f98cf11a460424069c5650d423dfc39a8d990272256a00ec109003a06ec06981c50ca605dc1368fd515362a7c5d7814f115615ec0b64177888e05dc20741c58376007417b81c482b3056420642f781a60074084856f04da0f72069c1bb003a04240698be9038a194c5d784550b5e1f74410816d0dda11a42da8d60838b006c5f240d38376007408481c50ca609b430882f7177211542b784790fae1f746ec8dff10420a54069916485ef114c27c41c584da06ec00e8109037b006c8f38c068377007408481bb0ade09cc1ee41bb821200743088273037606f432981c5188211542b78538838b008408441bd8212007430881bb00360d0468241bba0d23a543eb86111c7d0086139813e803b0d9c1c481090c2226f4148801d15662adc6068447081a0084060c8a703a500864de8291029e252c223840d06ae249434d80c11bc2281460782f721b61bfa00ec6110db20084223814f081a252c04c868d09ee45bc832801d0cfe28140608925065206fc0de83f30792148a010c6110db206ec1a480211a7602644a581c511cd0d266fc858b149d06ee5c98b97004a06ec1c141d3829e111c20684a5108a16a44558dfd0d72074c0ea834905850e0e63283738446403a1b3c1090d42140c1c486110db204fc28d856514ba290c8498a4e86af24944de8a5d072a0e44525894a867f460c045431f91fa1a8c698406584ce09c41368065187505b6229861517d6157c14a86e308f1050627b906502ba0d2c03b8293056504260208e43028204246d490b50a7e120c08a816d03860c7c6368c2718c61394251844f0d290c7e22a801b1a96329c2b184a3067d05b6020816d0211091e00d8c5e82071284081422980563652084c109028201040e1806b0036091c5518bf1007211a4114424780d6) (ReplayFast.packedGroup 6 0x18142348d610b6a030c08381611f8a1f7441085f90bf60ecc14987d71bb20564293810123ce37548b285a10d52425c2078853086e1cac0b68bd517be0bec1f5827f23b621740b8821482db114c30284691ac216d4061810702c23f143ee88210bf217ec1d9852723ce1f5c6ec9165212e37542d084110942214435486c522b61f546bc8e5b02b200fc883840f086e459434d829302ee2f3c30c816c82ef0a4c229803908d2108c8ed8bb3154a411414b87970632093c855804e82db2f3c5e283eb04fe1c642e5919e82b300e423484230972030c083803f08e202c46fa403f820200e40d38471012615f44d885b502b2052c22982170cd211e4020816d012611c433484790fae3a547bf805300821b642c887dd10423764061803f23fa17ec2eb8ccb1a5233d4045829309ca41e48ef8eb91926099c2d0818482b3114c049857d020205646648c9f17e9056630289b10b6a024c2be803902b23f143ee88210bf60a4c53c808702ba409c5e990fd1785040623882ab020205dc10f82ab02ee040422984711aca401c01685a10942010420e8dd5041609b47238d0f1882074465e421f8162092a105c3bf0d4216bc13387d70a96396c88f402da00e359401c802d0b86013c6d9918c82ef114c23881010556085c020841d1f7e1f5c74a8ebb08e204041558217008215f41058bdb02ee304a10bc9b11ff200e42e4821e841726c42da8ff90afa030c3098039034e46f47df87dd0faa20843f2820b04da09c410b85fb05263ae4316815d010a2fac87e847d1799082e2be91bd08e20aac4d88ff90072479c6ea80410b421724105421f8b86082e105804e82030aac0618471020e06bc0588453020106360c682a71d7106be23480391e8a108a080c4690186041c01c8423020209b41398271035e085e01c81a717a22f54420847d093d06be23480c3020e040413981611f7e1f7c3b787dd104235842da8613007217ec14982af14f2021c0ae818b035d040606181070202058410b8115031606248b681a282c3158c0b041019f7e1f5c74a8eb308d2030c0838fbf0fbe1dbc3ee8821007235842da861302022f6c2fd829314f2021c0ae821e820311a47df87dd10421f5c2ee8dd91ac216d4293861300720adc8f391650bf217ec5b9869d07661b24149884f14f2021c3cf815d042a0ebc0b884e5002e040215bc4691f7e1f7441087d71bb2396c01c8423097235842da85270c26030c0d38add1baa456c8f391650bf217ec2d086490d3a0ecc3648293081e10444278087086e12848838a8b178a0b745e085a3085a13844548e9082c315c45ed4107807211a421184b71ac2069c2248d65200e166432e900a81ff114c02b80ff020e05846e0428989fa10fa124c53b0e3108e633286670bfd08c62b587da844f129442b84f305fd0886149857483ef18142b88fc51baa1f5c3ef8dd90ede08c20f2c15f123107662ef8f8682df05bc27485590c0a115402a8fd7089a42443ea41d79d9600120e5c2e9122106f671682f2837311a40d9c85702e7111c2348172834f19c4110417f8c76304a0bbce4b0c1200fa0b6c03f17ed056628184710ad6069a0a5c4710c021824020410f9d2a17748898f6e817b076405e85ab051213f408782391a7504fe8838f211dbd047e097883d23a9041e27284531f8a11343eb87d5080e101472d8e350a2236dc353869d0c4902fe26f8d32809300cc0838333009102763038b73052a20643b28828803b181c47c4001803a00040488043088e21142d685a90b9a187c1f686b7023e161c38d866d07dd02460ac80010bc604fc04883ff17e5024600088b7027e056400085e3017e052c048809c829702fc09f81bc8123000405f813f0122056400e86011c86178c22986d90ac6006c23c8aa9176a2f94136820c817f04fc00085e317ce0e2409f80010bc6303400e809102b230140a58c110d42390c5db803100aa100c300916f179202fc27280b70a36159428687f90fe21fd46f78e83107217a20a5ce430bc62edc22d803100aa100c606860105d62f241ba84e518b21f4c7bc879b005202dc3a392030a121c9c0fb80cc827f04fc2d89159000104fe0a5813f0122056400e82270c3d052e09f80911c860564000801d0c0233c468d8d231896009c13c84030272018439b8e611bde17ac35081c305d6323c272825c827f000445b813f003600042f180911c86056400e860104e6187c175836500be072c013814b02da317a0a5c48b063904fe0488e43000204fc45b815903c904fe00088b700a6024472180010bc60e240a58c65027e0bac1228c21070a1cba048c001116e056400085e302fe06cc1ff81b30002178c0bf8159003a0244300801b02ed06ce0ac80010bc600743008ca502fe075c00d81b90ab20d046a4417f82b2007404880010bc606cc5f98c05181a303c5db840309be05fa0d9c01d0122056402982491a3633c46918d25004e09e485c8fc68123010c04880330365092600085e3071205640f2814b0e02319a0f2cd0318ba0de483441bd82b200042f181bc82ef30246038177176906f600d8be504da06f209fcc65027e31a20dcc01b1162409c6824001803a000404880330372111c5bd41b9800200cc048801d008606ce02685cf081e104421983b50959027600d8c0680030564000808b013a36a4223882b081e10342d084a10372)) (q (ReplayFast.packedGroup 6 0x16840498dd51f8a099c3eb87dd0fbe3764410876f0bca05cc2ef8db3231a16d42e18d1705260984166834d06aa0f2c0d8837b178a07945d9400b82920d3c1cf40038036000c0b8800b000600442298471012600040658c070ae2024c0c18d1c8023006c005800301261814008845308e20004065817701fe0b5462d4177800605c604984710002219a07fc4710002032c5f88add17f5004600d8453001611c40018093000217d40088605204d0046001800b0022052c1ac8471012600042fa80cb21ce2fc45578aad17ca35343eb87d50bba11f45e3818b01fd004600580030022052e0448b74802311c404980010bea032c873803317e22abc3068d4d04da37543eb87dd0fbe168472d87491bfe1dbc2078411086610d42509107178e083c1a5804f01d204bc01480c71dfa06b2001c00b0006091c0a58003001605c40bb801b1a62006c23880910016114c302827b0022341440885a10369004613d8f7f004e1cbc70d8d790d4600446a541778016000c0b8801b08e202447858c0682e3052c00580030196006c6988171180e3fd437a41718006052c00580cb003634c47858d1d079e006c6988f0b1a3a0a5430682711f9d052e00d814b0016000c5c684710122026c441414b8006002c123800b0006006c5c48b8b029634740b881bb180d05c600d844902e2391c682417180362e2413684c30c99052e00580cb0036052c64f8c068297027c8f74011853e259c8cd40038016000c0658471012202a46ab801b0016004485b8bb48023158c008410b853a466a008c00b0006032c23880911f8a1f546bc87d71bb2181422980a901360a7c127802b00ea0a4c8cd801123ce477c13385a105961f2437b40118036409c60540038036000c2b5800b0022042c62484490036391c20786931879042e302856b1f8a1f5c6ec8e5b05a2114c6b484490c0a006c723840f0b423754133854b0216051435e8cf882170db41368c8280231814229801b0006002c0088c4919ae2ed2008c19b000611c4058800b0022066c28240118ad63f143eb8e950c0a114c00d801118b63dfc1398cee8023006c5f88aa917ca09b48f3820c8007002c0088f0b0036114c2b58fc50c0a1f5400180bf204e3022001c01b18c2000c5da40118c0a3c2c00584530ad611e43eb8e9500361cec0088bb51efe30f2008c73b0036114c2b58011204e2f92008c32308a615ac23c87df0ede1f546bc87d70e92376400880270659004600d819b01862abc5e382d3043a2fec097802900220a4c8a68fe280232454193400b8022002a080c16d0b5a0934254846f1f5d00fe3628832802300e4238829f0121002e01f810b08a60404238800b029619a423c87d71bb2092c058802d0082004436c8d29189a33242c886c702d225f44d58a76802311c46b2802d0b42477c020400b9c4600fc01c847100163c0413e817080171814005810b007e00440bb8c33197a009c13c8757048105de008800b021600fc01c824f009e03a40b685a1241a310468785610a0d0046302800b1c46042c01f803918262f6c5dc817f17d205a423d914f0faa00446bc90d91fb62f2c1498177049e013a0bbc605182611ec3ef876f01d205b40d685a1022a37541338277206e2ffa005c10b19aa002a0b8c24303ce139c6e9400b8216114c00589130c0a00e4127804f02da16840b882790ad905c63ab8dd48017042c01f81710c0a00e4125824f013e013c5ee91bd175a2f440b684df204a16843eb87d51baa37646bc800b04ce20ec8ef8fe323462f7a0b8c605007e042c22990590fae1f546ec856b0c0a00e4125824f013e013c0b685a123be17940f9869b02e218645de80bf182d05c6125809f0c0a11c42c685c510e621c47838c1723ba02120b6c0390e0505861d4849f02aa03d401183190672176c2d08a2d0d4e1aa41eb87b70f6620dc3ce866307b624dc12c894482b300e402781a7043a11a421184b7097203d433c85db0b5a37f473683550d961a6438f86af0a7a3832085c03f02b205840b8816d021609e464f8cbc82e3030c0838471016206ba085c605007211a421184b91ac2030c0d3810b186632f401382411c3646042df854f0d3633a41f8861909a5042e2b8810b1f8905860ac860508a600e42348423095635842da80c3020e00fc0808bf502c22f6c5dc8fc50fba1f7c410876f0bf617e4149816d17d205c4133827703a22ffc207843723b607945e541719f8a1f643f587d71bb200e46ea91650b42104412784a1009e03a426b86730db648242ed41598c0a0d040ac416d84fa05c20acc1590c0a114c2348d610b6a030c08381611f8a1f743ea88210bf60a4c0b6826702e205dc5e8883b03a2103c21b826123b60cec10a88a91c6905de01f815902da099c229860508d235842da80c3020e05847e287dd104217e436285fb05261f5c72d8039084612e423881d1081e10440bb8435086e128436c82611e8216542a483c1031e476c0d141d1807211a421184b7097235840d385c70b32013c032840d086e097c13081eb0b8637f4166834d06a60fea032c40900ca0dda0c2c4090cba1b820bbc5b50c0a114c7e287dd104217ec14987d71cb600e40d3840f082210dc2508231220e093c0bb8bcf233e2f120bbc25f03d609848ed8351011a186411e41718186090c2d8803908d2108c25b81a7082210040f4416d88a6) (ReplayFast.packedGroup 6 0x1f0c62b8c6b0c0e0ddc174804718be12bc5058a0d0c2e0712022c0a51cf202947c1891f0a56415c771804501cd011e23190c30b861082022ce971f0616b425484990c7e029448f8ec508021f0c1da90570a5641741fb82c30d9e0c0c3dc80350052075402380450b9e24840e781a50386023430382f4808f12840e6805101d2357c0238cb1024202320eacd29010a355414a82e907a21a8c4eb83b913f9039e6798d0f19fa039c64341b580e203c40f2809185c63afc04840f180e22f6c07881d1063103c60388bdb0632417460a8bb90c0603c45fa90bb063208ec0ea81b51825075614a860306321fa440e81959bb207c2078c31920ba30540558c071d4e186c12780f1032a3ecc2608c1303aa12bc36382cf1b7629c2038c1e9070a077c7248f0b043e0bdc14a803916460cac72390071aca09f4252867f0c0e0b6c6fe81b905fe01c40bfd06f003101c66b285a108c20ba40bf89d3140a26941aa82530b8643c40718070857f118c30d82be83bf0e140ef836d06f202840ef817902a230b46178b45186a12bc85d9007013e30a47cf8a0086f3077c05081df168a3ba410a817902a242ec8038d651a6a128428e848f0c2e17344a485cf07fa0144074841f06061b540238cc1011a33ac014812086db0e140ef80a78c36029c69a848e8423029c30d824f06f20b5a0efc6d3119e0bdc303821f052a00c410885b906da20fc81f873d0e861cfc6ec8dff0f823fa425883450682391c6b2827d0b4209b42f78fcd20e2405c1d581de871702b430d90c2870b2eb419f83850713110c7c183a1207a15dc2e19226870b2f5c19f8e9706f62f4c5498a97067e0db45ee838388ca0bca1bdc24f015a186c6c4837980a200dc01a91a9078d0dd62ad89c286db457441f43698b0a46241c5850b03b9048605b812124423bc43f040038006190a1b3c00321ad0d96001918686c3000c5cc4019800600621aec00315650d5e0018ab086a7000c55a434980062e5a1a3c00317250d160018b208683000c592433f80062f6219ec00317910cce0018c10865b000c5d4432b80062c9a191c00315cd0c7e0018d22863b000c5ae431980063032189c0031aa10c3e0018d4e861b000c60743058006354a17fc00319c50bee0018d2485ef000c66342eb80063392171c00319c10b860018c2085bb000c64242d3800632a2168c00319590b360018ca08597000c64742b780063512157c0031a050a9e0018c04854b000c6a1429f8006346a14ec0031a150a5e0018cf0851f000c686427d800632ea12fc0031a11092e0018be6848f000c59f424180062d0211ec00317e508c60018ab6843f000c61842178006319a107c003187d08360018c648417000c57141f7800631720fac003176d07ce0018c6883db000c62541e99b5207a482e85851d6e02ac5a281ed176a2eec4478bbc83db02ac2c2848f0c362d1475b905d1b5207b46058c0917e21b1c2ad829513ca36ec52a41ed81561614247861b00862d1475b905d1d2e3e0c85d8f9f0b9e17340268051006e229c6d481ed03e6074c1898aa3158a0aa414a84af13c507ce14886bd060907b65f591bb17da12bc2ad8a4683d3000c00080a9049e36a45598ab7088e0b8a016c4a5005907960528d5683a321541d041b590aa2f6a0c7c0030002331a0c5c3e5053a0b320c1c02b009905fe10a8121016e37ac3f087710eb208243a0800f00e505c6347808c82df079c15281db06b9054e13690c0828303b437e411f8946475a036c28f050a440c03641038486204413e865f1ba503fe081840c8183128c17480ed023d006e20680c11d4d000e00d80028197129c25282f30c821ab490940c3816e0484268409f9dc60be42538fa8805b16b46fe80ff06790046223824f1b12362c2068051234a00dc45383c703a625cc1944003800620ac008802d0006027c223840f0b42030c06582db19de09c467c40cb88e200044a680ca8187111c20785a108e200044338605018626840a08267150a2d543758ade813f00440168003088e103c2d084710002032c64f8be5129e2fc2016c003088e103420781530b4212942538039034e11c4000859d0186027c0a081731cda171401680410db20ff42c983c5101a372c6dd852300c609820a0c9a102a2099c32a88aa813f11c400080c308d602c204dc149028100460088003013e032c223840d105636a4252840f053e007c2d685a1013605c49068b3d02dd05c614f801f0b5a026c557816f9bfa1f1407fc29d03d9027e0088003088e103c2d0809b0126327c07f809f1b4e099c4a640ff888e103425284a1081e16842d4882b176a2f945578571005203b40fb8dfd1baa03fc5fd8267178e1ae40a4834f065500460018447081a103c711815301520044223840d007220ac33f840f094a069c04d8dfd0b5216840498171241a30a40b98cbf02de156410a8dd5001647ca0b8c447081e168401c81a7081a026c0bf8dd50ab205c45ee417f90562f440498bad088e103401c867f081e12940d3809b1bfa16a441d817300162f740b78214802318140084177888e103c20684a50072069c6fe86ad105619fc2d484a707d61be42e287f307f214641a34011a08e000c7118571002105c623482f280bb04b418682e903e9002e02e827f001503fe76f876b03c9004612790db01d2111c2068039081e12940d3809b1bfa)))) (q (q (q (ReplayFast.packedGroup 6 0x9fc31386310cd619b42a686bb04f20fd41964129894603fc3998e8301de03a4753410b801600ac15581250152093c1b087c507c200641d3810b062503e6054824f04820b0c1f08019074e042c147402b80160004015803e8007000c00c80ef04ee0ba4354874f1d0637bc3d687f50bda0e041bf85130b4a168c1d284e509c2138c3128342805700ac1ae8231110500ae054824f06ba08c42308055000600646c48dc71b1635dc01582c3054e04a407c833c81ff000c8e6801881df000c46d8018814b09d437987370e661ddc741822b1d12029205dc5851f6502964a080ee80e71a6c8bb400b80e2002c05280bb1f063a5c1c485a10b5a128406480ff0dae3a5c252846100d6331458b80311efe1cbc0738e6d1af2332c04d807281ff1b5c01282070115032636b8cb4817703242c280ab091e010c1f1844316fa417405d8f831d2e16842e785cd1f3e014445380ff029e074c1b486d703862d548d78b6281ff132482540c98b0a02ac247804308862df405d80251f063a5c2e785c30b9a3e7c0288a6d114e03240e98a8306e62cd2064c8a320950296012818f00020d041a283728017002c016c24f0886186c1c580ad0149002e01682ab024a01c4064807104f20cac01382ab024a111c207840d0b4216a425084a5040e37f400c80ff007219fc0b9800b05fe085417e8ec281ff111c20785a100e2009c20684a1040e00641558125065612946fe865d0da63dfc3978d7904fe39b424a40c9854602a412780ff07d204b4223840d00a2229c13f80c8825b03fc054824f025a35dc346412d87d2053c0548099088e103c00888ab025a173433880da825b111c2078011115618642e6866d091a0cb207fc019088e009c07f840e805b00b405680a904f900b6127802d0886186c1c580a580a2123c0528585062900b61558125048209f46c48447003e00dc207802d081903be01381f881773adc0004075828e066c00c80bb01de04b417483cf00ea24ea07dc17902a202845a28e490896066c2078e971a6a3e7c24786170b9a0b9c1fe80da81df051c00c828b0177112c17c865b0cc243ea03ad1052109003e225819b081e401c0078e49014205e48438b45042234d40a88f9f091e185c2e682e7003b41f406d400fa00e1284225840f0b42233c007906f003200561e7829508c2181c138801d057241ec3c187810f0a05a40af816702ca37643d38d790fda1fac2f78075127a456c2fd86a30d3e425c017884f10a21e7c3fb87e7068616ec3108623096a423407784d909aa0c840cf837c801f401c25284a10896103c2d485a1099a1184092831d0c8203b414b82db063a0494225906f1cda0be400c82e9025a00143a787470eee1eb46bc8d7504124674007801503c6070c35680bb05963d0c0a3857506aa24146978f1721dd02ee0af80791ba203ea048c15f0599019607681ca807f00fc18c90bb007e2ee4022809117ea0c6411d806518261d740ca873c80cb08ec303829515760c642cd8e971f0630542d483d51f9a301c0329082812300fc048803f063201145dc83a106b6304a048c31908ca011e30d80ad16f100fe02390bb008e011405d8389007e2ec43038baf15122a1c0cd8bb508b23a5c7c184a50b4203b46fe809117763e7c2ae84af1da22eac0908bbd0d8e1ebc5d98149069e22ac8778541032e36bc49641218c2e160c533409195122a1c073403f8712024474b8f830b5a12942d085a9007e202c090860710160a54136814d02ee30247c88c1682ef110c2788577244e38b402186e082433a5c14a8a9f17ca2a6c0188607207e0bcc8dd403f894a119401f860708ca10ec21c826d02420536799875c82430a546048ac3158a00c400e8641207e0214358834d0d8a1a6201fc29508c22a7c5f28a9b17d600c400e86410c0e15742578ed117c61ac481f803f178102461c4819b1d2e03b404886010c06023c0e18bf7143e3e7c2c181690aba0c1a048cf830b5a2a8c03585a907de3a5c2528dfd03b23e0c2d68aa300d616a41f78e97094a37f4230843b08ca2fdc50f8f9f02d215747688bc3012203c6240847f14cd02461aa8f8301e2173c048848f12f21a642c1854081e329fc6bb82630d1a0a42073c3831d2d02ee02380ad088601140cd838b0c36093c0288315014b0f1c19c865081233a5c28b848e808f0114023882b049600a407681f5047a066c058829506ba08c422382c7081e103415385ad0b52181c25084a5003a00c41f7903f0e9637f473680190d8a0cf435888331f0d011e4158045008e07d202ec2770281011e1258047088e00e412790db06ba103c2d4840d094a08c42d6864107de12840dc8e6d061a09340b484270b86017400c86b904fe0d340bb86991b76098202ec0ed00b9011e1ae8447081e16a420684a5046216b432084a10b42092c01480ed054e1d2c19e809100321ae413f8046812309dc09682e9000a1d3c3a387771af208246bf81e30441011e1a5814920ca40e4346839f073a0eec14d80bb2289011603880f1012201146198d8f19920a542228f831d2e181c05090871c92336c5ba8cd30b5216b485d8cbd16560ba420084a9029a195c1bb804719ce12bc5058a0d0c2e2db2023ccd31992166c2aa8ce907fa095c1e889d0808b01c40788091014a06d473c8045189a310457480a5088a3b147c18e97123e14ac2d48ee30802) (ReplayFast.packedGroup 6 0x3a5c2d485ad076a12a424e916080071cec001402f84fe4792001c12d0005004612780ad1b8e0dea001c011000603240cc8f7f0e6e37bc3978279049e02f4017858d00ba436c2e2816d0202168431b85e90bda1804301869b01ca0c4c05f830480bb000c064812b1efe1ccc74187370eee1cbc13c8059033e01cc06980bf060a0adc2b380ed00ba0d2c251817280e70a94187816901b100be05e8003019204ac0cc8f7f0e6a36643b687331d061cdc3bb8def04f2009c127805902b600e486d846901d23ebc25c80f5066a0cbc0178039034e1df415581250206017413f834b02f60e64039831280bb00640778e1900b900be074800301923dfc01780e9017a000c064812b1efe1cd43b6827900b20aac2b380d31e2206b40d882d10c320582017c347069200bc169415b817a000c064812b049e067c3be8f7f0e6a36643b687331d061cbc6bc8279004e01640768103054a03646bf815d05260c9c00c815b238e02cc71d419f800603247bf872f1af2067c3998e8300b20b4c16680d3094635fc07682d101de0a4c249419f94623c44152419984be000c0648f1105ba159c09980251ede128c7da81418e661cd426e811f9d061db46cc81038ace03b408f9139035a01de00c80b30e1900460168010805f04ac230872f1af2411439a876d0e663a0c6ba802702be02dc7ae84b300ee06ac85991c7018a00bc276829906361c92008c461000603240cf8011088e0aac09282a10072103c206824f0b5216b40d3804f0cfe12943208e6d01d2040c13f86b9069a0b041304103814a0062008c003019204ac00184610192067c0018141088e1034252840f0b4216b4127827f004e0aac092805b0e6e09e46f785e90bda180434d8011234a39b46fe8103069a0f1c130830b0581050622380030192009c0cc87331d061cdc3bb801904ea103c2d08140833f111c15581250482103c20680250b5216b425084a5025603b41f7864100b61ccc7418edf018e0b74059800d06aa3d9c6bd419980320d947f0419788823a5c15e840e8193000c02c806f019106567c78018831f11947a5418b880601544864185823a057c8e5910682ef1aa4207890f0819000e39d812d00050306230805501823d94042412d815a02f422082c706f5000e09682ab024a140c05e806f1e16002c125823106a60d5c25180ed000609fc0b3833307d605dc0bd858d049e18648cf85c507bd05ee01c83eb04fe11a46b08423097212dc12786190b7e16f486d818b062e08fc35a8339049105de785806f0016092c28184a301da059c199835706a6000c09780290ace0a9c3a5833d0696093c0b94167825e180c0b3417384fe186424983eb05260a6c6bf83c70e7a0c2c72d91e90731059e3508f410ff21fd46f78e83232217941008004825b01bc0964147857e0dea096cf0b007d02f609680bd210e099c0bc811506be111477a806f03360164022814720ba07947c18e970b4212840b381b70ff237bc8c88d830385059e04286a90bda20546cc85150a2615942728cb282b318043058096829b2dcc3548500817b066c03780bc828f2154096c19b00de02f475f800080930e34024410790f2041a085d0e708f903e61e880f8812f0aac04b410383d63baa07cc13b0f4903ae23086ee819b13c40de40af9f063a5c2d98243015e01446bb810307d20f843e28635076a37942c2868d03320772064c73b001502f600590bb00161cec000402b89fa02f469d400b801600ac06680c901f2042c07583a10216009c1928b2f16620dcc1bd8cca81d70e84013837b01d5042e65e8ff3197d03e6066800b0056032401f8bdd0aa2137c5498a9708c201541d08f831d2e2f5c2508403071e316421887ff0fe218e479281b702ba0bf408a84ff1c4d03ae5948b2d06e63322064c00b00560334075859b08ca3e0c2d080470192042c36b80f882171b5c66440eb80560334005803f0b362f7c2b280ea81ff297434586bb135e16b420540eb8b362f7c5498a9708ca3e0c74b821d0b42128435091df102a366428a850d022a13940c28215242e0d2c0d140cd81d600ac07f810b019a04a61118f82819b00ac00580eb01fe042c02a81d11f063a5c82e85a10942070c06682790c06163a066ccf319ea33bc2a880cc821700fc0858055015607447c18e9720ba16842508805025204b40a38c0904da14a20a3c4610806051c26f84af0d8e14c43ff8e5b0f11051e230805515862b14161826d0d42477c3cd881509ba13946cc8bcd0a2a0d440bd91a0825b118402a8c1704da137c3cd8403181504a65fb8bf11262100c218410b807e2fac2a884df08c201540e88e9717ca1284201905d1e522fb207fc855005503e60138b77038503ae06a802a819b100c06640d583a23a5c8b38ea705ae186c1278329046d0336350843080f30d1c1a48373063d00ae015827d06820d1419f802700f20dcc17b40798056002c13e833f08c201e412782e304fe2c8c13c91d1048a0bfc39b872f1cc237bc6bc9191025a0bac10a861907d6467c0ac82931afe1b4a03cc2e309460cfc09c8027068a0d0400c80ff02b609d417487370e5e1ccc8e887770f5a35e474182ff040603bc06a80cd01d60854059800d09fa044471d833b02ba0dfc84580790d4a18ca015c00105560494015800b01f204a4085412d89ca217c12e412982520fa4054824f1106)) (q (ReplayFast.packedGroup 6 0x1fd43fd8def1d061dbc2f585e9227206c40d686a70d3a168c00b8013017202d41e68f07085a1d840ba403d951a137402a400b801e052c007804f0c0e0554097856721ce128c076803d067a0094139875f1f6a1b0c0058e0b0e6a0d9c172815d0d361db453c81b1079644ca01ec4a30ace015c27280b7220e3f0c3da87f10fea08c41868d7518b23a0c23680d1054e23140ae8ff9031a092c25c81db0079013e01986070946052c19f804f04e604e40128df300c24744397873305fe35d4741818109fa021c1498da10656042c1a5827d022607f4737404f842a02dc09184e500ae128c3038033067e0554139802500c24744397873305fe3164741846d0da6031c6b080e9009e17244a540bd8c0e0ae480b85fc801f02f400788670479003e05e8019001e0cfc5b98815094604ec6cc814d06c6139417f8f3f042902f600c80bd05ee159c35482d5012d02f609e8018814b442c7a0409d828a05e204dc14906960aca020c6010c22010204bc1390946366c122402b82fa0aac092802a81230744000406f81562292035c0ad091d003e09a856701da128c0074055825e009402a8eba80bb15742b3830e80ab1ccc08f8734802b15dc2788e3320c5003e1e78728801b383c7a0400b9b86017a001c0bd00060034037800f008a0164005400f802a391c00740318922036200ac00f006202f402a84610006003400a8e970a063e0c2d684a90936127431f83b5094216840078179017a3e740ab908704ce04540508933088a0a540068d83101e204c40a8d791d0639946cc81b700ba3f640ae811304b20d4412d819d104e15540288cbf11be021202eccb919ba333c2cd80f919bd00c602a8461017a000c006800f002a09f4136844900621b4c432840e80631124083840f05fe168426f8d8301d6203a00ac2f7126605e40508f9d0946331408a8e79080632d47b28ccb08ca3e0c51e90d30192173c16f400f817a000c006806f0017002c85d833f05ee0d041a281ba801b003c001800d01f63a5c84382671f06028400a865d095212742d0860711ce43044a4873d0452008a00ace971f0616840068179017a24cc001806b217603ec2d4840106ee00546798d1d006211942cd90d303863e7430087af011500c60018cf301da02f4230806f1a5215740b484af1da232440a2808b1dc60ba44b4822f122d0056001800d210e099c2b3844902ee3e74045400f8062017400684491c8e103c00790070b42041c2508091107e1cf43a4809704be005446280191f1e0b4a04bc83f0e821db43a188210e7a1d246ec8e5b01da0a542308567025e14540d681b1000a05943038fdd1b0608e42dc826d0661024623082a50ace02740c280191f1e0b3202ec00d01da000c22484611c8e103c14b800f200e168418f84a10ace03240c2805b9f1e0b2a018c05b02b20a540068449000602f40378e47081e003c80385a10cba163425084a90932024402e8031107e1cf404b825f061e0054136855d095e006414389c2812f03b479c81530539017615282af00ba0ada048c1590b8a463449085c30076025c2b989ec80b7003400182fb0006391c14b800f200e00a418f84a1025e016a02ec12f0052016e0768a64801b003474b8f830cba01bc04d803f0a0612a424c908300ba12842d0805b2176166c037803f012220fc39e8dd91b06477c1368bec81232f940488c0a81370034094805a80bb00347c185a100b601bc02e86d7007d0176006805b1f0616841d086d70ace118485d860700ba20fc0c5873d17d6376479e405d98122f9409784df017e09b4901405b801a42ec001806b00de3e0c74b85a100b600fc02e84650b36070c04d85770199026e679860300f304ac9114073a1060e240cb405d9d2e3e0c85d800300d6110423083a100ba129401280ed025601cc0188f051e12324c5b18cf51bfa3dfc05285df0e5e022c6bc809a80e704ac6778d1f00e63dfa02ec0791a39016e00680031d2e12847c185a12176016c2cd81c300ba2f84048c0ed02cd01762cd81c31b7e1cdc6f791de80b70034001806b1f0616a474b850308020ddc841805d001a000c0358f830b523a5c281840106ee420c2b384a12176118479781331a3e33d4201805b018101e6076812b00623c24694405b80b601765f88a1f0d222fda02dc5031d2e128485d806b1e5e04cc0698d1f19ea0d2c0188027070e017201dc31505520c4488d400d80de003401f800300b602f40588091007601e2048c06f00b6003401f82950c0e024203cc07904462112048c019079e0422006c05b0006027400c80bd00de02c404881af0efa00ec006800300de02f405880e504960a9c014812f107e1cf43a08e5b0e921db4081403b850600ea072c025046a167c11681828123000c2b3850300de02f405881a080b7000c03780bd016208f407680250256000c02d872f1af2024418f8447058e0a7c7828f49059605744159065052e029404540918256009402d87351b321db43998e830006159c7888fc305961374081407980f2009c12f400d81ca1184048873d0e7e1d043e0876d0019039608e8133067900362ee8e5b1d2a159c072815f220e03f408784c5001a106415340e585ba061c19e4091907e02447a640d988ca0a22069ce9709423cbc64983a10f56347a064c08b0d7a1aa409d82e903ae17b2039c1690e6a1db4804405d9f06) (ReplayFast.packedGroup 6 0x79c740841f05de379a020c0030026000401c81f5043e07b402082e1023200942238063000603b439787330e6a35d4741876d218e3b7c8008217094207cc278912280c7000c009803903ea403c0f640418006004c0008039016207d40018149043e07b4076812b10ea3b6c07a9085065e0cdc443887f07aa0ac40f988810d6e44ca01cc00300ba083483780030026000402e820d00d600e4170821f03da000c10780ed00e900e600180130002087c03682170aba00e40fb84af08ae3b4201cc00300da004c0f6804100d6083c1368001043e085c0b1855d01ee064402e820d007238dc4b8896d12c625bc2e785c30c3e1c3c86d8dc7084e109403180dd10621492036c00300ba08340bf80030026000410f806b0236083c076802905d202dc062874f0f5a000c035820f05d2004c0f682690002087c1e7837d06760174106844b0646082c8ce81f3081e16a480384a508ee032a035c00300260174036820c8037159c0768029094604fa009c0030026000c78581f5004e09e400d805d041a211422385a1081a03b4095908909421ccc15a8e8300323b7c06382e1005702cc346401b8006006c1078219043d006e001821f0056016c00181f31b5207d400d83a70031006e00181ef0646082c223801a8057000c10f832300b600ac02d81ef0032027c001805b088e36a40fa858701520b643998e8300d60b840a1852103c2128423a406b85b21ccc74182e90052030c501405d8a06016e0018004809f123c056804f0a06015c2ea404f8006123c0508037011e140c01a8bbb186a016c34d812b009d016e0018443090e10e42918115011e123c05083d91775013e139804e80af181c01ac003001e43d401a8601011e313c22e8e9700ae160c0514057800600dc61580ed011e313c2ae8443091e121c16280a118922ec47cf84af02563b444a88c1d1256147440b91310a6a29a40458a0906de289a01bc5850156123a01ac00315b204940738003189e00d40e1858320ba185c2ea8c2a806b0e840018c4f0ab61b1c22e8c49095e00dc01a8c1d00ae13a4298838f0ffd00de0018c4f189212bc36386d913563a64526403580063ba45d884f7189e3124257855b0d8e1b642218035011604dc01b867508521b5440680f106220c0c089915301ea3b0201bc0370b0a050c4ae40378006313c62484af18560ff407682e7123a470c5144035800613dc62484af0d8e1b640a490eb0d7e344c0708a6b12aa16140958c2a801f000c0078035189a43d418f40358006024c106801181aa004200fc61b00d5003e00182ab00b6003c87a8003003e42ec106401f80060aac0078607003e43d4001820d188207ec5dc401f80060aac03b820d15d22bac0508f9d02f2315c04b801f006e00d402e80b50c2e18a40438de300a223740e383fc816b05e47ce8e490142434c24788d90876073c1fe8713078e02d4413405d800608341e883cf00b902d61db822504c9025e001820d02f2045462b80a1009a012c11680e9010e123c2a781c918660f3c15d87870361021e2e78d6480ef43d4001800e80bb31b482e8c3280b7000c133805b041a421c1398bb880b709cc133805b210e08ec8738e671cfa2afc138816f17fd016e133827305da0c6202ac43f087a150c27d90d4809f017c6b88fb8807b118c0d9402f82e20212015c2ab024a0ef2002c0051e16003a002c00f0016082c191820d03ea128c012803d0056087c2b380ed027e0b840028251041d001601284a30ace03b409f82e10272059c13c81f3048a025c1f587330d363a0c00282e5005d00ae01e800b03ea003c191820d00aa137c272821705c200ac027820e80ab02a402a8219041d01560298279048a0a843978c5903ed013e13c91d122de085a01ec00b03ea003c1068019007a087c2b386a904f6025a01ec01903ea083409c84a304160c8c354827b05b20e9c04b91d10e6e1cd40f9854f042e37bc6cc85ed0a26168426e80a92336103c16184330409004e39d820e801f002c10681ed001e128c000821f0ace004c005800f041a000410f856709460b8402b84e5016e441c3da87f1042e316408381f6802706540b591d4801f002c10681f503da128c09c80250002087c2b380ed1b7e3f0c09f87330e6a13741708e830eda44e40d688d700ed002e04980010016219c171831f063204ac07680250c0e09cc75d8e1b1be61cbc39987351d061db4800800f00260d642d08649004a014c1b0834706920d2c085825f0b46103c20884350942031c05980170172044c355818907260c3a009c31f05c60c6475d87331d06181c09582731be6168401282d31c2e3b7a007c31f05c60c6475d87350eda181c0198019001e0f3c08488d70526021c02e400f86320b8c18f82d31f4a1cd43b687371bfe09cc3038119003220a4149800f09de39c40ae8a79061d003e1e7803300ba29e40ae81a90355002e000800f00160bdc2b384a30026016c02b84e5016e441c3da87f105f63164083829e80270bdc11e8567094603b4012813f059604bc7da81411b7d002e000800f0016004c0a2914880270004007804f0016181c07b856700660d2c251812f007a0d4c1ab82310216092c1368029002614547cb850f0d4e1a74186842b09ba13840c4808702260a4c05991390e9e37bc6ff88210bd202f42d1884c802700a413680ed025e181c2b387f90fe2))) (q (q (ReplayFast.packedGroup 6 0x1042e685cf114e00d401d899f141227ac08282b1003a270a008c12b0026140c4a88011015a222a008c01300ae254c242888a800700440018013004e42ec0514027808a0242008c0131d2e01140018027002616142218463090e010c2538010804f066c0388027017e09ac1cb80128007066c03884150026161401f804901fa025c85d8e971f0602ac0378037058641747cf85cd0b9e0c0c00189211b7a0e9c0e980848093066c0388415008a004c01f8e971f3e004c2c280ab07c600dc0378503006a3e0c2578059009209cc0558f83217616242e7829106ea000a024c0ab0b0a053c1d183690b9e46bc00140458026186c05d80128083004c2c18617009d00d601a8012807f004c232857709e238b4047804301cd00f600a80cd0b36039201cc0b5013e166c054403184e6360a017ce6d0135005642a80148047014c3f887fb00463984680401580ba0052015c00b0019005600a905d000100560008e430afe003c221818f002a0c04184862f008601b433d86d104660f140e09062802b15fc221846509e201540c78e2d0a8a053c01e802b097e005418886d080570bc4109401f860a43d406040038156118c232800323860142001c46308ce02e42018465018210e421980ab033600ac2a7800301aa01140288d7701e6007c0e18273099e03ec0a190a10a42044432786591bd22282015c4670172100c2338465018212bc05588ef08ce02ac0288d7708ca030421c8585039a06fc06a8179021a128c00680fb00a64764093401b8806115c7b240038aa2000c233801b0aca030482e800308ce006c2a885670191000e281800300361544061401b8a06119402d400180360002011cc590145006e04980128023118c113400b80160a04008400b8072004c6b285a1200e12840bc81150022099c22280a1001600d404586a90bda20546cc85130a2a139426f854f01ee00c4065400b8026433400586070072004c6b285a1200e12840bc81150022099c22280a100b2360c40a8d99004600ac068400b8336004c0bc8e49002202848038d650016003c28c84a5168a0544053848f097600d430b85cd20fa22d406d400b8072004413380131aca168400d8d8310261dd47419007094205e408a800b005e166c05480cf011900e67ce80128037066c00981470022099c07585671252022c04e801b01ed00be0098179022a00441338d831026205474187751b321d6c04f80cf1f3a0212015c0450d5214540db854f1fee0322011c01302f204540088267088a01642f1852b1dea011482e802f0d520ab427284df01e900468438012801b003485d8076801b01dc006801101b1003603b8441081e168400680231d2e3e7c25080d3007e137c07784af08ae100c059826d0c0e1e6c294886f0c2e0372011c0b30056036403b826d0b360374011803f2322159435088151b32128c28a812f024604048b780f8805700fc281807708ca110430d859b244e0374350860301fd008e01f84a300ee2154078802301b201dc2208101081e168409a80b304d201dc052859b01b9008e03b80ad00ee1194220802b0202008c06e861d1cd500ae1d88076804702cc13b81350015003603b807500e5002e0069190800b008c09580230082016c01c80050942002c00c80ed004a3aec3998e830056031a020c00500b6129c2528447009200e400980930016006418e893f09ee0d2c8328e6d056601f486440398336008c02c80410071012601181150016006402d81490073016c009800521ce12942538845082e168400990e70126016c0028039063a0a7c165877f0806116487982fa807309cc79340238026002c00c805b00be016c011882b0495008e0098033000a016c42284a7094a0d74118800b0032066c6fe84f500460454020834f21d639b4159807b1d1d008e1ae805b108a08c400284a51bfa004c01981ef0cfe008c02d800b00321ac400980ed06ba0014186846b0aba11741538f9f095e3b4419e8149069e43bc485836b0735008e1ae82310efd002e005805b00460a3400940238026024c14b80050046092c098824704821dfc031829c8047004c0cd80d68017016c0cd8013000a024c00580390112112c28e8069009221641ac81ef000a0dc4009819b0c7a00cc011825500fd008e06f82590045002e0f7801301260d64148835903de00141b880130126002c03280270262128403087331d0603b4115406580160d640cd823d05d201941e785351345002e1ac84c904d208f2001c003001504060018bac81fb000c57640fb8006309a07cc003175503de0018c1c81eb000c61240f180062eca077c003176903ae0018c3881cb000c61b40e1800630aa06ec003177903660018bb081ab000c63640d380062eea068c00318590336001821e8197000c62740c9800630d2061c003042d03060018c6e817f000c62440bd800630ba05cc00318c502d6001820e8167000c5d740b1800630a2054c0031889028e0018c3c813f000c621409780062bba043c00315a101de00181f480eb000c543406d80062bc2035c003159d018e137855d0979017e225821a800b000c0028447081901060208099067d010608b8099067900e622590de8027016c00180130002087c01c81f50082006409881ed04de0f3c058805f0e6e37bc07686071b061b742d0822d00c614d443b882b0521018e44e887b0522) (ReplayFast.packedGroup 4 0x1200ec273067d000e16480028037064c00140178106000a004c00905ed005604a8002802700cc00140118102000a007c089000500362338002801743d400140098126000e0048003001d0026005800d0026004400484650a4e005485d859b1d2e3e0c02384a10b4236fc39b87351bde36647a08039038609ac6c140158012002c006801308ca0054023803d00420382004c003001e0024005800d0022004c1d08f830b4242ec04f82791be6180c303801f0196459c1bd40118026045409c817900190026005800d0272004c005800d00a6117426f8e9700063e0c32e84a90c7e168425083a1036e3d9400d87f90fea002400b8def1d06008c89c8031017a02bc05f4003802600fc1d080030a06004c7c185a1002202f485d802d0016028c02b80790019004601f80131d2e3e7c015845900263e0c2d08e97094a000c01f84430a06007425780110a9e15742ad808700d603946fe90bb005a1ab427a80b101c2015c291826b22e900760098f830b42140c064812b217600b404f803500ae09ac6f9401180263e0c2d08e97094e1294001803f0a060044043806b019237f485d802d09ea02c407080571d6a09ac09080d11be617a40728099101e1b1c3f685fd052600ba008c0131f063a5c001850301da004428c851d1256013c53490bb005a)) (q (ReplayFast.packedGroup 2 0xe225800f128e01a40338f4304ce0a1408a8003000a006413e821505d200a405b802101d203143a787771aca001c00f4003801e3d0c22580690026003400a801104ae094c00180e30035005e002833e802b00340098015002d007600e80088043004c025401f80260132004c00b003e0004004401f8016) (ReplayFast.packedGroup 0 0xb00b6002c000800b088e00140018017004a007400481ff201d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29792 : (runProg 6 (evenMask 217) (s29792,get4 s29792 0) p29792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h54 h55 h68 h74 h85 h98 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u116 (R u98 (R u68 Z1860 68) 98) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z901,(R (R Z5609 u36 36) u100 100),Z901,Z901⟩,⟨Z1658,Z6987,Z1658,Z1658⟩,Z2859⟩,⟨⟨(R Z348 u69 69),(R Z4754 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1124 85),Z5872,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2047,Z7309,Z2047,Z2047⟩,(R u57 Z3111 57)⟩,⟨⟨Z644,(R Z4902 u8 8),Z644,Z644⟩,⟨(R u91 Z1378 91),Z6260,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),Z7521,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3288⟩,⟨⟨Z759,Z5329,Z759,Z759⟩,⟨Z1526,Z6569,Z1526,Z1526⟩,Z2471,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),(R (R Z5713 u36 36) u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7060,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z392 68),(R Z4805 u8 8),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1180,Z6054,Z1180,Z1180⟩,⟨Z2117,Z7362,Z2117,Z2117⟩,(R u54 Z3172 54)⟩,⟨⟨(R u10 Z677 10),(R (R Z5013 u36 36) u100 100),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1398 27),Z6317,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2377,Z7659,Z2377,Z2377⟩,Z3316⟩,⟨⟨Z783,Z5431,Z783,Z783⟩,⟨Z1552,Z6612,Z1552,Z1552⟩,Z2541,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1026,Z5752,Z1026,Z1026⟩,⟨(R u101 (R u98 Z1932 98) 101),Z7089,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u10 Z471 10),(R Z4831 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1235,Z6081,Z1235,Z1235⟩,⟨(R Z2221 u108 108),Z7410,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3209 u118 118)⟩,⟨⟨Z700,Z5125,Z700,Z700⟩,⟨Z1470,Z6372,Z1470,Z1470⟩,⟨Z2418,Z7726,Z2418,Z2418⟩,Z3386⟩,⟨⟨Z811,(R (R Z5472 u36 36) u100 100),Z811,Z811⟩,⟨(R u91 Z1591 91),Z6918,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2646 u119 119),Z3645⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4353,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5787 u36 36) u100 100),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z7140,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4860 u8 8) u36 36) u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6137,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),Z7462,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3268⟩,⟨⟨Z727,Z5191,Z727,Z727⟩,⟨Z1504,Z6474,Z1504,Z1504⟩,Z2444,Z3462⟩,⟨⟨Z829,Z5540,Z829,Z829⟩,⟨Z1634,Z6947,Z1634,Z1634⟩,(R u54 Z2768 54),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,Z5625,Z908,Z908⟩,⟨(R u98 Z1755 98),Z7004,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u55 Z2867 55)⟩,⟨⟨(R u68 Z380 68),(R (R (R Z4758 u8 8) u36 36) u100 100),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1132,Z6032,Z1132,Z1132⟩,⟨(R Z2059 u100 100),Z7315,(R Z2059 u100 100),(R Z2059 u100 100)⟩,(R u121 Z3132 121)⟩,⟨⟨Z656,(R (R Z4911 u36 36) u100 100),Z656,Z656⟩,⟨(R u91 Z1383 91),Z6270,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,Z7540,Z2341,Z2341⟩,Z3296⟩,⟨⟨Z765,Z5341,Z765,Z765⟩,⟨Z1534,Z6577,Z1534,Z1534⟩,Z2481,Z3550⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3835,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z980 91),Z5731,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1817 u97 97),Z7068,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z396 68),(R Z4811 u8 8),(R u68 Z396 68),(R u68 Z396 68)⟩,⟨(R Z1199 u119 119),Z6065,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7371,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u54 Z3178 54)⟩,⟨⟨Z681,(R (R Z5020 u36 36) u100 100),Z681,Z681⟩,⟨(R u27 Z1403 27),Z6325,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2383,Z7673,Z2383,Z2383⟩,Z3331⟩,⟨⟨Z796,Z5436,Z796,Z796⟩,⟨(R u27 Z1559 27),Z6628,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 (R u98 Z2570 98) 116),Z3601⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3879,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u116 (R u68 Z1031 68) 116),(R (R Z5764 u36 36) u100 100),(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7109,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u10 Z482 10),(R Z4837 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1243,Z6100,Z1243,Z1243⟩,⟨(R u44 Z2229 44),Z7428,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3234⟩,⟨⟨Z707,(R (R Z5150 u36 36) u100 100),Z707,Z707⟩,⟨Z1477,Z6398,Z1477,Z1477⟩,⟨Z2432,Z7782,Z2432,Z2432⟩,Z3413⟩,⟨⟨Z816,Z5506,Z816,Z816⟩,⟨(R u91 Z1598 91),Z6924,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2680 116),Z3661⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4561 u36 36) u100 100),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1106,Z5821,Z1106,Z1106⟩,⟨(R u101 Z1995 101),Z7151,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z565,(R (R (R Z4865 u8 8) u36 36) u100 100),Z565,Z565⟩,⟨(R u10 Z1324 10),Z6146,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2291 37),Z7478,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3272⟩,⟨⟨Z733,Z5239,Z733,Z733⟩,⟨Z1510,Z6497,Z1510,Z1510⟩,Z2449,Z3470⟩,⟨⟨(R u65 Z866 65),(R (R Z5550 u36 36) u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1646,Z6953,Z1646,Z1646⟩,(R u54 (R (R Z2776 u38 38) u53 53) 54),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3811,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,Z5656,Z924,Z924⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),Z7015,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100)⟩,(R u54 Z2874 54)⟩,⟨⟨(R u68 Z384 68),(R Z4772 u8 8),(R u68 Z384 68),(R u68 Z384 68)⟩,⟨(R Z1147 u118 118),Z6041,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2063 u100 100),Z7337,(R Z2063 u100 100),(R Z2063 u100 100)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z669 u69 69),Z4953,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1388 91),Z6293,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),Z7634,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3307⟩,⟨⟨Z772,Z5361,Z772,Z772⟩,⟨Z1544,Z6584,Z1544,Z1544⟩,Z2485,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1012 u4 4) u52 52),Z5737,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u53 53),Z7074,(R (R (R u37 Z1888 37) u38 38) u53 53),(R (R (R u37 Z1888 37) u38 38) u53 53)⟩,(R u121 Z2935 121)⟩,⟨⟨Z403,(R (R (R Z4816 u8 8) u36 36) u100 100),Z403,Z403⟩,⟨Z1206,Z6069,Z1206,Z1206⟩,⟨(R u44 Z2179 44),Z7387,(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3194⟩,⟨⟨Z685,Z5066,Z685,Z685⟩,⟨(R u91 Z1424 91),Z6331,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,Z7699,Z2403,Z2403⟩,Z3373⟩,⟨⟨(R Z803 u8 8),Z5457,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1570 27),Z6889,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 (R u98 Z2583 98) 116),Z3613⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u100 100),Z3883,(R (R u68 (R Z193 u66 66) 68) u100 100),(R (R u68 (R Z193 u66 66) 68) u100 100)⟩,⟨(R u116 (R u68 Z1035 68) 116),(R (R Z5771 u36 36) u100 100),(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u37 Z1960 37),Z7117,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z518 27),(R Z4845 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1253,Z6112,Z1253,Z1253⟩,⟨(R u44 Z2236 44),Z7436,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3259 u119 119)⟩,⟨⟨Z717,Z5165,Z717,Z717⟩,⟨(R u85 Z1487 85),Z6452,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2436 44),Z7807,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3420⟩,⟨⟨Z820,Z5510,Z820,Z820⟩,⟨Z1621,Z6932,Z1621,Z1621⟩,(R u116 Z2688 116),Z3668⟩⟩,⟨⟨⟨Z320,Z4657,Z320,Z320⟩,⟨(R u54 Z1110 54),Z5834,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z2011,Z7293,Z2011,Z2011⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z596 68),(R Z4879 u8 8),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R Z1354 u74 74),Z6166,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2304 101),Z7504,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3276⟩,⟨⟨Z747,(R (R Z5273 u36 36) u100 100),Z747,Z747⟩,⟨Z1514,Z6502,Z1514,Z1514⟩,(R u44 Z2453 44),Z3488⟩,⟨⟨Z885,Z5579,Z885,Z885⟩,⟨Z1650,Z6973,Z1650,Z1650⟩,(R u55 Z2811 55),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3817,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z933 u66 66),Z5689,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1787 u36 36),Z7053,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u116 Z2903 116)⟩,⟨⟨Z388,(R Z4785 u8 8),Z388,Z388⟩,⟨(R u55 Z1168 55),Z6045,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u121 Z2093 121),Z7345,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3155⟩,⟨⟨Z673,Z4991,Z673,Z673⟩,⟨Z1394,Z6305,Z1394,Z1394⟩,⟨Z2368,Z7642,Z2368,Z2368⟩,Z3312⟩,⟨⟨Z776,(R (R Z5375 u36 36) u100 100),Z776,Z776⟩,⟨Z1548,Z6608,Z1548,Z1548⟩,(R u121 Z2516 121),Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1016,Z5748,Z1016,Z1016⟩,⟨(R u101 Z1895 101),Z7083,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4826 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1225 u8 8),Z6077,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2214,Z7402,Z2214,Z2214⟩,Z3203⟩,⟨⟨(R u10 Z689 10),Z5100,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1430 91),Z6365,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,Z7707,Z2411,Z2411⟩,Z3380⟩,⟨⟨Z807,(R (R Z5465 u36 36) u100 100),Z807,Z807⟩,⟨(R u91 Z1584 91),Z6895,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u55 Z2613 55),Z3619⟩⟩,⟨⟨⟨Z247,(R Z4007 u8 8),Z247,Z247⟩,⟨(R u85 Z1073 85),(R (R Z5782 u36 36) u100 100),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z7123,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z544 91),(R Z4855 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6124,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z7453,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,Z3264⟩,⟨⟨(R Z722 u74 74),Z5175,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1500,Z6462,Z1500,Z1500⟩,(R u44 Z2440 44),Z3446⟩,⟨⟨Z824,Z5521,Z824,Z824⟩,⟨Z1629,Z6938,Z1629,Z1629⟩,(R u116 (R Z2698 u100 100) 116),Z3691⟩⟩,⟨⟨⟨Z326,(R Z4738 u8 8),Z326,Z326⟩,⟨(R u54 Z1114 54),Z5851,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7299,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u116 Z3096 116)⟩,⟨⟨Z621,(R Z4887 u8 8),Z621,Z621⟩,⟨(R Z1358 u74 74),Z6248,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2313 101),Z7513,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3281⟩,⟨⟨Z752,Z5288,Z752,Z752⟩,⟨Z1519,Z6516,Z1519,Z1519⟩,Z2464,Z3508⟩,⟨⟨Z894,Z5601,Z894,Z894⟩,⟨Z1654,Z6981,Z1654,Z1654⟩,(R u55 (R Z2827 u53 53) 55),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z904,(R (R Z5610 u36 36) u100 100),Z904,Z904⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6991,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u55 (R u54 Z2861 54) 55)⟩,⟨⟨(R Z349 u69 69),(R Z4755 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1126 85),Z5898,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2053,Z7311,Z2053,Z2053⟩,(R u57 Z3112 57)⟩,⟨⟨Z645,(R Z4903 u8 8),Z645,Z645⟩,⟨(R u91 Z1379 91),Z6262,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,Z7531,Z2329,Z2329⟩,Z3292⟩,⟨⟨Z760,Z5337,Z760,Z760⟩,⟨Z1531,Z6570,Z1531,Z1531⟩,Z2475,Z3546⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3825,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u27 Z954 27),(R (R Z5714 u36 36) u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7062,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u57 Z2927 57)⟩,⟨⟨Z393,(R Z4806 u8 8),Z393,Z393⟩,⟨Z1182,Z6056,Z1182,Z1182⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7364,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u54 Z3173 54)⟩,⟨⟨(R u10 Z678 10),(R (R Z5014 u36 36) u100 100),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1399 27),Z6318,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2379,Z7661,Z2379,Z2379⟩,Z3317⟩,⟨⟨Z787,Z5432,Z787,Z787⟩,⟨Z1553,Z6625,Z1553,Z1553⟩,(R u54 Z2548 54),Z3595⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3873,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1027 68),(R (R Z5757 u36 36) u100 100),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1933 101),Z7090,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z475 10),(R Z4834 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1236,Z6082,Z1236,Z1236⟩,⟨Z2222,Z7423,Z2222,Z2222⟩,(R Z3210 u118 118)⟩,⟨⟨Z701,Z5131,Z701,Z701⟩,⟨(R Z1473 u21 21),Z6377,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2429,Z7770,Z2429,Z2429⟩,Z3388⟩,⟨⟨Z812,Z5481,Z812,Z812⟩,⟨(R u91 Z1592 91),Z6920,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2674 116),Z3647⟩⟩,⟨⟨⟨Z287,Z4355,Z287,Z287⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5788 u36 36) u100 100),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1985 101),Z7144,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4861 u8 8) u36 36) u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6138,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),Z7463,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3269⟩,⟨⟨Z728,(R (R Z5212 u36 36) u100 100),Z728,Z728⟩,⟨Z1505,Z6476,Z1505,Z1505⟩,(R u44 Z2446 44),Z3463⟩,⟨⟨Z830,(R (R Z5543 u36 36) u100 100),Z830,Z830⟩,⟨Z1640,Z6948,Z1640,Z1640⟩,(R u54 Z2771 54),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z909,Z5628,Z909,Z909⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z7008,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,(R u55 Z2868 55)⟩,⟨⟨Z381,(R Z4760 u8 8),Z381,Z381⟩,⟨Z1133,Z6037,Z1133,Z1133⟩,⟨(R Z2060 u100 100),Z7332,(R Z2060 u100 100),(R Z2060 u100 100)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z665 u69 69),Z4913,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),Z6272,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z7541,Z2345,Z2345⟩,Z3298⟩,⟨⟨Z768,(R (R Z5342 u36 36) u100 100),Z768,Z768⟩,⟨Z1535,Z6579,Z1535,Z1535⟩,(R Z2482 u108 108),Z3551⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨Z985,Z5734,Z985,Z985⟩,⟨(R u37 Z1879 37),Z7070,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z397 68),(R Z4813 u8 8),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1201,Z6066,Z1201,Z1201⟩,⟨Z2170,Z7372,Z2170,Z2170⟩,Z3181⟩,⟨⟨(R u10 Z682 10),Z5029,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1421 91),Z6326,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,Z7677,Z2389,Z2389⟩,Z3339⟩,⟨⟨(R Z798 u8 8),Z5441,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),Z6885,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u98 Z2577 98),Z3602⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u100 100),Z3880,(R (R u68 (R Z189 u66 66) 68) u100 100),(R (R u68 (R Z189 u66 66) 68) u100 100)⟩,⟨(R u68 Z1032 68),(R (R Z5765 u36 36) u100 100),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1940 101),Z7110,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z483 10),(R Z4838 u8 8),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1248,Z6106,Z1248,Z1248⟩,⟨(R u44 Z2230 44),Z7429,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3240⟩,⟨⟨Z711,(R (R Z5153 u36 36) u100 100),Z711,Z711⟩,⟨(R u85 Z1481 85),Z6449,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2433,Z7786,Z2433,Z2433⟩,Z3415⟩,⟨⟨Z817,Z5507,Z817,Z817⟩,⟨Z1606,Z6926,Z1606,Z1606⟩,(R u116 Z2682 116),Z3663⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4573 u36 36) u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1107,Z5822,Z1107,Z1107⟩,⟨(R u101 Z1997 101),Z7158,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R (R Z4866 u8 8) u36 36) u100 100),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1329,Z6148,Z1329,Z1329⟩,⟨(R u37 Z2294 37),Z7482,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3273⟩,⟨⟨Z735,Z5264,Z735,Z735⟩,⟨Z1511,Z6498,Z1511,Z1511⟩,Z2450,Z3471⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5559,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1647,Z6954,Z1647,Z1647⟩,(R u54 (R (R Z2777 u38 38) u53 53) 54),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z927,Z5660,Z927,Z927⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z7022,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,(R u54 Z2875 54)⟩,⟨⟨(R u68 Z385 68),(R (R (R Z4774 u8 8) u36 36) u100 100),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1148,Z6042,Z1148,Z1148⟩,⟨(R u57 Z2076 57),Z7338,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z670 u69 69),Z4980,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1389 91),Z6294,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),Z7635,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3309⟩,⟨⟨Z773,Z5370,Z773,Z773⟩,⟨Z1545,Z6605,Z1545,Z1545⟩,(R Z2486 u108 108),Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1013 u4 4) u52 52),Z5745,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1889 101),Z7076,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z406,(R Z4818 u8 8),Z406,Z406⟩,⟨Z1212,Z6070,Z1212,Z1212⟩,⟨Z2181,Z7391,Z2181,Z2181⟩,Z3196⟩,⟨⟨Z686,Z5089,Z686,Z686⟩,⟨(R u91 Z1425 91),Z6354,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,Z7700,Z2404,Z2404⟩,Z3375⟩,⟨⟨Z804,Z5461,Z804,Z804⟩,⟨(R u27 Z1571 27),Z6890,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u98 Z2587 98),Z3614⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3886,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1069 85),(R (R Z5772 u36 36) u100 100),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z7119,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z528 27),(R Z4847 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1254,Z6113,Z1254,Z1254⟩,⟨(R u44 Z2242 44),Z7438,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3260⟩,⟨⟨(R Z718 u74 74),Z5168,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1488 85),Z6458,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2437,Z7811,Z2437,Z2437⟩,Z3441⟩,⟨⟨Z821,(R (R Z5511 u36 36) u100 100),Z821,Z821⟩,⟨Z1622,Z6934,Z1622,Z1622⟩,(R u116 (R Z2694 u100 100) 116),Z3670⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4659,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u54 Z1111 54),Z5847,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R (R Z2032 u36 36) u38 38),Z7295,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z3052⟩,⟨⟨(R u68 Z608 68),(R Z4881 u8 8),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1355,Z6236,Z1355,Z1355⟩,⟨(R u101 Z2307 101),Z7506,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3277⟩,⟨⟨Z749,(R (R Z5276 u36 36) u100 100),Z749,Z749⟩,⟨Z1515,Z6503,Z1515,Z1515⟩,(R u44 Z2454 44),Z3489⟩,⟨⟨Z887,Z5584,Z887,Z887⟩,⟨Z1651,Z6974,Z1651,Z1651⟩,(R u55 Z2813 55),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z934 u66 66),Z5691,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1788 u36 36),Z7054,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u116 Z2904 116)⟩,⟨⟨Z389,(R (R (R Z4789 u8 8) u36 36) u100 100),Z389,Z389⟩,⟨(R u85 Z1175 85),Z6046,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2096 121),Z7347,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3158⟩,⟨⟨Z674,Z5010,Z674,Z674⟩,⟨(R u27 Z1395 27),Z6308,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,Z7652,Z2371,Z2371⟩,Z3313⟩,⟨⟨Z777,(R (R Z5378 u36 36) u100 100),Z777,Z777⟩,⟨Z1549,Z6609,Z1549,Z1549⟩,(R u121 Z2519 121),Z3577⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u68 Z1018 68),Z5749,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1896 101),Z7084,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),(R Z4827 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1227 u8 8),Z6078,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2217 u108 108),Z7403,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3205 u118 118)⟩,⟨⟨(R u10 Z690 10),Z5116,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1447,Z6367,Z1447,Z1447⟩,⟨Z2414,Z7711,Z2414,Z2414⟩,Z3382⟩,⟨⟨Z808,(R (R Z5466 u36 36) u100 100),Z808,Z808⟩,⟨(R u91 Z1585 91),Z6896,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2618 u52 52),Z3620⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z4009 u8 8) u36 36) u100 100),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1077 85),(R (R Z5783 u36 36) u100 100),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1971 37),Z7127,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z546 91),(R Z4856 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6126,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7455,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3265⟩,⟨⟨(R Z723 u74 74),Z5176,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1501,Z6463,Z1501,Z1501⟩,(R u44 Z2441 44),Z3447⟩,⟨⟨Z826,Z5529,Z826,Z826⟩,⟨Z1630,Z6940,Z1630,Z1630⟩,(R u116 (R Z2699 u100 100) 116),Z3692⟩⟩,⟨⟨⟨Z334,(R Z4740 u8 8),Z334,Z334⟩,⟨(R u54 Z1115 54),Z5869,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R Z2036 u8 8) u36 36),Z7301,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R Z3101 u108 108)⟩,⟨⟨Z639,(R Z4888 u8 8),Z639,Z639⟩,⟨(R u27 Z1363 27),Z6250,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2316 101),Z7514,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3282⟩,⟨⟨Z753,Z5291,Z753,Z753⟩,⟨Z1520,Z6529,Z1520,Z1520⟩,Z2465,Z3510⟩,⟨⟨Z897,Z5605,Z897,Z897⟩,⟨Z1655,Z6983,Z1655,Z1655⟩,(R u55 (R Z2829 u53 53) 55),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,(R (R Z5613 u36 36) u100 100),Z905,Z905⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7001,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u55 (R u54 Z2862 54) 55)⟩,⟨⟨(R Z350 u69 69),(R Z4756 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1127 85),Z5918,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2057,Z7312,Z2057,Z2057⟩,(R u57 Z3117 57)⟩,⟨⟨Z647,Z4908,Z647,Z647⟩,⟨(R u91 Z1380 91),Z6264,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2332,Z7533,Z2332,Z2332⟩,Z3293⟩,⟨⟨Z761,Z5338,Z761,Z761⟩,⟨Z1532,Z6571,Z1532,Z1532⟩,Z2476,Z3547⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3830,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z967 91),(R (R Z5716 u36 36) u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7063,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u57 Z2929 57)⟩,⟨⟨Z394,(R Z4809 u8 8),Z394,Z394⟩,⟨(R u85 Z1186 85),Z6057,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u98 Z2148 98),Z7365,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3174⟩,⟨⟨Z679,(R (R Z5017 u36 36) u100 100),Z679,Z679⟩,⟨(R u27 Z1400 27),Z6319,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2380,Z7662,Z2380,Z2380⟩,Z3319⟩,⟨⟨Z789,(R (R Z5433 u36 36) u100 100),Z789,Z789⟩,⟨(R u27 Z1554 27),Z6626,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u54 Z2559 54),Z3596⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3874,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u116 Z1028 116),(R (R Z5760 u36 36) u100 100),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1935 101),Z7094,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u10 Z480 10),(R Z4835 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1237,Z6084,Z1237,Z1237⟩,⟨(R u44 Z2224 44),Z7425,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3211⟩,⟨⟨Z705,Z5135,Z705,Z705⟩,⟨(R u85 Z1475 85),Z6378,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2430,Z7771,Z2430,Z2430⟩,Z3390⟩,⟨⟨Z814,Z5484,Z814,Z814⟩,⟨(R u91 Z1596 91),Z6921,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2675 116),Z3649⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4363,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5818,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1986 101),Z7146,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4863 u8 8) u36 36) u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,Z6139,Z1307,Z1307⟩,⟨(R u37 Z2285 37),Z7467,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3270⟩,⟨⟨Z729,Z5215,Z729,Z729⟩,⟨Z1506,Z6490,Z1506,Z1506⟩,(R u44 Z2447 44),Z3465⟩,⟨⟨(R u65 Z859 65),(R (R Z5544 u36 36) u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,Z6950,Z1641,Z1641⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z918,Z5630,Z918,Z918⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),Z7010,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100)⟩,(R u55 Z2869 55)⟩,⟨⟨Z382,(R Z4761 u8 8),Z382,Z382⟩,⟨Z1135,Z6038,Z1135,Z1135⟩,⟨Z2061,Z7334,Z2061,Z2061⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z666 u69 69),Z4914,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1385 91),Z6276,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),Z7545,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3299⟩,⟨⟨Z770,Z5350,Z770,Z770⟩,⟨Z1540,Z6580,Z1540,Z1540⟩,(R Z2483 u108 108),Z3563⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3840,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,Z5735,Z989,Z989⟩,⟨(R u37 Z1881 37),Z7071,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z398 68),(R Z4814 u8 8),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1202,Z6067,Z1202,Z1202⟩,⟨(R u44 Z2172 44),Z7376,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3187⟩,⟨⟨(R u10 Z683 10),Z5035,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1422 91),Z6327,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2398,Z7681,Z2398,Z2398⟩,Z3341⟩,⟨⟨(R Z799 u8 8),Z5447,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),Z6886,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 (R u98 Z2581 98) 116),Z3603⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),Z3881,(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨(R u116 Z1033 116),(R (R Z5767 u36 36) u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1958,Z7112,Z1958,Z1958⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 Z484 10),(R (R (R Z4839 u8 8) u36 36) u100 100),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1249,Z6108,Z1249,Z1249⟩,⟨(R u44 Z2233 44),Z7433,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3247⟩,⟨⟨Z712,(R (R Z5156 u36 36) u100 100),Z712,Z712⟩,⟨(R u85 Z1482 85),Z6450,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2434,Z7790,Z2434,Z2434⟩,Z3417⟩,⟨⟨Z818,Z5508,Z818,Z818⟩,⟨Z1614,Z6927,Z1614,Z1614⟩,(R u116 Z2684 116),Z3665⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4575 u36 36) u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u54 Z1108 54),Z5829,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u101 Z1999 101),Z7162,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R (R Z4867 u8 8) u36 36) u100 100),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1344,Z6150,Z1344,Z1344⟩,⟨(R u37 Z2296 37),Z7501,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3274⟩,⟨⟨Z738,(R (R Z5270 u36 36) u100 100),Z738,Z738⟩,⟨Z1512,Z6500,Z1512,Z1512⟩,Z2451,Z3472⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5568,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1648,Z6958,Z1648,Z1648⟩,(R u54 (R (R Z2778 u38 38) u53 53) 54),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z930 u66 66),Z5662,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1765,Z7026,Z1765,Z1765⟩,Z2879⟩,⟨⟨(R u68 Z386 68),(R Z4777 u8 8),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u55 Z1158 55),Z6043,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u57 Z2083 57),Z7342,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z3144 121)⟩,⟨⟨Z671,(R (R Z4981 u36 36) u100 100),Z671,Z671⟩,⟨(R u91 Z1390 91),Z6302,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),Z7637,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3310⟩,⟨⟨Z774,Z5371,Z774,Z774⟩,⟨Z1546,Z6606,Z1546,Z1546⟩,(R Z2487 u108 108),Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1014 u4 4) u52 52),Z5746,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1891 101),Z7077,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4821 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1219,Z6071,Z1219,Z1219⟩,⟨Z2196,Z7399,Z2196,Z2196⟩,Z3197⟩,⟨⟨Z687,Z5090,Z687,Z687⟩,⟨(R u91 Z1426 91),Z6356,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z7704,Z2406,Z2406⟩,Z3376⟩,⟨⟨Z805,Z5462,Z805,Z805⟩,⟨(R u27 Z1572 27),Z6892,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2594,Z3615⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3891,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1070 85),(R (R Z5773 u36 36) u100 100),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1962 37),Z7120,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4849 u8 8) u36 36) u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6114,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7439,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z719 u74 74),Z5171,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u85 Z1493 85),Z6460,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2438,Z7836,Z2438,Z2438⟩,Z3443⟩,⟨⟨Z822,Z5518,Z822,Z822⟩,⟨Z1626,Z6935,Z1626,Z1626⟩,(R u116 (R Z2696 u100 100) 116),Z3689⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4733 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1112,Z5848,Z1112,Z1112⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7296,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R Z3074 u52 52)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4885 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1356 u74 74),Z6238,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2310 101),Z7507,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3279⟩,⟨⟨Z750,Z5285,Z750,Z750⟩,⟨Z1516,Z6504,Z1516,Z1516⟩,Z2455,Z3491⟩,⟨⟨Z888,Z5591,Z888,Z888⟩,⟨Z1652,Z6976,Z1652,Z1652⟩,(R u55 Z2815 55),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z935 u66 66),(R (R Z5709 u36 36) u100 100),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1791,Z7056,Z1791,Z1791⟩,Z2905⟩,⟨⟨(R u68 Z390 68),(R Z4802 u8 8),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u85 Z1176 85),Z6047,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2100 121),Z7348,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u54 Z3166 54)⟩,⟨⟨Z675,Z5011,Z675,Z675⟩,⟨(R u27 Z1396 27),Z6313,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2374,Z7654,Z2374,Z2374⟩,Z3314⟩,⟨⟨Z780,(R (R Z5381 u36 36) u100 100),Z780,Z780⟩,⟨Z1550,Z6610,Z1550,Z1550⟩,(R u121 Z2523 121),Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1022 116),Z5750,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1901 101),Z7086,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4828 u8 8) u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,Z6079,Z1232,Z1232⟩,⟨(R Z2219 u108 108),Z7405,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3206 u118 118)⟩,⟨⟨Z691,(R (R Z5117 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1468 u21 21),Z6368,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2415,Z7718,Z2415,Z2415⟩,Z3384⟩,⟨⟨Z809,(R (R Z5469 u36 36) u100 100),Z809,Z809⟩,⟨(R u91 Z1586 91),Z6900,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2623 116),Z3642⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4327,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z5784 u36 36) u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z7137,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z548 91),(R Z4857 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6134,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z7456,Z2276,Z2276⟩,Z3266⟩,⟨⟨Z724,Z5177,Z724,Z724⟩,⟨Z1502,Z6464,Z1502,Z1502⟩,(R u44 Z2442 44),Z3449⟩,⟨⟨Z827,Z5530,Z827,Z827⟩,⟨Z1631,Z6941,Z1631,Z1631⟩,(R u101 (R u85 Z2745 85) 101),Z3694⟩⟩,⟨⟨⟨Z346,(R Z4747 u8 8),Z346,Z346⟩,⟨(R u85 Z1122 85),Z5870,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7302,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z3105⟩,⟨⟨Z640,(R Z4899 u8 8),Z640,Z640⟩,⟨(R u27 Z1364 27),Z6252,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2317 101),Z7516,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3283⟩,⟨⟨Z754,Z5294,Z754,Z754⟩,⟨Z1521,Z6531,Z1521,Z1521⟩,Z2469,Z3512⟩,⟨⟨Z898,Z5606,Z898,Z898⟩,⟨Z1656,Z6984,Z1656,Z1656⟩,(R u55 (R Z2830 u53 53) 55),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z906,(R (R Z5616 u36 36) u100 100),Z906,Z906⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7003,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u55 (R u54 Z2863 54) 55)⟩,⟨⟨(R Z352 u69 69),(R Z4757 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1129 85),Z6030,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2058 u100 100),Z7314,(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R u57 Z3118 57)⟩,⟨⟨Z648,Z4910,Z648,Z648⟩,⟨(R u91 Z1381 91),Z6269,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2339,Z7534,Z2339,Z2339⟩,Z3294⟩,⟨⟨Z764,Z5340,Z764,Z764⟩,⟨Z1533,Z6572,Z1533,Z1533⟩,Z2477,Z3548⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z5725,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7067,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u121 Z2930 121)⟩,⟨⟨Z395,(R Z4810 u8 8),Z395,Z395⟩,⟨(R u85 Z1188 85),Z6058,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u98 Z2160 98),Z7369,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u54 Z3175 54)⟩,⟨⟨Z680,(R (R Z5018 u36 36) u100 100),Z680,Z680⟩,⟨(R u27 Z1401 27),Z6320,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z7666,Z2382,Z2382⟩,Z3327⟩,⟨⟨Z793,Z5435,Z793,Z793⟩,⟨(R u27 Z1558 27),Z6627,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2565 u34 34) u52 52),Z3599⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3875,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u68 Z1029 68),(R (R Z5761 u36 36) u100 100),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7107,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z481 10),(R Z4836 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1238,Z6098,Z1238,Z1238⟩,⟨(R u44 Z2227 44),Z7426,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u55 Z3219 55)⟩,⟨⟨Z706,Z5141,Z706,Z706⟩,⟨Z1476,Z6384,Z1476,Z1476⟩,⟨Z2431,Z7775,Z2431,Z2431⟩,Z3412⟩,⟨⟨Z815,Z5490,Z815,Z815⟩,⟨(R u91 Z1597 91),Z6923,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2677 116),Z3651⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4463,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1095,Z5819,Z1095,Z1095⟩,⟨(R u101 Z1988 101),Z7147,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4864 u8 8) u36 36) u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u10 Z1321 10),Z6140,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u37 Z2290 37),Z7474,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3271⟩,⟨⟨Z732,(R (R Z5237 u36 36) u100 100),Z732,Z732⟩,⟨Z1507,Z6492,Z1507,Z1507⟩,(R u44 Z2448 44),Z3469⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z5547 u36 36) u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1642,Z6951,Z1642,Z1642⟩,(R u54 (R Z2775 u53 53) 54),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z920,Z5636,Z920,Z920⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),Z7011,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100)⟩,(R u54 Z2873 54)⟩,⟨⟨Z383,(R Z4771 u8 8),Z383,Z383⟩,⟨Z1138,Z6040,Z1138,Z1138⟩,⟨(R Z2062 u100 100),Z7335,(R Z2062 u100 100),(R Z2062 u100 100)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z668 u69 69),Z4923,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1387 91),Z6292,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),Z7552,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3304⟩,⟨⟨Z771,Z5352,Z771,Z771⟩,⟨Z1543,Z6582,Z1543,Z1543⟩,(R Z2484 u108 108),Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3841,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1011 u52 52),Z5736,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1882 37),Z7073,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z399,(R Z4815 u8 8),Z399,Z399⟩,⟨Z1203,Z6068,Z1203,Z1203⟩,⟨(R u44 Z2175 44),Z7383,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3188⟩,⟨⟨(R u10 Z684 10),(R (R Z5063 u36 36) u100 100),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1423 91),Z6329,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,Z7697,Z2401,Z2401⟩,Z3372⟩,⟨⟨(R Z801 u8 8),Z5452,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1566 27),Z6887,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2582 116),Z3604⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z3882,(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨(R u116 (R u68 Z1034 68) 116),(R (R Z5770 u36 36) u100 100),(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u37 Z1959 37),Z7113,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u10 Z485 10),(R Z4842 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1252,Z6110,Z1252,Z1252⟩,⟨(R u44 Z2235 44),Z7435,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3258 u119 119)⟩,⟨⟨Z713,Z5161,Z713,Z713⟩,⟨Z1483,Z6451,Z1483,Z1483⟩,⟨Z2435,Z7803,Z2435,Z2435⟩,Z3418⟩,⟨⟨Z819,Z5509,Z819,Z819⟩,⟨Z1620,Z6931,Z1620,Z1620⟩,(R u116 Z2686 116),Z3666⟩⟩,⟨⟨⟨Z300,Z4633,Z300,Z300⟩,⟨Z1109,Z5833,Z1109,Z1109⟩,⟨(R Z2009 u119 119),Z7166,(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u44 Z584 44),(R Z4876 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1348,Z6152,Z1348,Z1348⟩,⟨Z2299,Z7503,Z2299,Z2299⟩,Z3275⟩,⟨⟨Z739,(R (R Z5271 u36 36) u100 100),Z739,Z739⟩,⟨Z1513,Z6501,Z1513,Z1513⟩,(R u44 Z2452 44),Z3475⟩,⟨⟨Z883,Z5578,Z883,Z883⟩,⟨Z1649,Z6971,Z1649,Z1649⟩,(R u54 (R Z2779 u38 38) 54),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z932 u66 66),(R (R Z5671 u36 36) u100 100),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1786 u36 36),Z7030,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u116 Z2902 116)⟩,⟨⟨Z387,(R Z4780 u8 8),Z387,Z387⟩,⟨(R u55 Z1167 55),Z6044,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2086,Z7344,Z2086,Z2086⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z672 10),Z4983,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1393 91),Z6304,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,Z7638,Z2367,Z2367⟩,Z3311⟩,⟨⟨Z775,Z5372,Z775,Z775⟩,⟨Z1547,Z6607,Z1547,Z1547⟩,(R u57 Z2490 57),Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1015 u4 4) u52 52),Z5747,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u101 Z1892 101),Z7081,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4825 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1224 u8 8),Z6072,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2207,Z7400,Z2207,Z2207⟩,Z3200⟩,⟨⟨(R u10 Z688 10),Z5099,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1428 91),Z6358,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,Z7706,Z2407,Z2407⟩,Z3378⟩,⟨⟨Z806,Z5463,Z806,Z806⟩,⟨(R u91 Z1580 91),Z6893,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u55 Z2606 55),Z3616⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3995 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1072 85),(R (R Z5778 u36 36) u100 100),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1969 37),Z7122,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z541 91),(R Z4852 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6122,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2246 44),Z7443,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3263 u119 119)⟩,⟨⟨(R Z720 u74 74),Z5174,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1496,Z6461,Z1496,Z1496⟩,Z2439,Z3445⟩,⟨⟨Z823,Z5519,Z823,Z823⟩,⟨Z1628,Z6937,Z1628,Z1628⟩,(R u116 (R Z2697 u100 100) 116),Z3690⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4736 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u54 Z1113 54),Z5849,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7298,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u116 Z3089 116)⟩,⟨⟨Z618,(R Z4886 u8 8),Z618,Z618⟩,⟨(R Z1357 u74 74),Z6246,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2311 101),Z7511,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3280⟩,⟨⟨Z751,Z5287,Z751,Z751⟩,⟨Z1518,Z6514,Z1518,Z1518⟩,Z2463,Z3495⟩,⟨⟨Z892,(R (R Z5598 u36 36) u100 100),Z892,Z892⟩,⟨Z1653,Z6977,Z1653,Z1653⟩,(R u55 Z2824 55),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),(R (R Z5710 u36 36) u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1811,Z7057,Z1811,Z1811⟩,(R (R Z2909 u118 118) u119 119)⟩,⟨⟨(R u68 Z391 68),(R (R (R Z4803 u8 8) u36 36) u100 100),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u85 Z1177 85),Z6048,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2106 121),Z7352,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u54 Z3167 54)⟩,⟨⟨(R u10 Z676 10),(R (R Z5012 u36 36) u100 100),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1397 27),Z6314,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2376,Z7655,Z2376,Z2376⟩,Z3315⟩,⟨⟨Z781,Z5390,Z781,Z781⟩,⟨Z1551,Z6611,Z1551,Z1551⟩,(R Z2537 u97 97),Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z5751,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7087,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z455 u74 74),(R Z4830 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1234,Z6080,Z1234,Z1234⟩,⟨(R Z2220 u108 108),Z7406,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3208 u118 118)⟩,⟨⟨Z699,Z5120,Z699,Z699⟩,⟨(R Z1469 u21 21),Z6370,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2416,Z7722,Z2416,Z2416⟩,Z3385⟩,⟨⟨Z810,(R (R Z5470 u36 36) u100 100),Z810,Z810⟩,⟨(R u91 Z1590 91),Z6917,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2630 116),Z3644⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4331 u36 36) u100 100),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5785 u36 36) u100 100),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z7139,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z550 91),(R Z4858 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6136,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),Z7460,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3267⟩,⟨⟨Z726,Z5188,Z726,Z726⟩,⟨Z1503,Z6470,Z1503,Z1503⟩,Z2443,Z3460⟩,⟨⟨Z828,Z5537,Z828,Z828⟩,⟨Z1632,Z6945,Z1632,Z1632⟩,(R u101 (R u85 Z2746 85) 101),Z3696⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4752 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1123 85),Z5871,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2046,Z7308,Z2046,Z2046⟩,(R u57 Z3106 57)⟩,⟨⟨Z643,(R Z4900 u8 8),Z643,Z643⟩,⟨(R u27 Z1377 27),Z6258,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z7517,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3284⟩,⟨⟨Z758,Z5327,Z758,Z758⟩,⟨Z1525,Z6532,Z1525,Z1525⟩,Z2470,Z3515⟩,⟨⟨Z899,Z5607,Z899,Z899⟩,⟨Z1657,Z6986,Z1657,Z1657⟩,(R u55 Z2831 55),Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29792 ok29792)
