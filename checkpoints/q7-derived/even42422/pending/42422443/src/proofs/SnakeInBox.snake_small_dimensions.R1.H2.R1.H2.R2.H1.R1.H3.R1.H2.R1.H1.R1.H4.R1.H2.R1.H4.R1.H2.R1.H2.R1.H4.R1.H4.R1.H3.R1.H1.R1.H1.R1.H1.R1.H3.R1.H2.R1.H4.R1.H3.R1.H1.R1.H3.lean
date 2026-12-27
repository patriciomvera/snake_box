import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s17934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150593962542034059310) (lf 57349) (lf 57349)) (lf 4094009381) (lf 1549291054145634328) (lf 141304224751809)) (node (node (lf 14027071631) (lf 13960110160) (lf 14027071631) (lf 14027071631)) (lf 12953526453) (lf 1013431976714698912) (lf 3162443)) (node (node (lf 4093878299) (lf 122056528871456) (lf 4093878299) (lf 4093878299)) (lf 9298023808194401632412) (lf 7181459499) (lf 7822284261949826400280)) (node (node (lf 15101075617) (lf 140753058660456) (lf 15101075617) (lf 15101075617)) (lf 936859236700815496) (lf 113643749955258445950943288) (lf 1144024266984898588))) (node (node (node (lf 1089541) (lf 9298023806540972556346) (lf 1089541) (lf 1089541)) (lf 1071961176664227982) (lf 15101305045) (lf 3326217)) (node (node (lf 5704491033) (lf 936857586157355078) (lf 5704491033) (lf 5704491033)) (lf 138001528627387) (lf 64328208785445) (lf 3342681)) (node (node (lf 52229017165839) (lf 13288128554) (lf 52229017165839) (lf 52229017165839)) (lf 17114325167) (lf 139654017630382) (lf 7822131141761518780444)) (node (node (lf 99517413499043) (lf 7674737335355692335136) (lf 99517413499043) (lf 99517413499043)) (lf 6375989319) (lf 70926889492573) (lf 7822194198753371848744))) (node (node (node (lf 4764852231) (lf 1144030867007455316) (lf 4764852231) (lf 4764852231)) (lf 1466531) (lf 123160269340830) (lf 3326241)) (node (node (lf 14429708439) (lf 130851011411976) (lf 14429708439) (lf 14429708439)) (lf 33539064438813) (lf 131407277777123) (lf 3391859)) (node (node (lf 7010483411371519295630) (lf 108864805060676) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1153027620231119008) (lf 2056439) (lf 6862963500321660567580)) (node (node (lf 11745435815) (lf 8707854102468317904964) (lf 11745435815) (lf 11745435815)) (lf 6241820755) (lf 9445872510601273245884) (lf 9150611973642008690728))) (node (node (node (lf 13490135177) (lf 8412724221582542372950) (lf 13490135177) (lf 13490135177)) (lf 1515671) (lf 8657838173) (lf 3178813)) (node (node (lf 101165808427144) (lf 87971265249306) (lf 101165808427144) (lf 101165808427144)) (lf 103916399665325) (lf 8121032805) (lf 1008923970718318603)) (node (node (lf 10805829789) (lf 122059750096976) (lf 10805829789) (lf 10805829789)) (lf 12027736550504854511682) (lf 16980549813) (lf 9150395794262824747036)) (node (lf 128104447385737) (lf 122609976533143) (lf 8658083905) (lf 1144024268058640428)))) (node (node (node (node (lf 286727) (lf 8264979113515059462196) (lf 286727) (lf 286727)) (lf 15839232173) (lf 8255152219) (lf 9482770506747171569856)) (node (node (lf 13959954574) (lf 15570108467) (lf 13959954574) (lf 13959954574)) (lf 12953526441) (lf 6913040483) (lf 3342667)) (node (node (lf 6241394717) (lf 140748226822176) (lf 6241394717) (lf 6241394717)) (lf 4362592315) (lf 8389501029) (lf 1008916277895102488)) (node (node (lf 2886000675) (lf 936826793187688462) (lf 2886000675) (lf 2886000675)) (lf 876635) (lf 1153058410315284712) (lf 9150593952646429409308))) (node (node (node (lf 303109) (lf 954873085050912832) (lf 303109) (lf 303109)) (lf 4362461225) (lf 1826911) (lf 3260687)) (node (node (lf 10182981059645553180690) (lf 78074452492296) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 1126004373065261234) (lf 130307497681061) (lf 3277149)) (node (node (lf 88521357615247) (lf 15570108458) (lf 88521357615247) (lf 88521357615247)) (lf 8657575997) (lf 909393) (lf 9371657643955939688476)) (node (node (lf 125906229469349) (lf 8707800039481580060704) (lf 125906229469349) (lf 125906229469349)) (lf 7449731087) (lf 114852675792889672658419772) (lf 7822284270745919422504))) (node (node (node (lf 13355786375) (lf 1026943873765376096) (lf 13355786375) (lf 13355786375)) (lf 93091568025198314593337380) (lf 1843297) (lf 3244331)) (node (node (lf 2214797335) (lf 90169483231246) (lf 2214797335) (lf 2214797335)) (lf 35738221977629) (lf 128108608413863) (lf 3375481)) (node (node (lf 1318945) (lf 127556503011396) (lf 1318945) (lf 1318945)) (lf 680003) (lf 1728691) (lf 8264916049926136627228)) (node (node (lf 8486285992611741450374) (lf 8707800060372300988486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 696389) (lf 141304358887647) (lf 8264952087519248678956))) (node (node (node (lf 122891) (lf 9150621013826612281444) (lf 122891) (lf 122891)) (lf 1466519) (lf 70925010313249) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 114359544709146) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 139100906021037) (lf 128108608659625) (lf 7822122132363240767512)) (node (node (lf 106113677910169) (lf 140751448047696) (lf 106113677910169) (lf 106113677910169)) (lf 127008023060679) (lf 9298276040562678857908) (lf 8264979100320919928860)) (node (lf 1044928033423917192) (lf 1108007568553853078) (lf 8658067553) (lf 8486511174787770613804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298023803242437673012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7449468943) (lf 53332555767837) (lf 3162371)) (node (node (lf 188435) (lf 15839158380) (lf 188435) (lf 188435)) (lf 16711622825) (lf 15369789603) (lf 3260753)) (node (node (lf 121506840682651) (lf 114360215797796) (lf 121506840682651) (lf 121506840682651)) (lf 12953575611) (lf 16980484269) (lf 8265096191712208519192)) (node (node (lf 1017911383462019235) (lf 8707863079980758712334) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1941713) (lf 1153058410315186360) (lf 9150611967044938924060))) (node (node (node (lf 13221568645) (lf 8265105220901695832128) (lf 13221568645) (lf 13221568645)) (lf 368681) (lf 69825364418591) (lf 3326229)) (node (node (lf 2080579607) (lf 103363220307976) (lf 2080579607) (lf 2080579607)) (lf 1548349) (lf 128108474179749) (lf 3277151)) (node (node (lf 122606352326807) (lf 107764756545596) (lf 122606352326807) (lf 122606352326807)) (lf 141300197744801) (lf 1056873) (lf 7084306414808068325404)) (node (node (lf 125906229436549) (lf 9445732852826087604256) (lf 125906229436549) (lf 125906229436549)) (lf 1843409) (lf 141304224768237) (lf 1026930677478359080))) (node (node (node (lf 13355901063) (lf 1117018065336205412) (lf 13355901063) (lf 13355901063)) (lf 846777897163571364) (lf 53332690051105) (lf 3309873)) (node (node (lf 2214797321) (lf 108861181181966) (lf 2214797321) (lf 2214797321)) (lf 68723839311901) (lf 9076870067985174806694) (lf 3187075)) (node (node (lf 35736342749209) (lf 114362497499206) (lf 35736342749209) (lf 35736342749209)) (lf 1459212463387459588) (lf 8121131061) (lf 7084333436405832597532)) (node (node (lf 7046766629) (lf 8707863116264642429008) (lf 7046766629) (lf 7046766629)) (lf 134155184283858) (lf 140204578693311) (lf 9297996777246626889772))) (node (node (node (lf 9961593097067773902854) (lf 12013797408) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 2023575) (lf 70925010214945) (lf 3260741)) (node (node (lf 86871888846994) (lf 130852219371546) (lf 86871888846994) (lf 86871888846994)) (lf 139101174472885) (lf 136904835899561) (lf 8264898033328603856920)) (node (node (lf 10805813401) (lf 130856648556636) (lf 10805813401) (lf 10805813401)) (lf 126457260597382) (lf 2040055) (lf 8265006121918684200988)) (node (lf 90068884478223274941366282) (lf 5839167513) (lf 70926620958785) (lf 9150611975841031946284)))) (node (node (node (node (lf 1204359) (lf 1144024268595511348) (lf 1204359) (lf 1204359)) (lf 104465350049934) (lf 12839366271999406669852) (lf 3178761)) (node (node (lf 14161207443) (lf 936847139119169562) (lf 14161207443) (lf 14161207443)) (lf 33539064422427) (lf 55531981545509) (lf 3408215)) (node (node (lf 990895282853224602) (lf 129753378816036) (lf 990895282853224602) (lf 990895282853224602)) (lf 12819325103) (lf 17047609574) (lf 8486511163792654336024)) (node (node (lf 88255274378863047984037892) (lf 7305793443383040573466) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5436465223) (lf 17114833147) (lf 8264898036627138740254))) (node (node (node (lf 1543577607) (lf 9298276011418640646208) (lf 1543577607) (lf 1543577607)) (lf 434227) (lf 140202833862871) (lf 3490079)) (node (node (lf 14429659287) (lf 120955406614536) (lf 14429659287) (lf 14429659287)) (lf 68723839311931) (lf 9003074085041039229092) (lf 3375461)) (node (node (lf 87421577519247) (lf 122058407919676) (lf 87421577519247) (lf 87421577519247)) (lf 141300197695649) (lf 111830139851395718072385586) (lf 8486258964412544385052)) (node (node (lf 8412526037914533249156) (lf 8560172059089269456956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14295916691) (lf 141304224522429) (lf 8412724196293774934056))) (node (node (node (lf 1188972292462395396) (lf 8265105231896812109908) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 93696104730989123072213014) (lf 70925010329681) (lf 3359031)) (node (node (lf 87971199107208) (lf 127552879132686) (lf 87971199107208) (lf 87971199107208)) (lf 68723570745373) (lf 57731273498665) (lf 3441021)) (node (node (lf 10625756950164884652056) (lf 129755660517446) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15369576645) (lf 16712114389) (lf 6862999529118679597084)) (node (node (lf 128104447402149) (lf 9445777921807710224476) (lf 128104447402149) (lf 128104447402149)) (lf 103367511432038389123694614) (lf 8658083965) (lf 9150449846254446313516))) (node (node (node (lf 11745353871) (lf 13154803780) (lf 11745353871) (lf 11745353871)) (lf 8120639541) (lf 141302345490593) (lf 3211591)) (node (node (lf 1286173) (lf 107762877497376) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 1117020815994978472) (lf 9297933715856727310360)) (node (node (lf 123708011454621) (lf 130856782774366) (lf 123708011454621) (lf 123708011454621)) (lf 128107132035271) (lf 2039929) (lf 1008916278163537948)) (node (lf 4094009387) (lf 8120967253) (lf 141304359002305) (lf 1008916279371497518))))) (node (node (node (node (node (lf 155653) (lf 9298167915131978907694) (lf 155653) (lf 155653)) (lf 7315234853) (lf 1549304248956256280) (lf 141304224555201)) (node (node (lf 14027071625) (lf 13959618640) (lf 14027071625) (lf 14027071625)) (lf 12416622761) (lf 9445746397716005126304) (lf 3195211)) (node (node (lf 6241361947) (lf 127554087092256) (lf 6241361947) (lf 6241361947)) (lf 9298010295745849426076) (lf 8255266859) (lf 8265006119719660945432)) (node (node (lf 8265006124671624773784) (lf 130857722298476) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1044949476249731208) (lf 141303956283625) (lf 8265096193911231774748))) (node (node (node (lf 73733) (lf 1135017069743407162) (lf 73733) (lf 73733)) (lf 3154485289) (lf 139103053717661) (lf 3162383)) (node (node (lf 5704687641) (lf 1153030368271532102) (lf 5704687641) (lf 5704687641)) (lf 138001394393243) (lf 107598678076773038304280612) (lf 3178845)) (node (node (lf 52228882915343) (lf 13959299114) (lf 52228882915343) (lf 52228882915343)) (lf 17114325151) (lf 909421) (lf 7895918118056491204636)) (node (node (lf 125906229436579) (lf 8117504229121800667168) (lf 125906229436579) (lf 125906229436579)) (lf 5302181903) (lf 70926889361469) (lf 8264916056523206393896))) (node (node (node (lf 9597689991) (lf 1008923977697722454) (lf 9597689991) (lf 9597689991)) (lf 1466515) (lf 139653010940062) (lf 3309861)) (node (node (lf 14429642887) (lf 140746616209416) (lf 14429642887) (lf 14429642887)) (lf 68723570860077) (lf 128108608643271) (lf 3424627)) (node (node (lf 8191210140627843104918) (lf 114362363281476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153027620096901280) (lf 2056403) (lf 7084324429206577840156)) (node (node (lf 15503532199) (lf 8781641078763290329156) (lf 15503532199) (lf 15503532199)) (lf 6241820741) (lf 2089087) (lf 9150620980841263448104))) (node (node (node (lf 13490266249) (lf 9150593984532266614870) (lf 13490266249) (lf 13490266249)) (lf 2023609) (lf 6510321697) (lf 3350935)) (node (node (lf 32437673631771) (lf 103364428267546) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 7047258153) (lf 5829873772398985314328)) (node (node (lf 106113677910173) (lf 127557308317776) (lf 106113677910173) (lf 106113677910173)) (lf 12027664488512300269574) (lf 16443547861) (lf 9297969746852769595420)) (node (lf 128105521160329) (lf 1108007568553951430) (lf 70927023611969) (lf 8265096202707324796972)))) (node (node (node (node (lf 286739) (lf 9297996781644673400884) (lf 286739) (lf 286739)) (lf 1433647) (lf 6241869851) (lf 1157564759124213952)) (node (node (lf 114359947870344) (lf 15570722920) (lf 114359947870344) (lf 114359947870344)) (lf 12953526425) (lf 7181475939) (lf 3178833)) (node (node (lf 51131384602653) (lf 11006197796) (lf 51131384602653) (lf 51131384602653)) (lf 4362592303) (lf 68726792429613) (lf 1117002668952191000)) (node (node (lf 6644129827) (lf 8707754993589701623822) (lf 6644129827) (lf 6644129827)) (lf 12175328519692063621130) (lf 9445854497302812360888) (lf 9298167905236374257692))) (node (node (node (lf 565253) (lf 1008916280579457088) (lf 565253) (lf 565253)) (lf 385065) (lf 69825498701911) (lf 3195157)) (node (node (lf 10182981059645284696068) (lf 87970057289736) (lf 10182981059645284696068) (lf 10182981059645284696068)) (lf 9224227824150620029082) (lf 134706081112293) (lf 3293533)) (node (node (lf 105014166282395) (lf 15838576682) (lf 105014166282395) (lf 105014166282395)) (lf 8657575969) (lf 893033) (lf 6346436651858344083484)) (node (node (lf 125905424130181) (lf 9445669802431304302624) (lf 125905424130181) (lf 125905424130181)) (lf 1712209) (lf 114852675792889672658288700) (lf 8265006128515753967656))) (node (node (node (lf 10134610055) (lf 1117015866312949856) (lf 10134610055) (lf 10134610055)) (lf 103916265447589) (lf 6510338141) (lf 3260715)) (node (node (lf 2214797321) (lf 9529802766) (lf 2214797321) (lf 2214797321)) (lf 68723839311925) (lf 131407143526599) (lf 3408249)) (node (node (lf 18144022470681) (lf 129755526299716) (lf 18144022470681) (lf 18144022470681)) (lf 811075) (lf 9224480056518695862450) (lf 9150359765465805717532)) (node (node (lf 1384489) (lf 8191345275000580702288) (lf 1384489) (lf 1384489)) (lf 6241820741) (lf 141304358887615) (lf 9297969755648862617644))) (node (node (node (lf 221195) (lf 9372081032898448162936) (lf 221195) (lf 221195)) (lf 1564839) (lf 8657838161) (lf 3178821)) (node (node (lf 102815008792731) (lf 120956614574106) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 136904835915977) (lf 8264843990133075312664)) (node (node (lf 12953329823) (lf 122060555403356) (lf 12953329823) (lf 12953329823)) (lf 127008023044231) (lf 991351) (lf 9297996768450533867548)) (node (lf 1044936279962468488) (lf 9076798001593970114710) (lf 8658067521) (lf 9150593961442522431532)))) (node (node (node (node (lf 1106053) (lf 954873084245606452) (lf 1106053) (lf 1106053)) (lf 61026049810447) (lf 68725987057693) (lf 3318163)) (node (node (lf 221203) (lf 16577822828) (lf 221203) (lf 221203)) (lf 16711622809) (lf 15504007331) (lf 3293521)) (node (node (lf 121508719730843) (lf 120957285662756) (lf 121508719730843) (lf 121508719730843)) (lf 12953575599) (lf 138554371768492) (lf 9150539907251877609496)) (node (node (lf 1351717) (lf 8707908115977032499214) (lf 1351717) (lf 1351717)) (lf 1810629) (lf 8523849851) (lf 9150620974244193681436))) (node (node (node (lf 13221798021) (lf 9150593972437638709312) (lf 13221798021) (lf 13221798021)) (lf 532525) (lf 105785658228184424664186958) (lf 3162395)) (node (node (lf 10268893331) (lf 107761266884616) (lf 10268893331) (lf 10268893331)) (lf 35738222026805) (lf 134706081079461) (lf 3318163)) (node (node (lf 105014166282383) (lf 108864268189756) (lf 105014166282383) (lf 105014166282383)) (lf 106115557171361) (lf 860241) (lf 900812294920142876)) (node (node (lf 6641602578041397330052) (lf 9445777888822361391136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15101206729) (lf 139105067180221) (lf 1117002670025932840))) (node (node (node (lf 13356032135) (lf 1144039663100477540) (lf 13356032135) (lf 13356032135)) (lf 9002857885867424759972) (lf 6510338129) (lf 3375413)) (node (node (lf 3825475609) (lf 114358739402766) (lf 3825475609) (lf 3825475609)) (lf 33538661785629) (lf 1908841) (lf 3219847)) (node (node (lf 53328528793625) (lf 120959567364166) (lf 53328528793625) (lf 53328528793625)) (lf 1459221259480481796) (lf 8389566517) (lf 7822203199355556839452)) (node (node (lf 57727112224777) (lf 9445732879214366670928) (lf 57727112224777) (lf 57727112224777)) (lf 134155184283844) (lf 140203773386943) (lf 900825490133614636))) (node (node (node (lf 9961593105863866925062) (lf 1466410) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 9076653869361316282518) (lf 141302345490653) (lf 3293509)) (node (node (lf 102265185861787) (lf 140747824168986) (lf 102265185861787) (lf 102265185861787)) (lf 106115557073053) (lf 1117020816129425608) (lf 7822194189957278826520)) (node (node (lf 123705863938201) (lf 140752253354076) (lf 123705863938201) (lf 123705863938201)) (lf 126458200121478) (lf 2089207) (lf 9150449837458353291292)) (node (lf 90068884532267570048622602) (lf 8120967255) (lf 8657838145) (lf 8264979110216524578862)))) (node (node (node (node (lf 1335431) (lf 8486511179185817124916) (lf 1335431) (lf 1335431)) (lf 130854635823270) (lf 12839492374438441861148) (lf 3211529)) (node (node (lf 14161240211) (lf 1112492472791433248) (lf 14161240211) (lf 14161240211)) (lf 34638576050203) (lf 59930430971941) (lf 3211609)) (node (node (lf 120958896808090) (lf 130852890460196) (lf 120958896808090) (lf 120958896808090)) (lf 12819325087) (lf 16040902830) (lf 9150593950447406153752)) (node (node (lf 95119098552483) (lf 8560226083593100328986) (lf 95119098552483) (lf 95119098552483)) (lf 6376005711) (lf 16980598971) (lf 8264925058224903012382))) (node (node (node (lf 2617319431) (lf 9372062987713613070400) (lf 2617319431) (lf 2617319431)) (lf 483379) (lf 140202833862815) (lf 3211553)) (node (node (lf 10671546515) (lf 122054918258696) (lf 10671546515) (lf 10671546515)) (lf 33539064504365) (lf 1892455) (lf 3359079)) (node (node (lf 122606218076303) (lf 127555966140476) (lf 122606218076303) (lf 122606218076303)) (lf 869299194305118368) (lf 2056437) (lf 9150341751067296202780)) (node (node (lf 8412526040113556504708) (lf 7674737355146901635140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430134419) (lf 139104664527037) (lf 8486511172588747358248))) (node (node (node (lf 9740061028098481635332) (lf 9150548947436481200212) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1515699) (lf 53332689952801) (lf 3408183)) (node (node (lf 101165808427158) (lf 129751902421006) (lf 101165808427158) (lf 101165808427158)) (lf 95509714830349899919622172) (lf 8121032807) (lf 3539325)) (node (node (lf 10625756967207516225564) (lf 130855172161606) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 125908377215173) (lf 16712114357) (lf 7084360458003596869660)) (node (node (lf 128104447402121) (lf 9445777922907221852254) (lf 128104447402121) (lf 128104447402121)) (lf 122609976631495) (lf 8658083961) (lf 9298023798844391161900))) (node (node (node (lf 95668115988614) (lf 13154312260) (lf 95668115988614) (lf 95668115988614)) (lf 4362543129) (lf 141302345474257) (lf 3227975)) (node (node (lf 2214830107) (lf 108862389141536) (lf 2214830107) (lf 2214830107)) (lf 139100905971869) (lf 7449976939) (lf 7822203197156533583896)) (node (node (lf 12953329817) (lf 140752387571806) (lf 12953329817) (lf 12953329817)) (lf 128106595147913) (lf 8658034805) (lf 1026930676673052700)) (node (lf 7315234859) (lf 6510256153) (lf 141304358969537) (lf 1144024268192858158))))) (node (node (node (node (node (lf 286725) (lf 7084387492795500675124) (lf 286725) (lf 286725)) (lf 130304812884133) (lf 6376104027) (lf 1157564759124410592)) (node (node (lf 10738581640) (lf 16577593424) (lf 10738581640) (lf 10738581640)) (lf 12416622745) (lf 1153045214564843680) (lf 3244363)) (node (node (lf 51131384569883) (lf 129753110380576) (lf 51131384569883) (lf 51131384569883)) (lf 9298023808193998979228) (lf 1941613) (lf 954873082366558232)) (node (node (lf 1335331) (lf 140753327095916) (lf 1335331) (lf 1335331)) (lf 745551) (lf 136905641238713) (lf 8265105201110486532124))) (node (node (node (lf 2483101701) (lf 1144024268998164538) (lf 2483101701) (lf 2483101701)) (lf 4362461229) (lf 16980353181) (lf 3211535)) (node (node (lf 5704687645) (lf 990906279244038224) (lf 5704687645) (lf 5704687645)) (lf 138001528610971) (lf 130307766132963) (lf 3195229)) (node (node (lf 86441664369572614550765582) (lf 14764703786) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1581121) (lf 909417) (lf 8264852999531353325596)) (node (node (lf 99517413531813) (lf 8191291205416773091360) (lf 99517413531813) (lf 99517413531813)) (lf 7449862223) (lf 68727329235005) (lf 8412490009113151242280))) (node (node (node (lf 10134560903) (lf 1117010368754810966) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 1144037465621446814) (lf 3162411)) (node (node (lf 7895918115861830975622) (lf 84671925010446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570860061) (lf 131407277777095) (lf 3539315)) (node (node (lf 8191210140627843072142) (lf 120959433146436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 565315) (lf 2056371) (lf 900814493943431196)) (node (node (lf 15503515811) (lf 9445777908613570691140) (lf 15503515811) (lf 15503515811)) (lf 7852499029) (lf 141304358985967) (lf 6862999537914772619308))) (node (node (node (lf 110512261243017) (lf 9298276029010826690656) (lf 110512261243017) (lf 110512261243017)) (lf 1564851) (lf 70925010313297) (lf 3408193)) (node (node (lf 85232590831888008332066826) (lf 107762474844186) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 139100906021045) (lf 66527500738601) (lf 6346382606463792283672)) (node (node (lf 123705863954589) (lf 129756331606096) (lf 123705863954589) (lf 123705863954589)) (lf 12027736546106338197510) (lf 16443547829) (lf 7084387479601361141788)) (node (lf 828755251310133384) (lf 1108007568553951382) (lf 8658067577) (lf 8265105209906579554348)))) (node (node (node (node (lf 548883) (lf 7822284277342989189172) (lf 548883) (lf 548883)) (lf 3154468879) (lf 6376087579) (lf 1157564758855778496)) (node (node (lf 13959954568) (lf 15570231400) (lf 13959954568) (lf 13959954568)) (lf 16711688377) (lf 106993846205060452603936802) (lf 3211601)) (node (node (lf 6241624093) (lf 107763145932836) (lf 6241624093) (lf 6241624093)) (lf 4362592287) (lf 16980484325) (lf 1144024266716463128)) (node (node (lf 11208532131) (lf 8781541969884674048014) (lf 11208532131) (lf 11208532131)) (lf 1712325) (lf 1153058410315284664) (lf 9371954881531346681884))) (node (node (node (lf 4630814725) (lf 1144024269400817728) (lf 4630814725) (lf 4630814725)) (lf 532527) (lf 53332690001951) (lf 3227925)) (node (node (lf 10182981059645553131524) (lf 90169080578056) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 1126003273486450842) (lf 130307766132901) (lf 3342685)) (node (node (lf 122606352326811) (lf 15972810794) (lf 122606352326811) (lf 122606352326811)) (lf 96718788228421268288241696) (lf 1056877) (lf 6420223628153316507676)) (node (node (lf 99517413499013) (lf 8191345248612301635616) (lf 99517413499013) (lf 99517413499013)) (lf 184724396580942) (lf 114852675792889672121417788) (lf 954873083440300072))) (node (node (node (lf 11208351879) (lf 1135030264822464608) (lf 11208351879) (lf 11208351879)) (lf 134702591025317) (lf 53332690051153) (lf 3309867)) (node (node (lf 270361) (lf 103363622961166) (lf 270361) (lf 270361)) (lf 35738221912093) (lf 131407143297191) (lf 3449251)) (node (node (lf 35736342749213) (lf 130855037943876) (lf 35736342749213) (lf 35736342749213)) (lf 1613893) (lf 8389599349) (lf 9297933718055750565916)) (node (node (lf 2751782949) (lf 8560280156475442823248) (lf 2751782949) (lf 2751782949)) (lf 1098999269653364932) (lf 141304358756543) (lf 7084387488397454164012))) (node (node (node (lf 352267) (lf 12013600776) (lf 352267) (lf 352267)) (lf 1564823) (lf 6510223393) (lf 3195205)) (node (node (lf 102814874558611) (lf 127553684439066) (lf 102814874558611) (lf 102814874558611)) (lf 106115557138605) (lf 136904835915945) (lf 6346436649659320827928)) (node (node (lf 15100813471) (lf 127558113624156) (lf 15100813471) (lf 15100813471)) (lf 126458200129735) (lf 974951) (lf 900825489059872796)) (node (lf 1044936279962452104) (lf 6510272597) (lf 8658034785) (lf 9298167914032467279916)))) (node (node (node (node (lf 1204357) (lf 1008916279774150708) (lf 1204357) (lf 1204357)) (lf 131403384938639) (lf 68725718556701) (lf 3547567)) (node (node (lf 1812127763) (lf 15973376110) (lf 1812127763) (lf 1812127763)) (lf 9150449853405299277976) (lf 126459139874978) (lf 3342673)) (node (node (lf 121508719763613) (lf 122056797306916) (lf 121508719763613) (lf 121508719763613)) (lf 12953575583) (lf 1957999) (lf 8265105198911463276568)) (node (node (lf 29140078370853) (lf 8781713106670514438158) (lf 29140078370853) (lf 29140078370853)) (lf 1941701) (lf 8389615723) (lf 9298275991627431346204))) (node (node (node (lf 1105927) (lf 9298167925027583557696) (lf 1105927) (lf 1105927)) (lf 532521) (lf 105784551419033653416149022) (lf 3195163)) (node (node (lf 10671562903) (lf 108860778528776) (lf 10671562903) (lf 10671562903)) (lf 35738222026797) (lf 130307497435301) (lf 3514795)) (node (node (lf 122606352326799) (lf 114361826410556) (lf 122606352326799) (lf 122606352326799)) (lf 141300197728441) (lf 1056849) (lf 8264898035527627112476)) (node (node (lf 8412526040113757855906) (lf 891820483057057834) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 102157552558725185994768402) (lf 141304224719085) (lf 1144024267790204968))) (node (node (node (lf 1122313) (lf 1144050658216755320) (lf 1122313) (lf 1122313)) (lf 1098981675520925874) (lf 8657838175) (lf 3391797)) (node (node (lf 88520954929289) (lf 120955809267726) (lf 88520954929289) (lf 88520954929289)) (lf 68723570810925) (lf 7047274597) (lf 3391869)) (node (node (lf 53330676293663) (lf 122059079008326) (lf 53330676293663) (lf 53330676293663)) (lf 11953940565910645915652) (lf 16980582645) (lf 9150368772665060474908)) (node (node (lf 7046766601) (lf 8560289170271767347292) (lf 7046766601) (lf 7046766601)) (lf 1761367) (lf 9445881521099733975230) (lf 8265006130714777223212))) (node (node (node (lf 9961593105864873598986) (lf 2023466) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 4362543157) (lf 123710025212065) (lf 3342661)) (node (node (lf 102265051635858) (lf 10737762336) (lf 102265051635858) (lf 102265051635858)) (lf 139101174472861) (lf 1117020816129425576) (lf 8264916047727113371672)) (node (node (lf 12953329821) (lf 127558247841886) (lf 12953329821) (lf 12953329821)) (lf 128106595147973) (lf 2023655) (lf 9298023790048298139676)) (node (lf 1417261) (lf 6510272537) (lf 141304359002361) (lf 7822284274044454305838)))) (node (node (node (node (lf 1335443) (lf 9298167918430513791028) (lf 1335443) (lf 1335443)) (lf 130853629116558) (lf 12839492372788973043740) (lf 3227913)) (node (node (lf 945853788618670227) (lf 936856486645727300) (lf 945853788618670227) (lf 945853788618670227)) (lf 94905178124558541550665770) (lf 57731139018789) (lf 3227993)) (node (node (lf 120958896832669) (lf 140748495257636) (lf 120958896832669) (lf 120958896832669)) (lf 17114325179) (lf 17047609518) (lf 6346391615862070296604)) (node (node (lf 99517145063587) (lf 7674584212968361459744) (lf 99517145063587) (lf 99517145063587)) (lf 7449747535) (lf 17114816699) (lf 1144024267119116318))) (node (node (node (lf 4764803079) (lf 9372081002112122585152) (lf 4764803079) (lf 4764803079)) (lf 1482931) (lf 140202699579551) (lf 3244321)) (node (node (lf 14429642899) (lf 127552476479496) (lf 14429642899) (lf 14429642899)) (lf 33539064504349) (lf 108203214782563847118798918) (lf 3506535)) (node (node (lf 122606218043535) (lf 130854501072956) (lf 122606218043535) (lf 122606218043535)) (lf 1153027620231151800) (lf 2007267) (lf 6420241642551826022428)) (node (node (lf 8412526040113757855876) (lf 8117459212916736180292) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 117661972979858) (lf 9445872513900345000124) (lf 9150593959243499175976))) (node (node (node (lf 1188972293469052932) (lf 8486511196778003169364) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 1564857) (lf 70925010329633) (lf 3522871)) (node (node (lf 101165338640520) (lf 130851414065166) (lf 101165338640520) (lf 101165338640520)) (lf 106115557187765) (lf 7047274537) (lf 3383707)) (node (node (lf 10625756967207516209176) (lf 140750776959046) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1026937276696404100) (lf 16980549861) (lf 900818891990007836)) (node (lf 101716168319113) (lf 122609976631447) (lf 70927023808577) (lf 1008916279237279788))) (node (node (node (lf 10805698697) (lf 13289021510) (lf 10805698697) (lf 10805698697)) (lf 8120705081) (lf 141302345474209) (lf 3260743)) (node (node (lf 33537319477275) (lf 114359947362336) (lf 33537319477275) (lf 33537319477275)) (lf 7084401006900703232156) (lf 7315742763) (lf 7084360455804573614104)) (node (node (lf 15100813465) (lf 129757942218856) (lf 15100813465) (lf 15100813465)) (lf 128106595131529) (lf 8121131113) (lf 1117002669220626460)) (node (lf 33538124898341) (lf 8120868889) (lf 141304358772929) (lf 8265096203806836424750))))) (node (node (node (node (node (lf 155655) (lf 900822192135553076) (lf 155655) (lf 155655)) (lf 15839109284) (lf 6241869907) (lf 1157564759124410560)) (node (node (lf 13959807112) (lf 14765416540) (lf 13959807112) (lf 13959807112)) (lf 16711622837) (lf 1153045214430625952) (lf 3260747)) (node (node (lf 4093911069) (lf 130852622024736) (lf 4093911069) (lf 4093911069)) (lf 1564735) (lf 7315742821) (lf 963880281621315608)) (node (node (lf 2885984291) (lf 140753461313646) (lf 2885984291) (lf 2885984291)) (lf 876623) (lf 141303956185273) (lf 9371909845535072895004))) (node (node (node (lf 4630585349) (lf 9298167921729048674362) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 1135030266232471708) (lf 3244303)) (node (node (lf 10182981046451145162756) (lf 1153049059969204328) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 855787295844221082) (lf 128108474425509) (lf 3244381)) (node (node (lf 88521357615255) (lf 14898937898) (lf 88521357615255) (lf 88521357615255)) (lf 4362575905) (lf 1056879) (lf 9150296715071022415900)) (node (node (lf 95119098552453) (lf 8560226086891635212320) (lf 95119098552453) (lf 95119098552453)) (lf 6375989263) (lf 68726792364093) (lf 8264952085320225423400))) (node (node (node (lf 11208302727) (lf 1144031966519083094) (lf 11208302727) (lf 11208302727)) (lf 4094074917) (lf 139652943757470) (lf 3195179)) (node (node (lf 1253401) (lf 87970459942926) (lf 1253401) (lf 1253401)) (lf 35738221977645) (lf 131407277777063) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 122058944790596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 581699) (lf 1859795) (lf 7822194192156302082076)) (node (node (lf 15503581351) (lf 8191291226307494019142) (lf 15503581351) (lf 15503581351)) (lf 761941) (lf 141304358985951) (lf 7084360466799689891884))) (node (node (node (lf 7379454317793297612932) (lf 9372063005305799114848) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1466535) (lf 53332555735073) (lf 3522881)) (node (node (lf 85232590957988797898440714) (lf 108861986488346) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103916399599773) (lf 8121032745) (lf 7084252369413516525592)) (node (node (lf 10805829785) (lf 130855843250256) (lf 10805829785) (lf 10805829785)) (lf 98531217821735768159698950) (lf 16443416757) (lf 900822190524940316)) (node (lf 1044936279962468516) (lf 1108003719927611542) (lf 70926889590849) (lf 8412724198492798189612)))) (node (node (node (node (lf 548899) (lf 8265006135112823734324) (lf 548899) (lf 548899)) (lf 7449468971) (lf 1810525) (lf 1157563659344150720)) (node (node (lf 1204243) (lf 16577790056) (lf 1204243) (lf 1204243)) (lf 12416524441) (lf 15504023779) (lf 3244369)) (node (node (lf 103914654638235) (lf 108862657576996) (lf 103914654638235) (lf 103914654638235)) (lf 4228341791) (lf 15906676909) (lf 7896161310237346398232)) (node (node (lf 15235063971) (lf 8707854072781503954958) (lf 15235063971) (lf 15235063971)) (lf 1810641) (lf 1121531563521933496) (lf 8486529180390187106332))) (node (node (node (lf 11074084997) (lf 8265096213702441074752) (lf 11074084997) (lf 11074084997)) (lf 4362444841) (lf 69825498701855) (lf 3277077)) (node (node (lf 10182981059645553180676) (lf 9127149576) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 1126004372998078618) (lf 134705812644005) (lf 3162463)) (node (node (lf 88521357582479) (lf 17180917802) (lf 88521357582479) (lf 88521357582479)) (lf 106115691421857) (lf 893009) (lf 6641584557038233780252)) (node (node (lf 125906229502117) (lf 9445723845626832846880) (lf 125906229502117) (lf 125906229502117)) (lf 1712329) (lf 114852675792886373586534460) (lf 1008916278968844328))) (node (node (node (lf 13355835527) (lf 1144037464077221984) (lf 13355835527) (lf 13355835527)) (lf 134702859460773) (lf 70925010329693) (lf 3326251)) (node (node (lf 204809) (lf 107761669537806) (lf 204809) (lf 204809)) (lf 68723839311917) (lf 9076843046387410583718) (lf 3539321)) (node (node (lf 53328528793629) (lf 140750642741316) (lf 53328528793629) (lf 53328528793629)) (lf 1459221260487139394) (lf 8121131109) (lf 9371720694350722990108)) (node (node (lf 2751766537) (lf 9445723872015111913552) (lf 2751766537) (lf 2751766537)) (lf 120960574963908) (lf 140204578824415) (lf 900822191598682156))) (node (node (node (lf 1171471) (lf 12013649934) (lf 1171471) (lf 1171471)) (lf 1368215) (lf 8657838113) (lf 3227973)) (node (node (lf 837756402579759250) (lf 129752707727386) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138589) (lf 128108608430249) (lf 7084306412609045069848)) (node (node (lf 123708011454623) (lf 129757136912476) (lf 123708011454623) (lf 123708011454623)) (lf 117661167575174) (lf 974935) (lf 7822284264148849655836)) (node (lf 90067113590792198824411146) (lf 8120885333) (lf 8658034753) (lf 8486529189186280128556)))) (node (node (node (node (lf 1335429) (lf 1135017069340753972) (lf 1335429) (lf 1335429)) (lf 131404458745999) (lf 12839492374438441861204) (lf 3383707)) (node (node (lf 10403111059) (lf 17181335680) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 1876069) (lf 3162451)) (node (node (lf 120957017759898) (lf 127554355527716) (lf 120957017759898) (lf 120957017759898)) (lf 17114341567) (lf 140203773452463) (lf 9150548914451132366872)) (node (node (lf 55528894341157) (lf 9445795893325266255886) (lf 55528894341157) (lf 55528894341157)) (lf 1941725) (lf 8389615675) (lf 9372062967922403770396))) (node (node (node (lf 1006706695) (lf 9371954901322555981888) (lf 1006706695) (lf 1006706695)) (lf 1369129474180087848) (lf 105785658228184424664121374) (lf 3359007)) (node (node (lf 10268893319) (lf 114358336749576) (lf 10268893319) (lf 10268893319)) (lf 35738222026781) (lf 134705543946405) (lf 3309923)) (node (node (lf 122608365609119) (lf 120958896275516) (lf 122608365609119) (lf 122608365609119)) (lf 141300197728417) (lf 1007733) (lf 8412471988117571960860)) (node (node (lf 8412490009117514285188) (lf 7305793462074738245692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14430150867) (lf 141304224653501) (lf 8265096200508301541416))) (node (node (node (lf 1188963496369373188) (lf 1144052857240010876) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1098979476296319140) (lf 6510338081) (lf 3522869)) (node (node (lf 101715631349897) (lf 122055320911886) (lf 101715631349897) (lf 101715631349897)) (lf 68723570810909) (lf 66527500755045) (lf 3416479)) (node (node (lf 53330676293661) (lf 127556637229126) (lf 53330676293661) (lf 53330676293661)) (lf 14295834821) (lf 16712114405) (lf 9297942725255005323292)) (node (node (lf 92919941079177) (lf 9445732885811436437596) (lf 92919941079177) (lf 92919941079177)) (lf 6376054855) (lf 2105473) (lf 8486367059599694495788))) (node (node (node (lf 10671480967) (lf 13153894451) (lf 10671480967) (lf 10671480967)) (lf 3825639449) (lf 141302345490641) (lf 3162439)) (node (node (lf 102265185853586) (lf 103364830920736) (lf 102265185853586) (lf 102265185853586)) (lf 103915996946589) (lf 1049465172316979368) (lf 8412490000317058220056)) (node (node (lf 15100813469) (lf 129757271130206) (lf 15100813469) (lf 15100813469)) (lf 110514274869385) (lf 2023639) (lf 954873082634993692)) (node (lf 3020251173) (lf 8120885273) (lf 141304359002337) (lf 954873083842953262)))) (node (node (node (node (lf 89070240841860) (lf 8265006138411358617658) (lf 89070240841860) (lf 89070240841860)) (lf 130854635823246) (lf 12839492374438441811996) (lf 3260681)) (node (node (lf 3557007385) (lf 1062957276212330564) (lf 3557007385) (lf 3557007385)) (lf 105016045559963) (lf 59930162274341) (lf 3277145)) (node (node (lf 1302559) (lf 13153894442) (lf 1302559) (lf 1302559)) (lf 12819226783) (lf 139654017630382) (lf 7084261378811794538524)) (node (node (lf 125905424130211) (lf 7674728328156437577760) (lf 125905424130211) (lf 125905424130211)) (lf 5436465167) (lf 139654890217658) (lf 900814494748737576))) (node (node (node (lf 2617368583) (lf 1008922878186094676) (lf 2617368583) (lf 2617368583)) (lf 1532083) (lf 139653010940118) (lf 3277089)) (node (node (lf 10671546503) (lf 129751499767816) (lf 10671546503) (lf 10671546503)) (lf 68723570860085) (lf 108203214782563847118798886) (lf 3285391)) (node (node (lf 122608365592719) (lf 140750105870396) (lf 122608365592719) (lf 122608365592719)) (lf 1153027620231151776) (lf 2007251) (lf 6641602571436743295004)) (node (node (lf 6912598055) (lf 8560226106682844512324) (lf 6912598055) (lf 6912598055)) (lf 1744981) (lf 9445872513899808129212) (lf 8486529186987256873000))) (node (node (node (lf 11342651529) (lf 9150593983432754987092) (lf 11342651529) (lf 11342651529)) (lf 1515687) (lf 6510321745) (lf 3359035)) (node (node (lf 828750302635278472) (lf 140747018862606) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115557187741) (lf 66527500754985) (lf 954846689523949592)) (node (node (lf 88521357631641) (lf 120960238452816) (lf 88521357631641) (lf 88521357631641)) (lf 1630279) (lf 16980549845) (lf 8264952078723155656732)) (node (lf 128105521160357) (lf 118211661586583) (lf 8658083937) (lf 1117002670294368300))) (node (node (node (lf 14026924169) (lf 13959299123) (lf 14026924169) (lf 14026924169)) (lf 8120639529) (lf 1153045214564942032) (lf 3342663)) (node (node (lf 51129505521691) (lf 120957017227296) (lf 51129505521691) (lf 51129505521691)) (lf 9298023808194401697964) (lf 7449960491) (lf 900818891721572376)) (node (node (lf 123708011454617) (lf 130857453863016) (lf 123708011454617) (lf 123708011454617)) (lf 128107132035209) (lf 8658034793) (lf 1135017067730141212)) (node (lf 59926403964965) (lf 8120967193) (lf 141304224751841) (lf 9298113871936450363438))))))
set_option maxRecDepth 524288 in
private def p17934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b461e183508d9b063400f435587960d52363c5c90c151b16205809301cd1b0e1e483508d7f0f5c2c044c1898a146a253c4a70982125235bc04f00f51ace030836e8d5f167418e82a88d0b13141b8459b809e294a2c0c04106c515be1db87c28adb0ffc38741ef80da07ba25fc56d097d12f62b684bc86a30d141a841f380da07ca2b5c06d13dd0d561a28354869f0d141a74353868a0d4a1ecc56f07b10d9e2b5858086cb0d1c1b340e980d603a2073c06b01cd0d861a3836084930d1c1b240e580d6039203ac06900e908e611c824880e301a40384363868e0d8a11fc23f0b35198e36686848c9f198c32746318cc618c2340c6d30d011a7e36b86d48c6f1b7431b448d8d66123234ec6bf0d3d1a5e363869c8cf71b1c33d43b58da20ed2308c6d10c21004636880108d0f1b4435745398d8a14e2342c6c30a71123635b848c876b1a5c1da438b8d0e0e2a341c68507151a06341838a8c231a041c540118c2200424f4c3a300d227a251dc571147529261dd8a48941f15d45074a038ae2280a4ffc57113fd1c5e2b887168e2b15c438a42af847e0aba2c7c5710b1d162e2b8858a8b1315c42c4409d8486027212ac23d04a9133e2ba84ce832309040c849df8aee277a4eec57713b90f8e2bb83e287d715dc1f543e58aee0f921f4c57707d1155e27885568d631afc3584a9b868a033c1e4805706a22a66336861a952f0f5c1c583630d061b4c33c4a5188ea2942023c045008e09ca360c0230d812a56067869500ae188633186208d83033c02b465b81a2118c0ae4259807a23820dec2590a721b0432d41b583be09ca00bc1bd002e06d239ec743045a1cf2334c1e304e5197612c86690cb918d63698634942f0a2419d46a5942e1a92549c02f03c206f2548c0790a3923ae47b88e301fe24da354c6a90d7e19c218ac5cb042e14720a2c31515220512470c0d100ad03f647080fd021623aa470c8ff020a23821f3c5770a7e0f9a155c23f05552a46130833a951f161c3064a8d821a257a545c3b70a952a262c3860693e307544f846b5803606da31cc6b50c712a1e1e38418950b118c20c4a838c3618ae369862a950309b419d4a7f8c7e057253ec0cd014d29ee3058605051a0cea316c6c70c5918ce31986d10cd529e6067805d80460172154c23f055129de14982728c83198c3204a338aee28ca53ac13514c1056e193815a94c311e45304a738ba6110a521c5c90a39166e2cd82a88c8b290c3224a7185160cea537c289067918fe35f863e94db1b4c3524a6b87560232534c57707cd299e03d8043011929962e484730885298e2bb8573087d16162c2854a94c317242214a5f8062019a52ec70d07fe215252dc4c50a312966198833904e5295e1218241003d295622f846d1359294e262837506e11946359865094a304d42204a4f8d2a1ab41d683850831292e5258a4d08a6117c4eb4a4d9496273c22589d2949711542358461139504ce097813304e500ce019835c81bf0a3c06f4a49817a0f9232cc573063a19622eac5730ba9291e14881ea948b08f41428254854f08fc1534a438da21862520c26104ba051a344c689071528fe336868c854f0c6c153458d8ae2163230ec6c70c3916462b88590947b08640e3851893db15c44f64a3b852627b251cc0b501b528de12e80da946b05d419f466d8da619b2519c3b707cd28c633d86c70c4d28be35786d10d15199e33386690db5197e36e865e945b0c7c10c44a5894a152a506c57105222832515c571141928a62a185bc944f0c8428d4a25862e0cf232bc10d11d5185630a8656944708f417882810ac20952510c25f0431287e11f859d055d287611e828104a9286e32a86ca9433040c4704a178da618ea50ac5610b79284e30a8666942315c42ad82870b15283e24784ce8cab1b5c32a46598b3a175230bc6170cb2096235dc6dd0d7528362aa858a8a8b15141394a0b818a09ca10fc23f043d109611f85730b3a152a129c23d04a5095e11e8256853b165c11d829c843f1674212421d843a09ac10f4a09851e037605c80dc839306340e4462f8ce2170635f862e84a308f412845bf8b8214ec2df42ad847e166c1564a078aee02e41db83e48aaf15c42ab8714940308fc15343438ae22802070c53b0a860f4206cc0e104c2036219fc34304ba0cfa502c28f03d519be363866e8e370a240f5826b06791c5e14685908d3719b4369869a87a715c41488590879f0f3c29f83d2879b14ec2a183cc83db090c05d89e083d307a412f81ec8e2b0a442c747138e2a1c4c38b83ed0e35280e149859094030a4c2c747158e1e1c541f787108e1f0fcc1fc870e93ff155c2c441f180da07c24fec6d10c8927ee35f86a893f30d1424f802d06a5193601281d300b1184e309864c93ef19cc321c6b30c85191e369864693eb084403949e393c6191a4f9c02d039e27c601e805893df13fc10781f093db15542c6407380d201ca4f5c28b06811b0636b86c08cef1b4433b49e9808201ca4f3c06d00e60e1c0f846238da2188a06ac0d504e52796368863293c71b4c31249e18aea070c1394425863a0aba175c2eb084a04720d5c19f0356007a3e1c28f01720f9c06e804900ca0dc2268c5730a2e071c26844d589aa138c3e149df838613bc1b484ce8947135424484a282e305c408e49dd81720f9225fc489097d066e0cd81a7003d) (ReplayFast.packedGroup 6 0xeb4569cad30d192b8e07d8ae296fb00f42d540a188320e6c4fd80a096f319ac33a86230c4201cc02cc22b00b12b4e33686c293ef27dc1a949e7839e07dc01b802500b21864311861b0c8e279a562c03715350ca601b832913e9286e1db83e28843101458242e985d22b121abc42106ae0f3a475cb791436216a366c0530d9916ae1d08ad28a9f02e406d43678b2e16aa07ec0fd11d509fe2a784e504fe0d9a0a3c0c1028d2dee18c82188ccf09f42a682b90b2e0cb433385a896f3154411c42538ac2094a5bbc5550b1127f618c851c81cf27f44f281f303de0e2400580e684af0a0c2b281a904ad1a161bc8684850f156c143858e95ab0e8c56a4a258ace28722fdc28d0bf62892313c5cd026e110a0f3c1c303cd15ae017824b03ba06ca20bc1870ad5025604a80b101c90ca620b862685b70ca416d4b4389fe2d0a5bac28f03c92dce13781e496e303340ac46b580261ad25b7c04906e12db6063805c85b7168c16d4b6b853204140734b69812e049c0784b67809e1a125b2c1d7031a06ca5b1c20d00e52d8625984a90a9519760b6807a861f00c41ae423b84760c3c32e4ad58082188c33b8ad500e52d7e0db8017031e093c2a54b5d804e0d425adc46b0759029619580a496b312b42894b3387b62c5e04d83bc95cb157c1e8434f8d4e19bc1a748238b6e144a406c05115c9037e02f80de8dfb1da43b882b30ebd1a463f583fd0fc50296237815c81431a441d6409f90460294050809f1019029637386fd014a1c0256fc04f06dd218e01b839f00af2ccc02b485f80262bc2422c0f515be03c2421c01d037116061d1858090471b9c3ad80a30edd072e0e5805c8fb70dc453447d187ca15b23e3c2cd05a60b04402470b8e160af439f82b30e850af638582b7057a1f1a3e6c39b0f97114c1d647c5898a146c10c804f07ca0dca385c7410f8a0b243e647078e0e1f6c3e582b30fa11c1e38387cd057e1f1a383c2b905961f1205bc0b70166007a2dcc02700ad109e1cf8072822b04542dc84268df302f400f43f78ace095a1fac6f907ea1c241f9870a87eb0fdc1fa884a8df3210c38383ff10890b5e16b82bd10451bde01583508a131be428486f690b7154458b48598c2a1b6a428c5750ae61462389c05106e115b6389856d10a20fd41f8885e90a3216c1fd88628adb0ff42b683f710b11ece02380668f631ec427184e710a11ec63d984e10f612d5e08f844096a72d4c59a4aa588322a943534b5596a22d4e346866d0da92d4622f83ac969f27ec20f4111822203c25a6c12d0881107636280ad057e107205fc40b017d2d2e1e387c28a0f1aa420e438b8a12141c1c54435874e10d25a4c3510d5210621b1c03d06c52d1e22f83c3075a28fc1a84b4589e2079a00dc013003606ea5a1c20f03e52d061bd80490d092cfe186832c967b0bec5224a2f945e10ca59dc5990ba911ce2398aa084b30e64236825916672ccc1d644178c3a1b021c5c38b13f6105a59cc57109e90fb61b183ed07ea029a585c7c3080a2c2a54ac02315292a7e54f868a966f047c2214b3588ce0eb2599c6210d292cc611f80f68333061c0cc467b8cf61a3a340c40b0d012cbe09a8442965b009c36846458c8a017254dc02715351b0e01386c296570d4c33986750c8618840cc800900b127de4fb819896530f0c54286a906a12c9e2058a84964b01041d180708d0719ec3414b2387122a12590c5c90a312c7e10e8752963b13f40fd81f0963713f40f84adb81ea2b6c0784ac980562b224fac3a913e92c661e586d50d522ad258bc27906cd2c56049862e962700ac36a8b118ce219d42e086211622029a587c02b007a2c3a588c00700ad18be015862e961f238454c86d4961b1a7c2d44ae1824211445704b0b93f60e2a1f6c3ed06c52a161e18a8496130f5c3f24b0781820fa234dc3510d361002334c1db0cd115762ae84b8960b0e943084b0393f61062317c3c915ce18bc1a846ad8c621ab2580c31905512bfe10a821704e52bf609e813f04e52bee1dd8a68956b114455a4af987ba0ef257bc3db07792bd60d1801e95e7012c026827295e3006c0dc4aef888e1104576c5c9090d29f61e38a7c95d70f7c1de4ae98242115c570cae10c53056431f862895cf0f2453e4ae580a609ca570c3a715c12b8e04980a695c304840384adf86360aa256ec06f011101d6109807495b70c6c11f49e7841a061c4f34ad18ab62b4256cc3a7024601d256bc01d011e06cc12280aa95ab092410584bb0a352b4e1eb836295730f0c55c4ad1850e1632567c01d036d2b3614382549597092451889e89593189433686c2958f04a403d4ac5863208fa561c5b50a95016e0e780cf00b512ae0b0807a894b12ac2524ac180de021a55fc20d13d12af62fa85bc95770edc1f246d387521b4a55cc1d500b22a641a84ab78ace291255ac4050831035606b80d495670f8406247c3880a1f0a558c363155f0d44556c6770cd52aae24e83529553157c2de4aa7804e19bc3684aa58cde1b5254eca9d017d296e2e48a5a9547184c0f84aa18b9210fa05fc0930206039205dc0bb017e007a54fc62300e12a763198354940f061c0f849ef898a0db23e1c44b08311c3e024801e8dbb281c1b746d7841a003c3128072801f191c03484fd041a1a0400781f08dab00ac368468983e2193c34446d3806e27d2253c18f094d)) (q (ReplayFast.packedGroup 6 0x1fc643a887304e51fbe1ce839b12f11e963f787a509be1fc25f7c30515ce045a514c53f14512fb607b80f1021e0aa222dc46708b5151623489ca8a8315042a24beb97d628043854beb8e7e03d43a1823f17d30b2c3a64be38516036a27dc017159e13ea16fc2df01ed2ab655686f697bf033c1e4870497b30b2c3ae4bcd870213e25dfc5eb10552e5e1fe874a955b2ab435f4b958b46107a54cca9916592c161bd836e95af188c3458b5a93f30a4c06d47cd862e14723e3c2af05fd072607a809b0a9501de11e8076809b01340e4401393ae004a1a5c34b165918461d386108d8719c42e080ae8acb15945224561901a0f841b944fb85ca03d225fc3690ad912be2b885730c19127e11f86af0c1511d62578561002d0d2e5f1866a8317062c1a54455802a2b5a073c29901cd06660e08a46825f07744f0411186560572072c18f003d01de140827280b3102c3e3400980121f345eb8964801300243e684bf12ca23a4094807d116e01644af8b2d0cd619dc2968969171e25845be8951009e039202cc12900fa22dc088801901c9004e3358b2c80131f3425f896500b2008403b8911005e004c45b86c30ce6184c54d8009007a25445ef86b681cb1b0c339861300f6082c23a892280ef01dc4fc4013826a2584206812f023e004c1a68345005e22dc3618093172e19ac4af89e50cee03945be810112a224d40cc8bd912ce13ec1d28b04833325841ea83e5177e0edc22a811512d1027e0678103014d01663e6896517ae1f344b28059179a244203bc49f033219ca02cc7cd097e01dc03e88b7004e259404f895f165a19d43108b95041601ec01a8058972b257c5968965124619cc309847583f62c6c0048a9a813f01f445b8b95013d02ae23a8a72813f01f445b89230a56258c4428881069a01ec1058215042e02ac5ec809f098a129c23a83e107b6110c2e7854b095e1612055c07d116e2f744a8409f9492007c0c28b1d0c9219bc36140778f9a12fc03e807702ce05ac0b08135025e259449181fb116e009c1a683c9019e1b0c0498a9b0ce619c433a8009007a184c2e0862112a22c6c055805d17b2091411483e5076e027a5f3c13500f52f0e28b84f4977f033c5e14b95806a2a6a354c6d50d522b4e20583cb02061062344c67b0b5513fe10784ff030e1a22449c49d03ee2e523e6c4bf0f9a2b4c1ce8399073614bc02a834d112622444c1895912ee013c5ec8135027e0f8435b821504e614d4299898512fa11e42e48a59151d2dfe29a898495a714bc569458584e606d42c284f495a71f3425f8ad312ee114c5bf4ad3804e2d1c4b7813515a614a45ad8bbf13051f363e6852f117d0446094811097cb0c4c19e47cd80fa12fa321c6430f992f8e33b8b7c884313ec21046a58b4e1a925f0c3c915c52c4601380cb0daa0f2c0848b1097470c9c0668ba297bf082c58e892297bb00f454d4bdb87aa2f425a7c6d5079604245a7867097b30dbc1b984c507052d7626683728b731a343368b5d0d1e1874345867707320d8c1f885b8979719b45964bb787322d1a57bcaf70a95275e03689d6975719cc3098a068d77173c2cf46b9803a06ea25fcbab0119128e25184bf0d761ae25d5cbb717962eac5ebc52312cd2eae5db8bcb17562f565a08bce97572edc47e8951175625845e9c45707ae2f460668bc297572f2c5db892303f623f45e9820b17a204ec27e802b07920d4433986710c2617040f881f300160a5c5d54bd1976e2f4447e4bd3976e23f4021807b02762f4658a88e8979f14ac4b14bcd93f219cc24f802d033306644914bcb976e25925e4c3cf0ad92f1e04b801e978b08f412081b884a3069414182f704a12f0e01583c90d352f06137825f01b52ede2978905176e25645ddc39917752efe5328984977b07740eb8272977711b432183ac977302d413941ff89fa07fc5034bb78a5e2ece5d98bb58a52260a5d9c52f16822ec6299897c975f00740d9413f827e2eb610b86b68c871a3433686f68333080c27e86130c8606641158a06975723ac07c80f29753102c5d446a582ba1a9420f4ba981fe10625d3c217027e01ea0dac1d903692e9604b80f69747041c0ae41c9898e07225d0c10907962ad2582c06b16092e7e021802f14ad2bd60d88af4959f00545674b9d847a09040dd4b9b8aea15dc0278372973304a40794aa587962a925cbc6d50c6602fa4d8c44d08ca26c25cac18713ed2e4e2ba8372960b103430849d7880a13fc582445b88b611c44eb4b9187362d1a5b5c56104a92d961c183709673092c00b40c18aee03041394ae785fe03ac1824a9d8b6e2cea51fc57516711bde1e486f686a70d4c51f8b8093ef00b44fb47c780562a72007c1fb001d199e2f38666857b1f1c15e4ab387322cd2475c02b15cd238601388e08adf15dc2b7427984f223aa555c40b16d5189e23c86268d7f0e8c35f448d805a2aaa1dac025155501460288ab286970d2c246434986920ed21aac02b06a911f60178b64822b11f408a4b8f825a2982362c1030d890fde14283f6967b158459e4a33817228ca524c57714912e3608f80f6944f289c28c4b8b873e2d1a019c4b1006516e601e85b89633042458c4b89821e0a7c09580ee970f04b408780f08c77001c31d862b014d2e165b4827297070e7c5a847c387861f0a55cc02715712e061cd844d07592c5607d8b1496ff) (ReplayFast.packedGroup 6 0xb2c3c0885707ef0fe442083f30846157c5bc427f87f209fc4208853035e0fda129c2f904a52df61ff870c832f13840cb827896f30f441db88468a9f0ffc1f9870d0a9e211a0cac4e7032a09e2176c28105da0cea174c229104a0ba43fd4b73901a0dca579caf300f52dc60bd89ea8aeb0a04176833c838f15d40e3827296cb14640e3851c838b071400f4797823e1e5c4b14b5f83ee247a20ac415125607dc48c4b5d857e1cfa5abca490ad92d4e0e08af0969304d40c14b2b866e1b1a54fc02716551076049840b07961b54335867113ca17044fd841c84d709ac12e81ea8c2310143084797873e2e2c5a88001153d096601282588143113420280a08f1b01241bd80668d8b00dc1cf802716f1079614481c103c918ce362863306a9178e1ed83728bbb17743cb85e30f1117762ee85f10f190dc602984cd06e10db6262836c80270d140094b458b66152a51cc4811486121a308c0690c2117d62fa8b3a82d305a451c4b43829a2cfa57dc28d0b152bc618f8bb8959b154c165823894ab0bec50a4a19851e2bc402f80df032609bc13c84d303d51be62fc82f10679156e2ad8acc8187030c37c490b83f22d0a1cec39f073a2372448c093013d20f62ed886b107921a60278b6490cf018c0f54803805e2f123ffc04110cd1e5600487a51139053e106814f157d0d6e1ad83ce8f271df427387328b5b1e4c2d687888f2717b42f487948f1f0c5c2ea46c380560d541e586c28f0f2fd447c41b7805e06da3c2c07f00111ce60848a18882b080c39c4411882a200c20887fe882b105420987fc8e7307ec48541b783ae06da394c8f30afe23b2272c10312e5137e48981f71249135e07987f0885f135c217879089af137c39b84d70e71137e26f84e50f1d1c96301833e8e47114c52a465780a62d722d6c5e50b5906de0c681b6886310c444845af895a13e22d6c7950bda1e2a26dc5ad09ce136c39c45ad8e7613743c94573888a10ac49c40778ae60c5c03b44d5862615d40e380768863040432b442f8f26136439d442d8b5a13542d78868885710ac216878508621e32216c42f085a1e1a215c7250e4610ac3944af1851e037c02f8b72813f008c1e3809e91470a445a2463b805a2e2a090c12115d218ec45140718c462d5c0384a31874628c2570ca2716751b7602083a30db9094e0d2825293632c1c52480f68e1f0f0c3878b4690170d144eb45cd8b9a0c7c2214491892206423e0c81d056620d23dfc28d0b1d0d3e1e1834f083d1a0e1d086828b5f13743e045ad89ce136c27087be8a6f147428c81c7099d015e01e805687db024c1f686a885b3085c03d42538506094a169c5ad0a6e16ba161c23d050609ca160c2c105760b54169876a85830b043ac82d910150b0616182c10ec5201616a82c310090ad615a82cf058e202a0ecc03106ee012403341d5839e075448b404d83b20132333c467136112a61848666882f07dc20b418f8952063a0c5c501031502ae09b80aa959702f457d4abb978a2d7a36bc1fb0dad2aae5df884c953303342014a8788be2a1a549c031096207841ae8017156e297a431c02308be033c43147cb8d161f2a518c0410b921b7628e8519041612ec565467b873e19ea344c3a1007a132e2298688892b0ddc02481e10962297c36e830e80b7009402d418f831e132c24a40578732015a25cc547097127d6513821893e72a644f946d38da62f2c31249e9865624fa389c5470a7a0f421b6c36d0e262aea2c0ca310b01238e2e18432914f0f241e3894490d717bc43545db8bb617842ec883890d717ac435454984d215241f247d98bb617843ec48a388ae2dc244fc10915c1225e01e8b7d0cff19fc31086c08d131a241d6467b88a60eb433d86be912b2aac35148938012021a443c6af023a03ca433c62313e91d9609d84428d8f11e43634493808601ea0e2c1c50926133a27fc1f709fd1c2e0bf828b0a9d0af638582bd0eca1d6415a875a8ecb0b1c15d8764906f221c3af45df906e177c41985e110cd177e2ef85f3107520de2f785ed0bb620da448c9370206238a443c2bb05a61da243ec903021225b243cc02f15e2019a436c3cf0e8d011e01781b705062ef40238bc6822311a408847f1877602f404e40218042227c43c40219122008429a85290a6621b44458027112a225c1cb8887168e0e6445342678b1a13d2132c1d11125008644882650042099c437839f168e228a133c07d0435099610d826500fa21ba132c26704ca096c13487f1041a090443e8ac913d1227e1ca889084370eac10d8871001214bc44f87a5011921c61d580888437086c43885290a66225444584c1072a21f443c8399072e2d4c443421b8436228e1cb88868437086c5a4868d0cda0e5436a8878843714cc29a826704ca086c1d583991146222c13382650436229e43e826704ca15241348a929147229c4518b4101192d2659a88709527131459087c493c7119c0158b5307961c3e1c28b488dcf08142568a9283ff0e645a9414f93c607fa0a5c14f02a6052c3b8414f8e06053c37342418482090c38747a580861e925fcc775057e1d92555c9e515552fde307860b0b0e173413949d3939e11444e94bf5821225120fec1fd140d2fce361835097e304ec03d4bdb82761102341c347080a1a0c5be47a58062295a24dc49b0f4921d605c83e890e711b41bd8bdb15bd))) (q (q (ReplayFast.packedGroup 6 0x14d44ec45a3872a158c2b7c5291299158e5dd81228ac30c9c4f4406b80d61a022afc52912e1048e09188fa86cb19e41b245538a3a01e422145518922030a2a7c5c90901048e2978905072a048a2a6c21b07562bf453341238a5e048a16fc2df01e1142e33389ae8a0f08145ac44ff81322d82091c8f9120a048c1cb88fe881b14cc481412380562eda074c4870881002e1068299081a048c56c86250c6a191c074800b03dd13a6570851889b32bb422342578b92095a257cafd15e5015e011845f019e015a0e1c7ff0cd505562d88ac2829b225c4a8414b838613a450740af829605540a8814d0dd502a62b18a8a800702bc00180a8886f14cc48b443594ce0222214c347080a2a5a211c37715bd107e3f487e709b21e8a20ec2cb04a5104e0ba82f302390ffe0e0851a87f325b448182e112c50fde1308a8084a7154c12988590b510fce02f8b74877316642aa8abc874f05fc4f5420f8422083c4c4436784c209bc0f542f78b06152a134c26905ed0d4e18b86f8865b0b3c402431d8bc221aa168c0cd05a10c4e14980dc82d30a2c0b4404d842a0132128c55504a1011e11e804686230ac45f5430b895e2fda183c06d09fd0c0e0158bf285ef09842b042e986fa2a4a172c10914f90b8608489e285a300ac5f0408b8012022a166c31105020b7419e42b382fa121a151c3130f990a6e189821884ef008444e427582ee0c12129c275159909160ba8302847307e4497415395a62b8c0a980be835b14cc4b44101820200ac20e4189834206b400f411380922c12083c2131249032e474810312bd02b65fc82b305961daa04ac73f17d21d0a03ac3b907a101662058103150d004624b84ad096a222c4a4888f020e01d45b0801112ea0e5c4b68355080a19ac338868713f62e8448183cf0f86112c07c810311da0a7407883bd023e04a41ea843511b1004625682d1095a00444768107111e125c25a8075053a2e1c481894906aa042433889fb150a0e141c882cc807f0f3c1de401180220a5c25684b51292125c17040118852041c15884b5095a25240158345111a22240c98497125201b406588ed0126044c1cb896d07960d5431980590816040c33586710536094c4f285c1014e02b404a82770aa608e432986370c2e049401f81890021044e25684b5162a2522065c4ad111e125c25a810700ea252414e80f501ee044c09d896d11b20e443cb4075840a2524015888f111616cc49482a3072e25b41e583550cd619c431185c113f60b944ba859f0b8e173c2e8898105d223b417b890310fa11a420c838500ea03dc5d28015003a023c05380ad0196091445e8bbd036501d64bf811f027601d446c42f7821e04b407942e988c22b4a172c687101625fc2cf8ba1120610141e585c30b8a26042278ad3083223b407c8b9901e6236408f83a7086d0a8e4a48297054623b4170c63305a30e5c4b64107895a12d44a484971276041c1cb896d07960d54086867113f60b4447682e10d5e0ba4172897485d304b4221844908f2107c2d1898085c312b424b84b5129224ec1cb896d05ee0d5433889fb021a0f2c18389750a1a167c2e3898105d20b82183c4ad092e12d44a4893b072e0b944b642f98b8a167a17bc4ad111e125c25a894912760e5c4b682d111da0a741aa86730c26041c169892902c22fb407b8319063a0a5c28e890b12fd0b46168863285d311945ca42e586aa19c44fd810d0796101420c844d05c30e444b142d3853a2112168c2991251041e256893b1206041c25a8949092e0e444b1839712da0f2c1aa8467059a19c41c28b02859b258c5aa89488593009c1a9429d8486026c5b0428f84be095423e427f824e2e9213ec8370e91057e07c8adb0861055e0af810702ad095e5b28a0f0a31094e283835484a3180457d422f8a0a079e010888083a305ec538415f82ae043447f415791ee042449b4045808a2f1a05ac0b9016a111a075c28b06262bc413980b9088d037e41680df103207440ab87e101d60ac40af885705a20ae43c08825148a094429d87b504522c043fd415f967a094c3c087b5056e0ba2075c1570fc2037c40c81d110aa213c07582f9156e057a075c1570fc2215406f881901d61b2c34f882d109e17c442b86090a9a24fc17082f7104a1e04209836682af074442a80df103203ac3678a130d961a7c364865f105a213c2f8827d03ce055c42b86090a9a24fc117878105c620941848597053a07ec2d4422f88260b4c117850b0f6a095c429415783ce0a1411e8b3d0f02055c5a1832d0f3a0c2c184822f0ff620943da8b5305ca059c44d41e7859e0b3442b8b3d0f01074652e884e81d7213c5be882d109e17c407587b504fe08bc3f040eb87e603ac42340df90aa213c06f815f87f22102075c05f1411037e42a882d109e0ffc38685f101d60fcc42380b910b60b242a8827d03a2195430a86650db6057c0a4815708c61e041fb80df10ae18243da8367127e08bc41282e70fc107462698239032607443da828f03ce15ba0afc82d07fe1c3416485f104fa2cfc196879d060e0c2c3fd816700f228842a740eb90aa20b442783ff0e1a0b242f8827d0d9e284c075878116861e7405a816701be057a075c85504fa0b243678a1307fe1c342f880eb029228640afc2350f6903ae59f832d0f3a0c1c185830902be02d43fd882501d601e40a042c98592) (ReplayFast.packedGroup 6 0x1f4469415391a60e544a186d50ce619c430989fb0796244447e8109156a258409d84931246082c0fb8187164607c2001c05711a6000c45b805717ba04461ca89428007054c02b839500fa23f44a1819302120f2c26986d50ce2170431f869d019a118c088840300062e8c13c42018d5e14720a9c2010a0a054a2dcc74502ea1f4a2d5c0ad0ee628443ad45a98b3217dc2de45a58bee2cea100c39500ae257c1008942873327d428d420180ae1b543358623157e248a0a9c1530402236a1afc463019a04242bf811106be15320e9c49d03a62a7a100c15300ae0e44469415382a608021afc6970c7908061af897d12de01fc45f802313e2186c30c862b0cee08042988984840300f410088910b9211dc3b288ee86c72c644bb435f80ae259212bc36312c507d639b84e10e75054e0fa839102a5056e08488aa82a70e5402b896312860e6402b8963128600ac1af895f0daa19d431089f1116e19c44fd85c10cd627941e5807d11fa2c640a9896111d204ec12b8205023a03cc07886af02b5095e02b895f12860f2c01586d512c619d431089f1116e01f447e810904ae0474436425780ae095a2c0c5c908ee110a236c1f712450e66488836384ca248a0fac05703ea0d8c1cc846d072225bc4be802313e2187c31f8081120a0424119865a88db015c236436383ea00f41b1839112de252c55c897c86c700f402b896312862ae44af41f580ae07d41b1838d11a50d8e1b1846d872a25920fac0570b4a015c0fa839991a60e4446d41f580ae07d41b1c07f08d907d60fa85810732095e47e835f12c6250c2988b1904ae0d8a2d2c8d512be01fc45c4581926a07e4491446d872222fa1ccc07d116d0d8e4b2882312d1095e4b4825712c10d8629985d0831714d449f40c78bba1dc2035c1490111015e0358393018e14bc02b8bbb1295031e1cb806b86be015c0a4806a80af14bc063805703160d8433d8977023e2dfa1b0c39700ad031e29780570756031c1cb836083ff14d44c040c78726015e02b818b073219ec063896b146225cc2368b5a818f015c5c1868b0c461a3433681ff0dee169202bc1ff03160d7c091839906c600f4063805711aa25144b585b916b629d44b944738a6625221b1c35f02460e642c0845f075a1a3433686f708e622ca0ffc1ff0a5e015c2d441ff8a5e0d8c0ff85a9872a25ba0ffcb830d16188c55f81fe86c714bc1af8123072a0d8c46d446d8d16188c23645a5957e247a1b0c3611295168e29988d88b03235403e88b88317062c294852f13050f1637b88b286c701f445f418b86c614a446e818b129a2b241e2418b8a0a0d340c545018a6625fa1b1c35f02460e642c0803d0a0214a4344897914a20f5433f83628b2b005442145018b0200f41cc85290a0225c22c0c35f024601f42b1c5291181157e1cb89728a9b0f1c54c447380fa233a08fca6508e6047c1ea8581164914e619182d88a032a545a844cb95ae25ca233c0d5141510d65a3896a86c3002446d42e98b62181a12cc52f0315086e1ea88e2840316ac4bb41ff872a24aa0e6c5330a5e264a07fc361131d034e2e9851c818f0e64265406b8a6601ac091843514d603fc06383950a5e25f2063c3ab011212c41be830f077e07840218a5f018e0734158819315661a54320868f0d2e119c08480d3022208020e6c39504120ba207fca6b024610d4035825901fe07fc4a440ff81fe0e6459a852f043600440e6421b91b61e144a541cd839a078423383ab04360814373850710460bec27d84830e72092639a82310e91086e23383ab023a055c1e78481114e1e0a0e6c68b0cee0e640e688cf168e000412484bb0a32172429a88de839b078451f84a7043601340e682050dce141c567824f049616cc2a5854d15fe0f7401f41cd8d2a1904345867703c2119c1cc83ab023a055c28084bb049200045db81cc8a0313d428c85fb0b92121c245c5610ee111b655f8924886b048c21a852f12dd10d61cc846d075a1a3433683950dee251220dc11f0416299a20cc5170c0d0f1655f892c8317062c4c143c1840a208a1b0c009138109662978259072a2ed212cc56f024607fc2af420184f2100a035c12300d614bc5dd8200847714d44a74201872e0e4c4a541fd872e00220e6cba31261062e1ca894c82bb13b4513866880d701ac07fc06f10e101ae297806b11b625f40ae894b0a52260c07f812312de246412c88bf06fa119c1d5892b040e10540c3818b024625bc2338399075604ec533820b166a1f7434684870c8e17240f78447052e2b2c07b418b89021f7207fc12312de246412c88bf11de105407f837d040e045c3a2415d875600220adcacb088d034e23383c7019a293c31880028193110c060843e80d7048c2b185a30c020e541cc8b350d2a190434586870cee1a4c328868d0c8e29b423383ab121a2b54467818b128e01ac085820102b60c9c0ae80c901a607320c5c40507ae10cc1b085c309761462035c399166a1a2c56a88cf0d1a191c53683ab00d6239409d8b5f123e10d43c3818704162a1c1c481f080d70e6459a887710f61a34536869308ce14141a380ff081601ac5d4853508360f041e2894f0b2a16a42e486d90a32198c48f84bb0916062a0e6c11f10ee21ec533820b123e07f411b81870712140c28081cd03de106c20c823b0b4a0f0429c46018ac617c61ca89448ba3)) (q (ReplayFast.packedGroup 6 0x6642ca80f6834f02340438a75062a0e542898025009e100c213819b06ce069c121831f0582291c3074427804a021c2898395062a023453a8403084e05ac2ca80f1086228041c18277086b1dfc3b382bf0eb909de1c189351272114c3bc4101804209dc44c893502022292213c087011a060c094840d8862101e1c183fc8807021c027808d030205b41c18adf1492066c078843107f90ffe05687590ec60ae43ad43fd8e6608d43b643f3810e059c5d641bf837e128a1f2c6e5172e1d1a1ecca4b059508e611c893e87971164232853313a90ed6028847e875b15dc5c940c7818e24d20c5c18b12690e7e1748ac30c0d0e6e235845f13b107fe0ff82cb12c60d8429a844d13b50e26024885107320da423342cb85961f0441342cb87120b2c15f881e8713202415c880e83ff07fc49a4387858e03dc1a8c2a500b90d3e0c485128693212c41f83fd0e110c7e12f818d057606e218ec51710d1051e0608147087a2d92186cb6504321472184c2b512690b5630785c5158502864b18975014225b2123c24712690b3e139838306e10aee1b382bb03d509ee1988be50f99041649f810504f50b2616385d303e10b1e191831f0a390b064288a6f0672296415dc9e107fd04160828972856b183c0c542998c1e16b449f827b815a1d843ad876309521d6212bc60f0b5a25a2123c40312bd08ee160874d16ba1d0211bc5c908f2183210dc2bd127e0e0c106c76d0bde1df2082c10511e507d60fa84e709c61e42063c939127e116406341f790a2007428686bb15ed07c628c8369088d07be371872107fa1c9a0f4c10d12e504960928707065a204415d882083cb25ec4a789730592230a0eac5db107a0c742f2883a83a707540f2881d058e20d20dec1d3037a25aa0f2c2d5059e203a0eac7c90fda0b2c3ea41d388b211344b941bd88ca25ea0c3cadb0a25049619282b50e0d04463c1878907fa1baa058c45b0a1502460ab811d0b59017635789fd0551016e18a8a7a80a704dc2e984448077014c1cc403987060dba016c39904de0f9432b4025804a2444012800312a2009404888b7016200b41ca8025128621fc4418091116e1314260820b009e0e5c1b9892312be0f540e78b2d0786061c0fb86730cd619d44fb86510c2618842508499140e07bc1c48503039e016c11b805d000e00e401d827b06120d240de40b183e2234a016c02d004a0442049c04f158e0232016c0250122258c23681d3116d00961cb8091004a22b40128913004a00b443188c8805b000c012890f012611342028b81005a02c2049c0250006243c48a8437098a14642e48535123900b61cd804f098a14641b985c307aa28bc1d640258126024401288b9005a23541cf8037024a25ac0ea896d0982082c21386230f95075601b864d0c3619b41da85f0824b00dc1cf853312da1304262820b0a32109c2e484ca805b0094049804f005a0e6c299896d09821314105851906e6114c26f8925075a170c1ea868d0d16191c3438a07071210ca016c02512d6024c299896d098a14642e485350abd00960128405089a0e6c0168093041a013c5c0868b0d0e0494262821b0a3104965c080b18d1e18740ea8a78804b117c1ca802d039e024c10685330a0a00840168091004a091c0a48b9b009e01bc001851503d21304262820b042a085c28c837304ae04d453a82690b9e10e41ed8aff094a07943cc87bb09ea1ee4146829309121eac37884bd061a02c435e8639024907961f981e5030603e4387823a84af0094493894703ee10d45968387175507a64ba81e907061ebc29a84791301091e048808c8437086c1b9402d841a024c0488533117a13042cd820b11660f0c457802d06a2061c0fb8b470ce60e1c551420d8122021a049c0910006254c0498955072a250400188b505320094521820b091624841068a07070e2d1a106caa70c91024e0488003116a00941cd8395168e2502048c397048e1414001820d0126095c4888b4112c6257c24e810906aa0f2c33889fb156a024212bc2470221024e123809304ae01f44ce4257841a2d0412382570126091c03e8395133d08361068247848e0d3c5a08436869f000c48782478006091c1a783d916820e5c170896d04ca24921ecc39705c2254a1a7c34f16820e54239434f80060e544a04247812601f40918b410819024624686710d3a17040168b29080e1024231849d069e033404882470d85024623188eb17a2153404883d90afe15f458686988b47221c221415182a21b92245c1f71241121619f8485091501664db89b5137a01644cc40938b46024c3048b4104ae2442304c3951286168e1cb85a28c03195c13945a3872a024c5a08473086e168c0168533171625b216dc5331275024e1cb8092853314d44ae40938126083600189508127000c1ca88d11282254c31d890e80b3024c02c40e7841a0a640fc810505b6039c33040bb817609ca02cc89500b117de19b847e8bbb16dc59545d1840a2ce2249cb310a25100e08288e885d717143024003872e000a0f8c9e71245054e09b8a72813f03c407b811d05d60b9c28940038006015c1ca894300820e8c4918ac916c5000e02b895f03e2054c0018057122222dc47481cf0126033c04f8a8300b907c602b815311a623a403e805711fa0e5458a894282a7000c0a98057122222dc1ca89f31285054e001805702a6) (q (ReplayFast.packedGroup 6 0x46c0638b6b0a220974567849281272144060811d02c2046c0508025010e024c1608215047e04041b382c30a22124c00a86b8820300942888acf01ed031e1628024818307bc05080250306283408081dd00c6030404480c704f60cf2063c0c7031607a429a8a8c841b04344b640c7804a00bc0ee8b6b141a14445ce831f055a0af4106893e81830124031836f16de00940ee8b6b03ae2e7c03e82c113c2030419f8157047e0f8405e83b514962cec0cd827d018d040605081ef03062834282808d010e09ac38d823f04a210c4288839502020aec141821a84a309ac11f8b9883eb08343bd877d09c226020c1c1ef014200940c785b50b6207d4017804903ba018c0eb8b6b16de0dbc16b84310fe2101c04482bf077209442ff851d145a060a15fc5b1004a00bc02e804906de075c2da85d710a2063c120819b0a960f7c52c82bd057d101e0ee8851173e0b042a583df13c10b5e12081c883eb02842eb81ef004a063c282808d010e09ac11f81f5086214441ca810105760a0c14482bd05220e0c15fc75d0e8a1dec0cb877c83eb0724094824301dd07be05081ef16ee07bc01280a1057e00bc1ca804900ce0f3c16b8b6b142a097c12e85990a3a146410c836900fa121c2b641ef804a028415f81870b6a0b5c2ad8b6b1446097c12e81ef00fa08dc5208219030616a428e41ef804a0afc1ca8049005e019c0508803030e10c416b855b03ea2dac12e8261144621442da818f0b62152c1e780890a222b3c48183bd054e02bc1ed814303dd0b5e01282c50141061e2888acf030d0b162888016839321442da85b100ba072215fc0a1004a023404382c1047e2e6421883950a22005c5118406844b1f643a741a7905608943fc41a5834a1d441118730834b08943aa85e70ead04be21a82d7100e0b1440b40a181420124012802f072a144c52b81a7025e01f415f811b146a05840bb82cd086e156c0d28067088a0a64525844106d210b41cd8461139911161e78981097e10b221bc11b012e01241d6859500c62ef41b7835194e62922198c5ed0be620e2166c6cd01ee1abc02e851d054a086215fc12f034e009428980a1009200bc1ca82bf0ab60d3c0d28067059a10c43f881f506e626042d6818103aa145c20642cd8ab6026c16d816b059a03ca16dcb6905b6060c079847f0d5e07c216dc3cf02da04b43e842bf814204bc03e80250a2600bc0248a57063e10dc01280a1005e012452b812f00fa0c7c1e58431034e019c2ca86cd07320da416d818102d6110452582be863f01241d6802f16d208042ca8bbd058e0d44079420181e203d43668a2d040104be0d38513014200940ab811d011204bc2ad81a503ea26042438090825f0b0419f8025005e012452b83ad025e0c761e582db87fe062a160c2c71759069e01280a1005e012452b83ad0582047408d817502c205dc307860b0ab6172c35785c517da09fc0d342c1804a144c050802f0092295c18e82db066206040b5833914c20b042ad834f144a2d5a160c16b00fa0124160831f086f066c03187f106dd0c7e024802f00ce1654366838885832da407882c10b290b6e18e80250a260284017804914ae0eb41ca815701120fdc18a833b177a0bb41468067025e07d415383cb00b6172415f8723134e266c58a89be857f1e2c3af8769057e0b6a18ec0250a260284024831d00fa1b1c18f855b069e0694303860f0b961abc0b680f3149210c432b842784321036206822d04561cc2206c72d046a1d4218fc0a1063a0094017804914ae0c7c21883cb07fe0b6a1e5c6af13fa280216dc2db12690c7e3638049075a2da418f860b0b961abc5de859501e90c7e5b4816d01e603c4524805d0b2a195c15281dd0a810c762898049004a00bc0ab8089063a156c0d2860f054e019a18ec3150bae0094289802f0092295c1d681930a0a04bc50083ff126a0c74153805b0b921c8c3c587710ebe1da42cb841c863b012443c8adf0fe2066a153c4811472172403c81f0825f04e4357851d0a3201e40788595012e04ba09cc0f301ea04e40d3cbbd0b2902b63a687410e9612a43a140a1804a021c5cd804f011a063c2898395014208f42ad8189034a02b40d382a7023628d4255809701da026c57f824d0a96167c35d8517085a260418e8299853221942f78834863b0f2c4b142a78ab606642d6843102522e641668182834f156c307860502ea05ac35784d7007102b60278177030205b432e80ad03320754357851701e61fc41b94199927e07a40fa8980815b013c32e831d0c0d02861ca8087009e02340d380ad146a05840bb84ab014206640d6831d0bbd0a662f585e90bca20ca0d6c1ad1301028602782d9023603e41ca80250b2a03dc5f686af0a7614643b285890141041640a881307f61bfa050c03906d21ec452580a10e12028c40a40ad834e0094043808d020a02b40b5871b0d6e16545f280f1051a10c40fa85ad130102b6043808d029214140c180790252146c21882a7099a0a642bc8a47063e103405685ab0bd61d8a206c53512690c7e49f80ad0b5608d43974105834e0e542898025010e013c04681490a0a06040b6865d05b20c7c0cd8199081a28043f8810506e6145c0ea440d872a2e6435781d5127e07a41c184038efe2f643b6431f8b2a03c420641a7804a021c027808d062a069c08d817502c205dc255860f093e) (ReplayFast.packedGroup 6 0x94049820510a2144c04e823d0496068c0d880dd05ba0bbc151880d003e0404082834100721fc40b580f2820321445b2859f09fe09ca06ec02501260814289809d0362068c125823d092e21441ca80dd020204162e285cb16c2203400f809907761802080c093004a08141ca8513013a284423f84970379037606e82870c0d037650880dc81db1394479409d804a024c1028513092e0e54117809d030e09ac15d830505fe0a4406e8659018e05dc30740dd8c0e03b204ec08d004a024c10281ef045e144c2598395056202741978333066e162c06e8659048903764288b6504e603740b783a7076903761c1880d06de0f3c52580dd020a1ebc42787dd109621342ec8194813b024c0128205060a043c17f809d043e05dc305409d812600941ca809c81db07540f2409d840a0c140bb82050a26125c04e40ad9056213440a8aab04a5027652589ff0532079204ac1a70fb9024e04e8025012612cc3df802501260254259809d143a0a8c0e880ad00fa05ac0768431030205d4080850f0a1a074c11d85ad127d04060128093012a027415181d1015a12cc50e807d02d60ce408081d710ce08bc0cf4101809200bc03382410a1e11f40f7838881db00bc120850f033e018c0f640ad813a0a8c0e88025012612cc50e8095009200bc25a818f023a0cfc1fb833b0112143c12d81dd051a06cc033835b015a28040fb848102861adc07685f9097e1462076c11d02ae08ec302851709b60fe44dc40ad804a022402483ad02020b4c15382ea813b0254049812502c200940d48049005e1594033835b09660954130855b075a027408d817715ea143404d829d01da1aec3e8409d80fa052401281a9009200bc2b280670966095412e8261035e0a3c2ad823d075a141457a816302ce10c404e85430b7a0aac0568219034a08e20b3c025096a026c16d4163804a09740c781630862109a0b1c09b053a17141cf4161823a055c04981250ab60834243850d0122095c2998980824b025402483ad004a024c259812502c205c41a1805f00c205f40b3837106de058c287822f03de143406a80f114e60f2c0ff4163846e18342a485cb01a9058604a812500fa0124012802f012607a40b1811b02c205dc120850f03da018c0d5836f06a2067a0f6c1ef0599058e0128049075a143c11781ed03ba018c0d58b6f06de067c1dd81630fe22d8415280f283db009401781ef0a1a0804218831c83d304940128093096607a408d816102ee143c286860f0c161c542e285cb03de2fb20f4c095024a01f40248025012607b411781e900c6155c0d5836f046e29220f4c02508fa12d41e78049075a00bc03381ef07320da42868201077a0f2c0f44125812a009404984b302ae04740448b9f058204940cf834300be1e4c4b1820d090e0e6c3bc420d8a1a031a092c0890582009408e8157012a024c031812513fe121c287850d03de024449f823906210496049850d012a024c1ad806301120b040128b9f023a055c01784b3031e143c0d982a7093e092409281f70e4624d20cfc049075a00bc033836f033e030c5de41ff87b20c220fac2bd1269031e307854f0c0d025604a80c702ea02320f2c1e512d1074e357830c818f02544288025012612d424b808d010e05dc02784ab042a046c28680c70ab62bd405080ed053a1aec0dec1bd12d2293414c41bd837a0a640f240c78126021c0128851045e025408d850d0582013c04684ab02ee05840f681f503a6031c357849f0886292a063c1d3042a03dc13f870703de2bfc1968291018e0cc411c41f58126021c0128851045e025408d850d0582013c04684ab02ee05840f6893503ea127c0c541f581ee09fc0f78aff05220ad20f7c015175d07a617c8b60830f09ac14482ba812b07b40128093096a0234043804f012a061c0f48af4830f009404981ed011a021c04a84310796061c2868181004a12cc25a823b03de24fc57d85ac83df060453a8276830f009404981ed011a021c04a8431096a0e0c094c76d04661d1204ac4b302522e642868b6901e21abc0c18015003a02542ad81a9143a0754303818704721cac11a8742812b06cc148828903aa181c0c38239012a24fa0f6c50f012507a63f8803883332a3449a418783d224fa0c1c05d0b3a0a945b2854082f70fdc5f14163858e07b2063ca470143183c30281630d5e03dc5d2824314b1024e050809302e20094063818300be01840c38431147606640bd81f48333024c0c1805f004a031c0b88187086202840308a3b067e07d20c1c0c7012605c4046808707e605ec0b3823f0d6e08545028b9908620ff41ca8382818f21440508093004a031c017804900be0184120837106de0acc0c1817b02ce03545018a730f6227745248543069e01740ff418380c205c419f8157140607d2063c3950142024c0b8808d010e05f40b386b7042a2814501838303321ec42d6820d127502860498025018e02842da8a450306017c162418381420094046808702ce1adc10a8a05058902864288025030600bc024824100c22dbc1b8836f017202840604183811a021c0be8167009e1adc305860f0a2e0c4c1b94101804a063c046802f05ad031e0e8817b062a0222060c60b0c1e172c53b40a1817205f438589f9083228e2049c0c1023604740b080a1004a024c017807d018e14440ee8b6b0376007416640c7804a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7402483ad177a063c031805306dd011e0128093040a00e400881b700920eb40178b9d0ba209cc02380b90d65011e0128039072a0044049802f040a2e741e781b700920eb42e88273008e0f0400e84830ada00440128093040a00e40178b9d031e014e1ef8172808f0094049820500220f040ca401d804a00e40178093040a00445ce83c100920eb41ca818f003a0f3c0ca809d008e014c2e9813700ca152c1ed844680cb16cc15086ba80a700bc1028b9d036e01241d680d504e604c41f0805106de018c567401d803a014c0128039005e01241d68011012608141ca81b703ba2e7419783c1149611fc38b80d510ce0f3c1a4401d804a024c00883c108fe0072023c24f0b7615a200ec025012600e402483ad0022014c00e83c11496019200ec205021e00740ce8047053e04ac079401d821e00bc1028b9d03760bf400e829f01e2049c5de40658162014c0128039005e01241ca8095033a007c3f8836f00ca2f2204ac025007200440498205012a02c402982b100c6049442440bb858e051c1de4095807200940498205002206dc03e8053016202ec03180948177086419085de81630094029809300220f041e94053804a00e40178049075a01f4049820500222e740db83c1072a064c28285150ba2005c5678a1108fe292c1e780b1065e0b74177805301aa086407a816b08ce0da408880cb01da030405d40cb8d221bd205dc0bb0af61ca406582230f7206fc3dd40cb8f36038c3f940c1883e15fc05dc7bd04462002058c0250022024c1028acf0ba200e40178b9d036e01241d680b1021e0402058c0250022024c1e08a4b08fe081400b8a11017602c417d8163064210340768535019502ee01280390022024c03e8205036e08640588a9d0a3902c60128093040a004428940a3816203740b385451349014e02483ad06e203540334011804a12cc01c8049075a00bc049850d14ae004402980a31472121c2e48b650176163c06382a301d6067c0f88afd145902ee008803900a60094049850d005e012452b80a3090e1724102826104ba092c19a80c70526067c0f882a70281028e2598205031e17744ff809d0302028c0d48274814701241d6802f02ee05f40b683050602019c0f88af5084a0b2421c80990c0102760ee824b0666035c14a405380720044012809300a6027405140ad87c2026401f40a3804a00bc0248a57075a009404485530b9e2d841ed865715fa110204ec025012600e40088053005e012452b850d09660e54102818f04ba07742b5824b03de027404480a30aa6173c15783cf03ed028e09d82de813b0c1417f83cf17de045c2218b330849014e017804914ae0eb42ee8153030e27fc2e78b6107b6195c22080d5017604c45de827306660a52008c09300a600442fb84808023009425980110072163c02982a3005e012452b850d075a0e5404e83410c0a04142e280ac813b024c0298337035a14c429a89628023014c012839501260cd419980110a62028a029c025007200bc0248a570a1a12cc1d6839500a6163c04e847f0c0e04142e285cb015b0f3c00e818d16c22bac13940a382de25a204ec0250966014c2c7850d0c1e292c14c81ac80a714340128093040a092c182805302ee1202029c0250072024c286820504960c1417f81dd04ba097c130802f0092295c1d6839500a6182c060859d055e043c573801101121adc1e78517013a0f3c0518233046a1bb41fd87a08147028c37783fb0f51028e11884dd0fad014e012803901260814286824b05fe077415881930a0a196452589ff052a0184029409d813a13743d386f101461eda04ec71910ba028c40d4053815a037c2c9884c807300e4012818f012608140b2822f013a014c0b0817390a2144c2dd8b4482c308141ed865703d6058201cc165004a024c102824b0036098c1178395013a063c28985bb0b66152c1ed803882cb009425a8053013a1434117885102ca0a8c0d381730349069e049805306660cd4243416590a20094117850d096a014c04e816502e6065c0d2c80d0071065e16385d3088d05ce4288025096a10e41ed81970a3a2d8418c86ba82cb0234049850d004a0814125830505fe12cc25a8053013a063c2ee810f02e605944ff8383052a0f3c0d2844706de109400c83bc834b10e43f8851906d606aa0d1c2890ba10506573814080a7014c046419787c20b3a0caca1107a6005a029c02501260654117809d14c60e54102818f0a2616ec2d9854b07b6195c2208053026209cc125801b007106560ca808c8177092c0d181b1017506560128093045e027453181870ba6173c5b083db0cae110409882730666024c012809d045e061c2e98a630b9e2d841ed8657088204c4139824b169a143410287c6830f2d94221851d165e28b20b7c3610a6626cc17089c4816302c44e989aa82cf117422789a281bb11c43338459135902760128093040a02742d9850d0b6e0374178878f002e2d9414481ea81bb024c04e85b701ba2cec160808681bb027404985b708fe03720b0cacf0d6a0ef41ab836e81bb024c04e8025045e16dc286820502c228ac06e801705f613ec52581638bbe03b41244161813a14340128093040a092c00d85d10b6e28340c78519072a0ac452585df03ca04944ef8038824b205442581970fb904065c48b8481bb09ac1b381eb13c20704290409d872a) (ReplayFast.packedGroup 6 0x5c02984e90022000c1cb84eb0072011c1dc895d0a221f842f087d28073014c00b8025095a081406b4017804a014c253800b00221414001809d10a20e5c1ca804d095a2d642838017062a0194021807d03c2031c24085870b06182c24f82730b8a152c04c8189013621e4275851b00f2047401c83ff1265026e43a80e680cb014c00b802500220e5404d860f070216bc0ef80648137014c0058017062a00945ac8507094e00442828003013a21441ca804d095a161c2c18381126609cc02580650c16127c2e2854b013206240cd812f09ee023428b84aa80cb002c0088505000602740298851002e0c54012804d04e6141c1cb848102ee2da400eca0100c9005e012800b00a6141c00e801100060e5c1ca8017008601f405180930906158429c85d50a8614ec1e6895d07c620bc41882990b1a0a4c1f88702802f00440018397072a25741c08016803b004400180ef00a61464275801100060e5c4ae8017949611fc555400b872a0e5c029800b01360a8c01280030022141404e84ad003a17242e7801703a617ec19f833d04c20a24140828b01422aa4514818114d215b2050c33f02ea060405d40178b92214415184a7095a081428381a302e602841a08017003606d41ee8099026211040bf80c48017026c00580cb0bf20072065c00b0136007418b8b3a815b0e042d7402d88c6153200ac015005902a62bb80a881430a041a9407788be1c3a005c09b004a014c25680030022141c5ac801d054621442fd86af015a17f406581e109ea131c00580770b2a03d407b80a1028901de01781a1008a01da065c09b004a014c00e80030022141404e85070546214435780cb142e06d413f800a819700940298011095a026c283801d0bf62f32056c6af0bf615d4537833f0b2a02b451a80bb82d6257401c85ac815b05e407a800a81370e541cb80ad0136172418680cb148602ec2ff85cc81771b1c044409b800600440128053010e12b405683c103c228fc2538505013a026c2e286af017616d42a5800b1362037a05dc02500a6021c25680ad0782026c35785c50b96078405d84f5098e28fc25385050006004404e80c701aa002c4d8827f04e60f3c14a824d01c5026e001801100a60094256808703c202ec05683c1147e129c282809d05d218341cf848100ba0c34005809b025603da06fc09b007d02ee0298025095a021c0f080ad078228fc25385050006004404e8583017613ac28c85cb0b8a152c28d821904de0fa407340bb815a014c2c18587004a12b404381e1078228fc25385050006004404e84f7098e037c13685cb07d202ec2d880e70a95002e023800a81cf156c1e785950779037e0f0802f0f66035404440bb80a6009425680ad0782021c2c380df0b06000c008804703c228fc2538505013a0c342cf854b0176002e00589328177026c1c340ad800600440128053095a021c0f080eb09f202ec05680e7020a16642de851108e904165148011061a09b4534819681cf000c008802500a6021c0f084ad01d613e405d895d015a041435785d30b9e039c044812d17da03cc56581770881039e468892112a624cc07388e6820b000c00880ef83aa2572056ca4b08fe25742ef829900c2166459d80ad155209b429f87d08177014c01284ad010e078407584f5098e000c0088a3f005e141404e82050a0e1b9c2d985d115760bec56783cf09f602ec02880ef01ba09cc5398449020325044a986a911cd03be525847f0ee208cc3a440eb80a60094256808703c228fc01785050006004404e80ed01d60ee43578ad1037206341cc84eb10f202240be80d502a60f640c540eb804a014c04384ad01d615540f08ad10b1a28ec12f825d10f20864275851e81d700445b2851d061a2dec075802500a6000c00880ed15a2292c23f82cb126503b6256820501ae141a075c25d04da065c1f3858c81c72c5c2a540df83a60f2c136818281bb026457c40d795a227b40ef8016819708dc0444053800600440298956812b0a8c03e80948183014409440b196760c8c1908a66815b16f423f85990bbd027601088a0812b0cfc0d183408127048c4d04065823624cc21887670efe0ae43b640538a662542005c9551242234400588e68073165401c405192a6040c4734047926607e4490402d877600b201cc0ef086100b606183ea802300942828011005a079c26285190b32289c42884ad031e00e413485c9036a13d4568855510be178c2a54039898a289c28c8851095a13040c78b3b0b4a17d42fc8bc305aa077c0da83df16e500b628281e70022009425684c50a32289c4288b41031e00b413485c90b9e06d427a8ad110be0dcc1ed8585009a021a016c011004a12b45ac84c50a32289c4288b41031e00b42e28087098a013c02683731492066c27a85870b0609cc1ef854a805b131451385d50a8614ec01684c5144e013c02683730f8a2924130819b04cd0076151830c80230e5c0128093007200441e0801d008e01440d182a30681014601283c1090e00bc1028b9d00920eb40c780510ba60194029854b07b610fa029c205049e16ec17f831b08850146012805103ba00bc1028b9d036e01241d68395031e09cc28985bb0b6602b42a54051804a00bc1028b9d036e17445678049075a022409f8afd04e601441f086b2808f007402382c10111011e04980110072011c012802f040a)) (q (ReplayFast.packedGroup 6 0x554185404b821e08741078752807f00444b4896517ae25945ea896517ae01f44698951074601045c788e9007e047c4a8403f92be102c36b8922807314a42804011802200be1ca800e802f14944b14011801e005c008856f001e005c00880510c86004601c800f072e005c4b0807d12be112c4a183c3080a259c1d2834511a608441e7802b007e2544008802f009608740be87fc802300444884039807211cc01c800f002e0134028c52912f101363218039801e258c00b801d8a4a259a007c00f003a252c297800f1286007601c8643003900e601c8964809707843c6403991262f3c004801d11a600e45568950808f1b1437b403f87862abc35f403996822f5a007c03f0072003c02b8958807f011c01f8b41001e00e45da4047801e14a401f8039010e0dd45b38982807f003c5d880398a5e003e0078964804b14fc25c400f801e2f3a00ac2fd03e9003e00a8375001e148c4b38b67010d0056007801d029a22da007c37d003a00541c984b1092a078427b830f09760efc4a8895f068e0e842028a1b08960f5c012848100fa234c4918041001e0d92012c8610dc20e2a00ac523002a2d044b340159222254400a807d007100564a8801d004a24441eb852312ce220447e845700720e4c240801510ea081c3f2403991a6053c491401586fa00c402180670902005450d83f50ae213b42ac815d0a3601e403a80c4802b0df4018804300ce076c1ae84f10922007c00a856c804b080c488401d92ee14bc4b0401b821225c200cc971020623c2005c5270015004618389228017259c001c00b002e00642e4801b0aa6180c00d802500a6129c00580110a0a000c04e80170032144425683c114ea024c02385c914860e5c04680790aa6078408e85ff0b5e072403080fd0e86054438e401b800600440298025095a141404e800b002e006453a80930782172428c8a43009621441cb839500b6112400d83f709aa285c2ca8079088e0f5404f8bd100b226ea00dc5c9009a2a24303827309da13ac05a808d005e1eca00cc0170016004400183970032011c00d8093067e1584243801d007204ec2d14039823203f42888742803b014c01284ad001600442828003013a0e5c00d84870032024c2b0833f002e02344ae809103c2154c0258851009a129c568801d00c20a4c27b84d1095d00760f0887909d6146c03c85a3023a03f4057871e8037006c288801b0016005c03e801900a6012c01280110a0a000c04e8851072e0e541c0803f14de00e40da8097003900fe0088003004a014c0058397072a005c03e84ad070204d400c85af09ee2b442ca885f17ce145c5978933030205dc20180f100a1006e005801700fa014c012801100060064023804b072a12b45ac80d7070216bc3ef81df067a1f4c2f7895c8033014c0058017009600442828003013a21441cb8025009a129c256820502e6006401f801a8097085c069403f827a0f74074401b895a09cc0da85d08033009402984ad094e00442828003013a081400581730a0e005c4288395009a01f409a838101ae16bc27981df0032174c28b84ae80331474223821707ba071a00bc053004a12b400b82a300320f0400d803f06760a2414082c4807f00442828003013a006400d85b100a6002c4288025094e16d42a584ad0782011c00b8325072e0e54026807d14b202641c0851102be16e200dc053004a00442828003013a002c25680190782005c1518851072e2d6400d833b07ee285c176828d10be120402d86af178601ec0468143082604e200dc053004a12b400c80110a0a000c04e800b0782005c1518851072a013403e833914b204cc0258175030201ec5b48a01003617ec28b838109e5006e005804b00a6009425680110a0a000c04e83c1094e21441ca86050b3e0e044998583025e152c04c834e8033014c0058017054600940088395095a025400c833d05120a34056401980221414001809d00a60094256801700160a8c4288397072a013428381a305ea0d041398b691496040200bc0170a22014c00580110a0a000c04e8851072e009400b84ad00320f0425383950036010c0f0805d07722f0c03d8b070b6a16c42a58acf007d0176029800b00221414001809d10a20e5c012801b03c20064256807d090200bc00b85b50b620f0402e8315009a146428e860d0b0e13ac3d981c715e221d40598a4502e2057c2b986fd08561c8c4e3401b80221414001809d002e0064029800b10a2009425683c1062a0e5c1ca801b0a22011c04683b9009a129c03281df036a04cc025807b07021344279406587722b3c35a8bc30956057c39e401b802e144400d4039836a012c0cd401b80a600940088003095a00641e08047002e16c402e839500361834046838112661f4c3e78177056e1d1200dc053003214640128011000612b41e0804709da13ac3e982350f3d006600b8053001600440018397004a006403e80a30126120c058801b023a055c242401b83c212b410285b301da1b9c52a84fb02c5006600b800b00a600940088003072e12b401c801912ba01942cc8b3b142a14e4288801a80cb005c288800b002e147410b823f0022000c04683970bbe05dc03c8047044a03cc29a8246803300e400b800b00a613a4012801100060e5c25682050b66006423f85df12b900660588b3b0a72006435a801b171213bc52a80c08073) (ReplayFast.packedGroup 6 0x740038001120d0066262803b0d09001e05d806f010a0224000806911fe23d448284fd0a56240c5a088fb0082029c4808a310a5a2422000c00700320e440004019803a02c2003c0bb00030004003801d0112260c4b8802d127900060448001000e007456e806f019a006408b8085071a0f3c06b8058800300040448add000e00740378097071a006c06683cf01ae1ba417986f3044e032a04bc0070112000456e838d019a007403783cf01ae1c0411680ca80032b741c6801d000e2b74044800101b201bc0698097079e017c06f846312e1037e00e80d701be0cac0738477003a261a073c7fd04521eda04bc16917c6025c16f4001800e022456e838d003a006c066801d01ae039c0008ae881cf00744bc40df8f5208ac3fa40d7878e0f244e1402d8216118c06683c7005901de2e983b1058e110a038c3270b4e042c3a1874d0e4a1d22035c1fb0141001e035800700e101ae057800795ba0e3403780850112001c3c38add00ee251406f8463019a14b44a0894f00d6035a06fc0071682031629589488123115c231809080ef001c0448add071a251c06f894480e3001c1c6894a805b0c9c352400780de021404480071682134c1e480cd069a0f3c0378071012a02bc03b802d029e0282038c37f0e0a2f0402f87ad045608d43fb829b1051001e04480e901ce0f2401580cd018a25b443e897d08c62d3c36a8aa50c5e1a6c2d0866b070a001c1ea898108ee01c2062c3c900560334295896f08c60d7c34d898507aa0312074c0e90a560d8c4b740e992da2c644ba408980de0e3c04440e7815e01362958064806f00dc02640e386f20db206bc6291649031623b8aa080d7172423b8b368073103c231811d02b20b9c5c6401d80de01ac01c840f00d6007428a806f043a031410880ab071a0f3c45387f706fe012a06ac64f0d4101ae06a806f00d5035606a834d081e0f3c1e182110a2a01bc10e801d0112118c3fe83b30fed0356037806b01aa035c28a806f081e118c1e78211078e037c4a3821d0ffa11dc293894e81bf0f1c08480cd113e000600080cd0241035e1c680d5803a2b72069cbc1044209b451b40cb843a1bea060c0c10e210316037801d010903061d98704812711bc2318092805b0424066802b08c60f0c3688b4f060619c42d085a70d3a09e4016401d80de0072053c3a108510076053806b00ae03041c880c50da60072062c0c10722148c4a540c180e61b4c05640a7871a002c19480ac801b2d2c35186a713ae18b400680a681770e44001406b80d602ec1c880948177148c4b7406b871e01ac01c404d953601ca01cc03911aa013401c88ff0106025201cc039071e02aa01cc38f0071007629188be802b007400a40b7803a066205ac01d0f2902ce00e8934816300744b340af803a2592056c01d116d02ae00e88fc8147007447440a1803a248a04fc01d12d1027600e89c8813700744e84099803a26a204ac01d12bd024e00e89ce812300744e5408b803a2582043c01d135501f600e89a280ef00744a84075803a2442039c01d1285019600e896280bb0074442405b803a234a01cc01d11a6015c45b8037075200e202bc0830015013645c803707521b0430c8623020e01ca025c525120500e636086190c4601cc1098922803b14a4026805d00b6007401c88730a52015c1d5804b0006256a01cc3ab0072012a02ec3ab003a002c0258003120d016e29483ab0096000c12c404b8a5e012c00e40598eee01843744051827613645ed404f80162b72026c01d075600fa024c7b3092202da023c2e301ed00fe0058088803b14bc01f805712b20eac043803f003a011c0278a531761011e01f8bb48073000c01c403f872a007600e894b0756000c2b7801d8a5e00fc45f8047007e0eac045852f007e0eac004801d0c86264200ec03f07560d34294801d01fe00244ca8535009a265a00ec3ab0012265402b801d004e01241d580090a6a073452d8996807f00fc1d580030ac500fe1cb83ab000600fc2948971004e0eac0018050807f0eac001852912e2016429483ab000600fa02cc0590a520eac0018971004e0eac00185330a6a25fc4c383370b6e141c48d8b4700ee2cb40e787ef01f219d423c862116da2d2202cc52900b6009c02c405b8756000c4b840598756000c49e810d00ed014e5b388bc80a30e745a3404d8b9202ac18640499722264201fc2e1120d00865d486ad15c500764c680031315005e0f08ace8023007c2a381908017004429a80110016005c29a8010802f25942968011802e00fc00880030a52261a008c011002e00fc28280210006013401c8049075a11e400e404d802e015c01f80030a52256a01fc017007e012e02b8bb312b100fe2978016803b0dec089804d16dd005e01f801112d2005c1cb8395033216dc23c800312ce01f4469821112be0f3c10e8410802f00fc1cb803f072a00444b4803f003a16dc23c83370006259c440804b002e0dec0898b6f07c21324185404b92be250c1e1800312ce01f446983a912a201041e7802b0dee012c335867111d219dc2e083ec803b0e544af800312ce01f4469821112860f0c02883cf003a046c58f401d88f22214440812d16662d34313844307c2171c00e896306f619a42528b6f09f2130c17b401d80060072028c9430006259c03e88d312a2070c37b404d87c20f6c26184c914b2))) (q (q (ReplayFast.packedGroup 6 0xac1bc800708d200c200cc0350042011c0178029071a0114041804d004a00ac01a804100da13f400c805b165a1a0c33880330b822e3c44880608053013c0148035872200ba018cb2d0786034433a869b0c420f54470803506dd00a62958040804b0e3c0174021808214b4024401f871a00ba00ac059005e148c1c8804080172c640004007809200bc1c7802b072201040088007010601340058aa1006614ac02789ef0029001e017804900220e3c0158001000e2c6401940158696016a003c001005e0e44020838f005600942e4807716ca032400a85870c1a0cd402f810b000d005600e8040801700bc1c88041004a0054019800b0039005601383d5002a016c1d0803d07862ac200ac02f0722010400a801d8a56013a00ac019005d001e1c7811d0002017c19385a707220e3c0038523003a0162008c38d0089002e3138a610b92290c590816b02622a3c0e34005801601cc002800d002a07f401f400b80160e54057400b806e001600a800b007e05240018009016a01cc00280af00ea0334101801116820e4c38980e1012a00a4051800f00a2081c1db80a914662b94284401180ca000c0084005800602bc01d8003015e005401f80a1019a007c02e8149001201cc01880b500160efc0218393174e1c4c070809508c60014051805102762fc41ea83b70152082c1e8856700c613f40f98b1d052e06145d28bbd0371001600583bf007e05245d480210d561a8c002861313ca2c6c20d80be80c70354200401582920232005c03f00160054001800900e5000600088c680c30004462405f8002233202dc00111a1016600088dc809f000446c404d800222a2024c00111bd011e00088ca808b000446740418002236a019c00111ad00be000805a804b0004437402380e600241cb800c802b003401f800b03fa01ca006c0010019002e00a800b0066019200fc06b015d00561ca80118a5602ba005c001007e0e4c006800b15220042005c001002201041c9800d002a0df41bb801f087610f42e48001001a000c0058207082a0094011809308c201f2012c7e50fc60fc41f786f514061faa00fc001001a000c005848107d2081c20a804d0132027404d8091161100560178001007e00440188393001a01e4001820706ba0c8c020800b008604ec21e85c9143e108c00f806716e2036c08b82850029007e0a5851a802300041c9800d00820e4c018803f0016010c001807b042a007c1ae8377008e2b2c0088a68803f00fc021807b042a12441ac803f008600c400f8045000601041c987a50016019c012859b1596011e577800e804b00fc021807b0006002c4288aff05160a4c007802515dd011601f804300f6085416c800300821e94018806306ba228c02281e30512003c01f804300f60e4c0058aef00620d740208393004b000c012803f0016010c3ed8517091e154c2ae80c7090d01164288272808300041c9803f0062002c1378047001a00bc09e804100c60d742a88aee8083000402c803f072600340018047040e1054027826f0062002c0248491008a010408b83e48093000401f804707260034024837d009e076402c802f000604f410384150062002c0218aef017a071403280af093601d202cc001007e0e4c006802f027a011c13782610062002c02c804906fa163c29e819101862bba02cc0310aae018c1ae404f80c2017c024c27104de09b413087a5006201241ae404780020e4c0068393007e002c017813d15de00bc01f87a5027a011c13780dd00660e4c018800b008602f41f080e5099e013c031835900b201a40788041085e0192034c069174a045a034c27104da0aa41738aba80b3173c29b404f817202f4138826d04c200c41ae81ab0f65011e01982610062163c2c8853d096e17241ae83770a6d010605580fb014500ee282800e8053118c0668029078e008201cc00100060032015c00111a9008e0498086801b003402d401787921c42006c095004602c401d8395015601041e38059016201cc02780a30056033408480a108c61414006813b002e019437b826516522d3c1af83030ce2102420e8a7e802f013c0518039082e01d410280170dce011c0784039809e028c01580cd02121924325862d0cde18fc1728355014a023c24b809f01e200e4411400d80e6028404580cd0056003202cc073162202b2027c10905a21ab45934041808202ac0598327021604741e380cd009e0e541e7404f8dd205ec3b74023812a008c02040378a4602c2011c037009e02c400580ad040a008c1ca80728047008c1e380cf165a19ac33886750b82188444880a30142202c0458b8703961152027c00b015a02c403a81cf019e02843228416806f00dc020c0b10077148c0574037816e0e5400580ad012a0f1c0678b1300e500ce1be8032802f12b400b401d80ee172451e8a42800f0cfc2df8774800300dc003801d129a007400380b10002020c56288c0800f02ec0034037871a00da003c037071a001a01bc00100ae2b02016c52d1185006e1c788b8800f001c00d894b005a00dc4a08a310a5a253a01bc941128e0f5c1d186bf0cfa1ac41c789450896101421985c30db900b6003806f0032006c062894a80372b14016801b117d00b61a28007003622bc1e284fd0a5619ac45e838f1172184429688bb118628c452d88b48037001c0418000800f00dc02780ac8003) (ReplayFast.packedGroup 4 0xc06c838f071a0f3c1d883af003200344a2401997be002a006c0d9001a23e200bcbdd11f5004603f8000801700040568019001622ec01180211186004445c847b022a005c00f4011803622ac084800b1176114400e88bf115e13f403680ad003203641e380cd16961b7c00887110d46108445a83b30a56014c460402380460e3c05640239162007410488bf115e07ec00588bb1172006c455811d08a201c200bc8ab003203640668457002d006e04080ac8033006c00c4021803a14b445f401b8036007e459838d0159006e0568001001622ec00e88bf0a5622f40718081116a2f4c455400b800622ac002800b00350066012801e8017000c4558005004611dc2318019081e000400f80210016009629188c0804700b400f4021822e036406686ea803f22fc00ec39101590066001815a802b0204000400d881e118c06688a70e21000e0008081000600541c9800c802b008c001ca750102000c057852d013d00461a383a11615002e09d8580800f015406c4001802a00bc008802f000e000423b803300320094005802a80030094015801f008a001c2248035008201242d08019169e0002003c02f002200d4020801d0042013401a8041005e0dfc296800680430094015801900020084587805a804300d4020801d004e0064000802f004a)) (q (ReplayFast.packedGroup 2 0x261c688f9002e0024481852b120a02ec483804b0013002448388f5003a2404009838f11fd001e0a48019000a0044068800500220e341e788a7000e030200ec003001a001200dc011000b0014055400b80ae002a008c011001500261bc801a80030024000401b96ce000200cc45708c625aa006c00100fe) (q (ReplayFast.packedGroup 1 0x54000c00100060012000c0010072003a003c001001a001a000c38f000a0e5c0008011071a000c1cb800e800300540004011802a01ca005c00b0035) (ReplayFast.packedGroup 0 0x5800100060012000c0070001001600480008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17934 : (runProg 6 (evenMask 217) (s17934,get4 s17934 0) p17934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h56 h70 h72 h74 h85 h102 h103 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5569,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u24 Z1106 24),(R u44 (R Z2245 u36 36) 44),Z3303⟩,⟨⟨(R u72 Z388 72),(R (R Z6070 u6 6) u70 70),(R u72 Z388 72),(R u72 Z388 72)⟩,(R u91 Z1421 91),(R Z2483 u108 108),Z3661⟩,⟨⟨(R u10 Z677 10),(R (R Z6941 u6 6) u70 70),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1550,(R u37 Z2719 37),Z5003⟩,⟨⟨(R u72 Z823 72),(R (R Z7033 u6 6) u70 70),(R u72 Z823 72),(R u72 Z823 72)⟩,(R Z1866 u108 108),Z3074,(R Z5156 u36 36)⟩⟩,⟨⟨⟨Z35,Z5661,Z35,Z35⟩,(R Z1199 u88 88),(R u102 Z2366 102),Z3359⟩,⟨⟨(R u10 Z472 10),Z6570,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1477,Z2561,Z3732⟩,⟨⟨Z733,(R (R (R Z6962 u6 6) u70 70) u85 85),Z733,Z733⟩,(R u91 Z1597 91),(R (R Z2858 u103 103) u117 117),Z5064⟩,⟨⟨Z914,Z7453,Z914,Z914⟩,(R u37 Z1969 37),Z3172,Z5318⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5760 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u121 (R u91 Z1295 91) 121),(R (R Z2430 u103 103) u109 109),Z3475⟩,⟨⟨(R u91 Z557 91),(R (R Z6729 u6 6) u70 70),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1508,Z2621,Z3835⟩,⟨⟨Z771,(R (R Z6992 u6 6) u70 70),Z771,Z771⟩,(R Z1657 u88 88),(R u121 Z2935 121),Z5090⟩,⟨⟨(R u91 Z967 91),Z7756,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2118 44),Z3210,Z5405⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5817,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u91 Z1381 91),(R u44 Z2447 44),Z3598⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z6917 u6 6) u70 70),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1531,(R u56 Z2658 56),Z4621⟩,⟨⟨(R u72 Z805 72),(R (R Z7011 u6 6) u70 70),(R u72 Z805 72),(R u72 Z805 72)⟩,(R Z1786 u36 36),(R u121 Z2979 121),Z5124⟩,⟨Z1031,Z2214,(R u56 Z3273 56),(R Z5472 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5591,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R (R Z1145 u70 70) u85 85) u88 88),(R u37 Z2284 37),Z3313⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u88 88),(R (R Z6085 u6 6) u70 70),(R (R u72 (R Z403 u70 70) 72) u88 88),(R (R u72 (R Z403 u70 70) 72) u88 88)⟩,(R u91 Z1425 91),(R u57 Z2490 57),Z3670⟩,⟨⟨(R u10 Z684 10),(R (R Z6945 u6 6) u70 70),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u27 Z1554 27),(R u56 Z2764 56),(R Z5014 u36 36)⟩,⟨⟨(R u1 Z842 1),(R Z7099 u85 85),(R u1 Z842 1),(R u1 Z842 1)⟩,(R u37 Z1885 37),(R Z3099 u108 108),Z5175⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z5708 u36 36),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u24 Z1206 24),Z2382,Z3386⟩,⟨⟨(R u10 Z482 10),(R (R Z6713 u6 6) u70 70),(R u10 Z482 10),(R u10 Z482 10)⟩,(R Z1495 u85 85),Z2574,Z3746⟩,⟨⟨Z752,(R (R (R Z6967 u6 6) u70 70) u85 85),Z752,Z752⟩,(R u24 Z1621 24),(R u56 (R u24 Z2869 24) 56),Z5072⟩,⟨⟨Z924,Z7465,Z924,Z924⟩,(R u37 Z1974 37),Z3180,Z5364⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5768 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1329,Z2435,Z3521⟩,⟨⟨(R u44 Z572 44),(R (R Z6887 u6 6) u70 70),(R u44 Z572 44),(R u44 Z572 44)⟩,Z1512,Z2630,Z3858⟩,⟨⟨Z777,(R (R Z6997 u6 6) u70 70),Z777,Z777⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2944 121),Z5095⟩,⟨⟨Z985,Z7773,Z985,Z985⟩,(R u44 (R u10 Z2132 10) 44),Z3245,Z5436⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5854,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1385 91),Z2451,Z3620⟩,⟨⟨Z644,(R (R Z6924 u6 6) u70 70),Z644,Z644⟩,Z1535,Z2677,Z4912⟩,⟨⟨Z809,(R (R Z7015 u6 6) u70 70),Z809,Z809⟩,Z1799,Z2998,Z5131⟩,⟨(R Z1038 u88 88),(R Z2221 u108 108),(R u56 Z3278 56),Z5489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5606,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u24 Z1158 24),Z2342,Z3317⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z6090 u6 6) u70 70),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u91 Z1429 91),(R u121 Z2523 121),Z3692⟩,⟨⟨Z701,(R (R Z6951 u6 6) u70 70),Z701,Z701⟩,(R u91 Z1580 91),(R u102 Z2799 102),Z5022⟩,⟨⟨(R Z878 u85 85),Z7164,(R Z878 u85 85),(R Z878 u85 85)⟩,(R u102 (R u101 Z1934 101) 102),(R Z3103 u108 108),Z5180⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5725,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 (R u24 Z1214 24) 56),Z2401,Z3420⟩,⟨⟨(R u27 Z518 27),(R (R Z6720 u6 6) u70 70),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1500,Z2583,Z3754⟩,⟨⟨Z757,(R (R Z6982 u6 6) u70 70),Z757,Z757⟩,Z1642,(R u56 (R u24 Z2877 24) 56),Z5077⟩,⟨⟨Z929,Z7482,Z929,Z929⟩,(R u102 (R u72 Z2052 72) 102),Z3186,(R Z5376 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5776 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1354 u74 74),Z2439,Z3550⟩,⟨⟨(R u44 Z583 44),(R (R Z6892 u6 6) u70 70),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1516,Z2646,Z3866⟩,⟨⟨Z783,(R (R Z7001 u6 6) u70 70),Z783,Z783⟩,(R (R Z1734 u36 36) u38 38),(R u57 Z2950 57),Z5104⟩,⟨⟨(R u24 Z1002 24),Z7809,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R (R Z2166 u74 74) u108 108),Z3253,Z5452⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z6042 u6 6) u70 70),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u91 Z1392 91),Z2455,Z3637⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6930 u6 6) u70 70),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1539,Z2688,Z4945⟩,⟨⟨(R u72 Z814 72),(R (R Z7025 u6 6) u70 70),(R u72 Z814 72),(R u72 Z814 72)⟩,(R (R Z1814 u97 97) u103 103),(R u121 (R u91 Z3029 91) 121),Z5141⟩,⟨Z1065,(R u44 Z2227 44),Z3283,Z5496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5616 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1195 u85 85) u88 88),(R Z2351 u38 38),Z3351⟩,⟨⟨(R u65 Z447 65),Z6262,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1455,Z2551,Z3718⟩,⟨⟨(R Z721 u70 70),(R (R Z6956 u6 6) u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,(R u91 Z1590 91),(R (R (R Z2853 u103 103) u117 117) u120 120),Z5037⟩,⟨⟨Z906,Z7353,Z906,Z906⟩,(R u37 Z1959 37),(R u121 Z3132 121),Z5201⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5750,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 (R u27 Z1258 27) 57),Z2414,Z3465⟩,⟨⟨(R u91 Z548 91),(R (R Z6725 u6 6) u70 70),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1504,Z2589,Z3775⟩,⟨⟨Z761,(R (R Z6987 u6 6) u70 70),Z761,Z761⟩,Z1651,(R u57 Z2929 57),Z5083⟩,⟨⟨Z933,Z7693,Z933,Z933⟩,(R u121 Z2100 121),Z3200,Z5397⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5789,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u27 Z1377 27),Z2443,Z3572⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z6897 u6 6) u70 70),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1520,Z2651,Z3876⟩,⟨⟨(R Z799 u8 8),(R (R Z7006 u6 6) u70 70),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u102 Z1750 102),(R u121 Z2975 121),Z5115⟩,⟨⟨Z1019,Z7839,Z1019,Z1019⟩,Z2196,(R u56 Z3266 56),Z5461⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z6062 u6 6) u70 70),(R u72 Z334 72),(R u72 Z334 72)⟩,(R u27 Z1398 27),Z2471,Z3644⟩,⟨⟨Z671,(R (R Z6936 u6 6) u70 70),Z671,Z671⟩,Z1544,(R Z2699 u120 120),Z4964⟩,⟨⟨Z819,(R (R Z7029 u6 6) u70 70),Z819,Z819⟩,Z1850,Z3052,(R Z5150 u36 36)⟩,⟨(R u24 Z1097 24),(R u44 Z2235 44),Z3294,(R Z5544 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5570,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u24 Z1108 24),(R u44 (R Z2249 u36 36) 44),Z3306⟩,⟨⟨(R u72 Z397 72),(R (R Z6071 u6 6) u70 70),(R u72 Z397 72),(R u72 Z397 72)⟩,(R u91 Z1422 91),Z2485,Z3663⟩,⟨⟨(R u10 Z678 10),(R (R Z6942 u6 6) u70 70),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1551,(R u37 Z2720 37),Z5005⟩,⟨⟨Z826,(R (R Z7034 u6 6) u70 70),Z826,Z826⟩,(R Z1870 u108 108),Z3089,Z5158⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z5670 u36 36),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u24 Z1202 24),Z2374,Z3382⟩,⟨⟨(R u10 Z475 10),Z6598,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1483,Z2563,Z3742⟩,⟨⟨Z739,(R (R (R Z6963 u6 6) u70 70) u85 85),Z739,Z739⟩,(R u91 Z1598 91),(R u56 (R u24 Z2863 24) 56),Z5065⟩,⟨⟨Z918,Z7462,Z918,Z918⟩,(R u37 Z1971 37),Z3174,Z5320⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5761 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 (R u91 Z1296 91) 121),(R (R Z2432 u103 103) u109 109),Z3495⟩,⟨⟨(R u91 Z558 91),(R (R Z6730 u6 6) u70 70),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1509,Z2623,Z3837⟩,⟨⟨Z773,(R (R Z6993 u6 6) u70 70),Z773,Z773⟩,(R Z1658 u88 88),(R u121 Z2940 121),Z5091⟩,⟨⟨(R u91 Z971 91),Z7757,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2128 44),Z3211,Z5409⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5820,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u91 Z1382 91),(R u44 Z2448 44),Z3613⟩,⟨⟨Z621,(R (R Z6921 u6 6) u70 70),Z621,Z621⟩,Z1532,(R u56 Z2660 56),Z4904⟩,⟨⟨Z806,(R (R Z7012 u6 6) u70 70),Z806,Z806⟩,(R Z1787 u36 36),(R u121 Z2980 121),Z5125⟩,⟨Z1035,(R Z2217 u108 108),Z3274,Z5474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5596,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1148,(R u37 Z2285 37),(R Z3314 u120 120)⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z6086 u6 6) u70 70),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,(R u91 Z1426 91),(R u57 Z2493 57),Z3689⟩,⟨⟨Z687,(R (R (R Z6946 u6 6) u70 70) u85 85),Z687,Z687⟩,(R u27 Z1558 27),Z2771,(R Z5018 u36 36)⟩,⟨⟨(R u1 Z849 1),Z7142,(R u1 Z849 1),(R u1 Z849 1)⟩,(R (R u37 Z1888 37) u38 38),Z3100,Z5176⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z5710 u36 36),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u56 (R u24 Z1208 24) 56),Z2388,Z3413⟩,⟨⟨(R u10 Z483 10),(R (R Z6716 u6 6) u70 70),(R u10 Z483 10),(R u10 Z483 10)⟩,Z1496,Z2578,Z3747⟩,⟨⟨Z753,(R (R (R Z6968 u6 6) u70 70) u85 85),Z753,Z753⟩,(R u24 Z1626 24),(R u56 (R u24 Z2872 24) 56),Z5073⟩,⟨⟨Z925,Z7467,Z925,Z925⟩,Z2011,Z3181,Z5366⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5771 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1344,(R u44 Z2436 44),Z3522⟩,⟨⟨(R u10 Z576 10),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u10 Z576 10),(R u10 Z576 10)⟩,Z1513,Z2632,Z3859⟩,⟨⟨Z778,(R (R Z6998 u6 6) u70 70),Z778,Z778⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2945 121),Z5099⟩,⟨⟨Z989,Z7803,Z989,Z989⟩,(R u10 Z2135 10),Z3246,Z5441⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5872,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1387 91),(R u44 Z2452 44),Z3632⟩,⟨⟨Z647,(R (R Z6926 u6 6) u70 70),Z647,Z647⟩,Z1536,Z2681,Z4914⟩,⟨⟨(R u72 Z811 72),(R (R Z7022 u6 6) u70 70),(R u72 Z811 72),(R u72 Z811 72)⟩,Z1811,(R u57 (R u27 Z3003 27) 57),Z5136⟩,⟨(R Z1040 u88 88),Z2222,(R u56 Z3279 56),Z5491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5608 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1164,Z2345,Z3326⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z6092 u6 6) u70 70),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u91 Z1430 91),(R u121 Z2529 121),Z3694⟩,⟨⟨Z707,(R (R Z6953 u6 6) u70 70),Z707,Z707⟩,(R u91 Z1584 91),(R (R Z2801 u117 117) u120 120),Z5026⟩,⟨⟨Z883,Z7167,Z883,Z883⟩,(R u102 (R u101 Z1936 101) 102),(R u57 Z3106 57),Z5184⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5735,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 (R u24 Z1216 24) 56),Z2403,Z3441⟩,⟨⟨(R u91 Z541 91),(R (R Z6721 u6 6) u70 70),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1501,Z2585,Z3756⟩,⟨⟨Z758,(R (R Z6983 u6 6) u70 70),Z758,Z758⟩,Z1644,(R u56 (R u24 Z2878 24) 56),(R Z5078 u36 36)⟩,⟨⟨Z930,Z7485,Z930,Z930⟩,(R u72 Z2055 72),Z3193,(R Z5379 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5778 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1355,(R u44 Z2440 44),Z3563⟩,⟨⟨(R u44 Z584 44),(R (R Z6893 u6 6) u70 70),(R u44 Z584 44),(R u44 Z584 44)⟩,Z1517,Z2647,Z3868⟩,⟨⟨Z784,(R (R Z7003 u6 6) u70 70),Z784,Z784⟩,(R (R Z1735 u36 36) u38 38),(R u57 Z2953 57),Z5106⟩,⟨⟨Z1005,Z7811,Z1005,Z1005⟩,(R (R Z2169 u74 74) u108 108),Z3257,(R Z5454 u36 36)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R (R Z6050 u6 6) u70 70) u85 85),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1393 91),Z2464,Z3639⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6931 u6 6) u70 70),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1540,(R Z2694 u120 120),Z4957⟩,⟨⟨Z816,(R (R Z7026 u6 6) u70 70),Z816,Z816⟩,(R (R Z1817 u97 97) u103 103),(R u121 (R u91 Z3038 91) 121),Z5145⟩,⟨Z1066,(R u44 Z2229 44),(R u56 Z3284 56),Z5525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5633,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1196 u85 85) u88 88),(R Z2353 u38 38),Z3352⟩,⟨⟨(R u65 Z450 65),Z6308,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1461,Z2554,Z3726⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z6957 u6 6) u70 70),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R u91 Z1591 91),(R (R (R Z2855 u103 103) u117 117) u120 120),Z5039⟩,⟨⟨Z910,Z7373,Z910,Z910⟩,(R u37 Z1960 37),(R u121 Z3138 121),Z5228⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5751,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 (R u27 Z1267 27) 57),Z2418,Z3470⟩,⟨⟨(R u91 Z550 91),(R (R Z6726 u6 6) u70 70),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1505,Z2594,Z3784⟩,⟨⟨Z765,(R (R Z6988 u6 6) u70 70),Z765,Z765⟩,(R Z1653 u88 88),(R u121 Z2931 121),Z5085⟩,⟨⟨Z934,Z7733,Z934,Z934⟩,(R u121 Z2106 121),Z3202,Z5398⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5793,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u91 Z1378 91),Z2444,Z3574⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z6898 u6 6) u70 70),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1524,(R u56 Z2652 56),Z3879⟩,⟨⟨(R Z801 u8 8),(R (R Z7007 u6 6) u70 70),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1752,(R u121 Z2976 121),Z5116⟩,⟨⟨Z1025,Z7845,Z1025,Z1025⟩,Z2207,(R u56 Z3269 56),Z5462⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6063 u6 6) u70 70),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R u27 Z1400 27),Z2475,Z3645⟩,⟨⟨(R u10 Z672 10),(R (R Z6937 u6 6) u70 70),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1545,(R u37 Z2703 37),Z4970⟩,⟨⟨(R u72 Z820 72),(R (R Z7030 u6 6) u70 70),(R u72 Z820 72),(R u72 Z820 72)⟩,Z1854,(R u44 Z3064 44),(R Z5151 u36 36)⟩,⟨(R u24 Z1099 24),(R u44 Z2236 44),Z3297,(R Z5550 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5587,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1139,(R u37 Z2278 37),(R Z3311 u120 120)⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R Z6072 u6 6) u70 70),(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,(R u91 Z1423 91),(R Z2486 u108 108),Z3665⟩,⟨⟨Z681,(R (R Z6943 u6 6) u70 70),Z681,Z681⟩,Z1552,Z2753,(R Z5012 u36 36)⟩,⟨⟨Z830,(R (R Z7035 u6 6) u70 70),Z830,Z830⟩,(R u37 Z1879 37),Z3093,Z5165⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5671 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u24 Z1203 24),(R u102 Z2375 102),Z3384⟩,⟨⟨(R u10 Z478 10),Z6606,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1489,Z2568,Z3743⟩,⟨⟨Z749,(R (R (R Z6965 u6 6) u70 70) u85 85),Z749,Z749⟩,Z1606,(R u56 (R u24 Z2866 24) 56),Z5066⟩,⟨⟨Z920,Z7463,Z920,Z920⟩,(R u37 Z1972 37),Z3177,Z5321⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5765 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1307,(R Z2433 u103 103),Z3517⟩,⟨⟨Z560,(R (R Z6885 u6 6) u70 70),Z560,Z560⟩,Z1510,Z2626,Z3841⟩,⟨⟨Z775,(R (R Z6995 u6 6) u70 70),Z775,Z775⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2941 121),(R Z5092 u36 36)⟩,⟨⟨(R u91 Z977 91),Z7765,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2129 44),Z3239,Z5431⟩⟩,⟨⟨⟨Z187,Z5850,Z187,Z187⟩,(R u91 Z1383 91),Z2449,Z3615⟩,⟨⟨Z640,(R (R Z6922 u6 6) u70 70),Z640,Z640⟩,Z1533,Z2662,Z4906⟩,⟨⟨Z807,(R (R Z7013 u6 6) u70 70),Z807,Z807⟩,(R Z1788 u36 36),(R u121 Z2981 121),Z5127⟩,⟨(R Z1036 u88 88),(R Z2219 u108 108),(R u56 Z3275 56),Z5481⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5599,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u24 Z1151 24),(R u37 Z2291 37),(R Z3315 u120 120)⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),(R (R Z6087 u6 6) u70 70),(R (R u72 (R Z405 u70 70) 72) u88 88),(R (R u72 (R Z405 u70 70) 72) u88 88)⟩,(R u91 Z1427 91),Z2511,Z3690⟩,⟨⟨(R u10 Z690 10),(R (R Z6949 u6 6) u70 70),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u27 Z1559 27),(R u102 Z2796 102),(R Z5020 u36 36)⟩,⟨⟨(R u65 Z859 65),Z7143,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u102 (R u101 Z1932 101) 102),(R Z3101 u108 108),Z5177⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5716 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 (R u24 Z1210 24) 56),Z2389,Z3415⟩,⟨⟨(R u10 Z484 10),(R (R Z6717 u6 6) u70 70),(R u10 Z484 10),(R u10 Z484 10)⟩,(R Z1498 u85 85),Z2580,Z3749⟩,⟨⟨Z754,(R (R (R Z6969 u6 6) u70 70) u85 85),Z754,Z754⟩,Z1629,(R u56 (R u24 Z2874 24) 56),Z5074⟩,⟨⟨Z926,Z7474,Z926,Z926⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3182,(R Z5373 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5772 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1348,Z2437,Z3524⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z6890 u6 6) u70 70),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1514,Z2639,Z3861⟩,⟨⟨Z780,(R (R Z6999 u6 6) u70 70),Z780,Z780⟩,Z1712,(R u57 Z2947 57),Z5100⟩,⟨⟨(R u24 Z990 24),Z7804,(R u24 Z990 24),(R u24 Z990 24)⟩,(R Z2164 u108 108),Z3247,Z5443⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z5954 u6 6) u70 70),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u91 Z1388 91),(R u44 Z2453 44),Z3633⟩,⟨⟨Z650,(R (R Z6928 u6 6) u70 70),Z650,Z650⟩,Z1537,Z2682,Z4937⟩,⟨⟨(R u72 Z812 72),(R (R Z7023 u6 6) u70 70),(R u72 Z812 72),(R u72 Z812 72)⟩,(R (R Z1812 u97 97) u103 103),(R u57 (R u27 Z3014 27) 57),(R Z5138 u36 36)⟩,⟨(R Z1041 u88 88),(R u44 Z2224 44),(R u56 Z3281 56),Z5492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5610 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1193,Z2348,Z3339⟩,⟨⟨(R u1 Z417 1),(R (R Z6094 u6 6) u70 70),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1446,(R (R Z2537 u97 97) u117 117),Z3696⟩,⟨⟨Z713,(R (R Z6954 u6 6) u70 70),Z713,Z713⟩,(R u91 Z1585 91),Z2806,Z5029⟩,⟨⟨Z894,Z7170,Z894,Z894⟩,(R u102 (R u101 Z1937 101) 102),(R u57 Z3110 57),Z5190⟩⟩,⟨⟨⟨Z88,Z5736,Z88,Z88⟩,(R u56 (R u24 Z1219 24) 56),Z2404,Z3443⟩,⟨⟨(R u91 Z544 91),(R (R Z6722 u6 6) u70 70),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1502,Z2586,Z3763⟩,⟨⟨Z759,(R (R Z6984 u6 6) u70 70),Z759,Z759⟩,Z1645,(R u56 (R u24 Z2879 24) 56),Z5081⟩,⟨⟨Z931,(R Z7588 u85 85),Z931,Z931⟩,Z2086,Z3195,(R Z5381 u36 36)⟩⟩,⟨⟨⟨Z141,(R Z5787 u36 36),Z141,Z141⟩,(R Z1356 u74 74),(R u44 Z2441 44),Z3564⟩,⟨⟨Z596,(R (R Z6895 u6 6) u70 70),Z596,Z596⟩,Z1518,(R u56 Z2648 56),Z3874⟩,⟨⟨Z787,(R (R Z7004 u6 6) u70 70),Z787,Z787⟩,(R Z1737 u38 38),(R u121 Z2973 121),Z5112⟩,⟨⟨(R u24 Z1008 24),Z7833,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2170,Z3260,Z5457⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R (R Z6052 u6 6) u70 70) u85 85),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u27 Z1395 27),Z2465,Z3641⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z6933 u6 6) u70 70) u85 85),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1542,(R Z2695 u120 120),Z4959⟩,⟨⟨(R u72 Z817 72),(R (R Z7027 u6 6) u70 70),(R u72 Z817 72),(R u72 Z817 72)⟩,Z1847,(R u121 (R u91 Z3040 91) 121),Z5146⟩,⟨Z1095,(R u44 Z2230 44),Z3291,Z5533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5636,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1197 u85 85) u88 88),(R Z2354 u38 38),Z3353⟩,⟨⟨(R Z455 u74 74),Z6538,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1469,Z2557,Z3727⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6958 u6 6) u70 70),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R u91 Z1592 91),(R (R (R Z2856 u103 103) u117 117) u120 120),Z5058⟩,⟨⟨Z911,Z7403,Z911,Z911⟩,(R u37 Z1961 37),(R u121 Z3144 121),(R Z5276 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5752,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 (R u91 Z1284 91) 121),Z2427,Z3471⟩,⟨⟨(R u91 Z554 91),(R (R Z6727 u6 6) u70 70),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1506,Z2615,Z3791⟩,⟨⟨Z768,(R (R Z6990 u6 6) u70 70),Z768,Z768⟩,(R Z1654 u88 88),(R u121 Z2932 121),Z5088⟩,⟨⟨Z935,Z7735,Z935,Z935⟩,(R (R Z2112 u97 97) u109 109),Z3207,Z5400⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5797,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u91 Z1379 91),Z2445,Z3579⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z6899 u6 6) u70 70),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1527,(R u56 Z2654 56),Z3881⟩,⟨⟨(R Z803 u8 8),(R (R Z7008 u6 6) u70 70),(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z1762 u97 97),(R u121 Z2977 121),(R Z5117 u36 36)⟩,⟨Z1029,Z2209,Z3271,(R Z5466 u36 36)⟩⟩,⟨⟨⟨(R u72 Z384 72),(R (R Z6066 u6 6) u70 70),(R u72 Z384 72),(R u72 Z384 72)⟩,(R u27 Z1401 27),Z2477,Z3647⟩,⟨⟨Z674,(R (R Z6938 u6 6) u70 70),Z674,Z674⟩,Z1547,(R u37 Z2710 37),Z4980⟩,⟨⟨(R u72 Z821 72),(R (R Z7031 u6 6) u70 70),(R u72 Z821 72),(R u72 Z821 72)⟩,Z1860,(R u44 Z3066 44),(R Z5154 u36 36)⟩,⟨Z1100,(R u44 Z2239 44),Z3300,Z5552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5588 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1144 u70 70) u85 85) u88 88),(R u37 Z2281 37),(R Z3312 u120 120)⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R Z6078 u6 6) u70 70),(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,(R u91 Z1424 91),(R Z2487 u108 108),Z3666⟩,⟨⟨(R u10 Z683 10),(R (R Z6944 u6 6) u70 70),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1553,(R u56 Z2754 56),(R Z5013 u36 36)⟩,⟨⟨(R u1 Z836 1),(R (R Z7036 u6 6) u70 70),(R u1 Z836 1),(R u1 Z836 1)⟩,(R u37 Z1880 37),Z3096,Z5171⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5691,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 (R u24 Z1205 24) 56),(R Z2378 u109 109),Z3385⟩,⟨⟨(R u10 Z481 10),Z6698,(R u10 Z481 10),(R u10 Z481 10)⟩,(R Z1494 u85 85),Z2571,Z3745⟩,⟨⟨Z751,(R (R (R Z6966 u6 6) u70 70) u85 85),Z751,Z751⟩,(R u24 Z1620 24),(R u56 (R u24 Z2868 24) 56),Z5070⟩,⟨⟨Z921,Z7464,Z921,Z921⟩,(R u37 Z1973 37),Z3178,Z5345⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5767 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u10 Z1324 10),(R (R Z2434 u103 103) u109 109),Z3519⟩,⟨⟨Z565,(R (R Z6886 u6 6) u70 70),Z565,Z565⟩,Z1511,Z2627,Z3854⟩,⟨⟨Z776,(R (R Z6996 u6 6) u70 70),Z776,Z776⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2942 121),Z5093⟩,⟨⟨(R u91 Z980 91),Z7771,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 (R u10 Z2130 10) 44),Z3240,Z5432⟩⟩,⟨⟨⟨Z191,Z5851,Z191,Z191⟩,(R u91 Z1384 91),Z2450,Z3619⟩,⟨⟨Z643,(R (R Z6923 u6 6) u70 70),Z643,Z643⟩,Z1534,(R u56 Z2665 56),Z4910⟩,⟨⟨(R u72 Z808 72),(R (R Z7014 u6 6) u70 70),(R u72 Z808 72),(R u72 Z808 72)⟩,Z1791,(R u121 Z2982 121),(R Z5128 u36 36)⟩,⟨(R Z1037 u88 88),(R Z2220 u108 108),Z3277,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5601,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u24 Z1152 24),Z2329,(R Z3316 u120 120)⟩,⟨⟨Z406,(R (R Z6088 u6 6) u70 70),Z406,Z406⟩,(R u91 Z1428 91),(R u121 Z2516 121),Z3691⟩,⟨⟨Z700,(R (R Z6950 u6 6) u70 70),Z700,Z700⟩,(R u27 Z1565 27),(R u102 Z2798 102),Z5021⟩,⟨⟨(R u65 Z866 65),Z7160,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u102 (R u101 Z1933 101) 102),(R Z3102 u108 108),Z5178⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5718,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u24 Z1212 24),Z2392,Z3417⟩,⟨⟨(R u10 Z485 10),(R (R (R Z6718 u6 6) u70 70) u85 85),(R u10 Z485 10),(R u10 Z485 10)⟩,(R Z1499 u85 85),Z2582,Z3750⟩,⟨⟨Z755,(R (R (R Z6970 u6 6) u70 70) u85 85),Z755,Z755⟩,Z1635,(R u56 (R u24 Z2875 24) 56),Z5075⟩,⟨⟨Z927,Z7478,Z927,Z927⟩,(R u102 (R u72 Z2050 72) 102),Z3184,(R Z5375 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5773 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1351,Z2438,Z3525⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z6891 u6 6) u70 70),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1515,Z2644,Z3864⟩,⟨⟨Z781,(R (R Z7000 u6 6) u70 70),Z781,Z781⟩,(R (R Z1733 u36 36) u38 38),(R u57 Z2948 57),Z5101⟩,⟨⟨(R u24 Z1001 24),Z7807,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R (R Z2165 u74 74) u108 108),Z3251,(R Z5444 u36 36)⟩⟩,⟨⟨⟨Z300,(R (R Z6030 u6 6) u70 70),Z300,Z300⟩,(R u91 Z1390 91),(R u44 Z2454 44),Z3635⟩,⟨⟨(R Z665 u69 69),(R (R Z6929 u6 6) u70 70),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1538,Z2683,Z4941⟩,⟨⟨Z813,(R (R Z7024 u6 6) u70 70),Z813,Z813⟩,(R (R Z1813 u97 97) u103 103),(R u57 (R u27 Z3015 27) 57),Z5139⟩,⟨Z1063,(R u44 Z2226 44),(R u56 Z3282 56),Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5615 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1194,(R Z2350 u38 38),Z3341⟩,⟨⟨(R u65 Z443 65),(R (R Z6098 u6 6) u70 70),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,Z2541,Z3697⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z6955 u6 6) u70 70),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R u91 Z1586 91),Z2850,Z5033⟩,⟨⟨Z901,Z7171,Z901,Z901⟩,(R u102 (R u101 Z1939 101) 102),(R u57 Z3112 57),Z5191⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5737,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u24 (R Z1222 u8 8) 24),Z2406,Z3460⟩,⟨⟨(R u91 Z546 91),(R (R Z6723 u6 6) u70 70),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1503,Z2587,Z3773⟩,⟨⟨Z760,(R (R Z6986 u6 6) u70 70),Z760,Z760⟩,Z1648,(R u57 Z2915 57),Z5082⟩,⟨⟨Z932,Z7688,Z932,Z932⟩,(R u121 Z2093 121),Z3199,Z5383⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5788 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R Z1357 u74 74),(R u44 Z2442 44),Z3570⟩,⟨⟨Z608,(R (R Z6896 u6 6) u70 70),Z608,Z608⟩,Z1519,Z2649,Z3875⟩,⟨⟨Z793,(R (R Z7005 u6 6) u70 70),Z793,Z793⟩,(R u102 Z1749 102),(R u121 Z2974 121),Z5113⟩,⟨⟨Z1018,Z7836,Z1018,Z1018⟩,(R u44 Z2175 44),Z3264,Z5459⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (R Z6061 u6 6) u70 70),(R u72 Z331 72),(R u72 Z331 72)⟩,(R u27 Z1397 27),Z2469,Z3642⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6935 u6 6) u70 70),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1543,(R Z2696 u120 120),Z4960⟩,⟨⟨(R u72 Z818 72),(R (R Z7028 u6 6) u70 70),(R u72 Z818 72),(R u72 Z818 72)⟩,Z1848,(R u121 (R u91 Z3041 91) 121),(R Z5148 u36 36)⟩,⟨(R u24 Z1096 24),(R u44 Z2233 44),Z3293,(R Z5542 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5656,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R (R Z1198 u85 85) u88 88),(R Z2355 u38 38),Z3355⟩,⟨⟨(R u10 Z471 10),Z6558,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1476,Z2560,Z3729⟩,⟨⟨Z724,(R (R (R Z6961 u6 6) u70 70) u85 85),Z724,Z724⟩,(R u91 Z1596 91),(R (R Z2857 u103 103) u120 120),Z5062⟩,⟨⟨Z913,Z7445,Z913,Z913⟩,(R u37 Z1962 37),(R (R Z3155 u109 109) u117 117),(R Z5317 u36 36)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5754 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u121 (R u91 Z1293 91) 121),(R (R Z2429 u103 103) u109 109),Z3472⟩,⟨⟨(R u91 Z555 91),(R (R Z6728 u6 6) u70 70),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1507,Z2616,Z3823⟩,⟨⟨Z770,(R (R Z6991 u6 6) u70 70),Z770,Z770⟩,(R Z1656 u88 88),(R u121 Z2933 121),Z5089⟩,⟨⟨(R u27 Z954 27),Z7744,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2117,Z3208,Z5403⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5799,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u91 Z1380 91),(R u44 Z2446 44),Z3589⟩,⟨⟨(R Z616 u108 108),(R (R Z6900 u6 6) u70 70),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1529,Z2656,Z4087⟩,⟨⟨Z804,(R (R Z7010 u6 6) u70 70),Z804,Z804⟩,Z1765,(R u121 Z2978 121),Z5120⟩,⟨Z1030,Z2211,(R u56 Z3272 56),(R Z5470 u36 36)⟩⟩,⟨⟨⟨(R u72 Z386 72),(R (R Z6069 u6 6) u70 70),(R u72 Z386 72),(R u72 Z386 72)⟩,(R u27 Z1403 27),(R Z2482 u108 108),Z3651⟩,⟨⟨Z675,(R (R Z6940 u6 6) u70 70),Z675,Z675⟩,Z1548,(R u37 Z2716 37),(R Z4981 u36 36)⟩,⟨⟨Z822,(R (R Z7032 u6 6) u70 70),Z822,Z822⟩,Z1863,(R u44 Z3069 44),(R Z5155 u36 36)⟩,⟨Z1102,(R u44 Z2242 44),Z3302,Z5557⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17934 ok17934)
