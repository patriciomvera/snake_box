import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s36547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178813) (lf 57349) (lf 57349)) (node (lf 811043) (lf 1080989267981631588) (lf 811043) (lf 811043)) (node (lf 1859779) (lf 1112497969007476748) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 114358739402766) (lf 8255299691) (lf 8255299691))) (node (node (lf 40134925950983) (lf 3211631) (lf 40134925950983) (lf 40134925950983)) (node (lf 163834346553390) (lf 837764099160358940) (lf 163834346553390) (lf 163834346553390)) (node (lf 1679499) (lf 2023456) (lf 1679499) (lf 1679499)) (node (lf 16175194321) (lf 108856349163552) (lf 16175194321) (lf 16175194321))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 29139004497941) (lf 29139004497941)) (node (lf 466967) (lf 1080958479173025822) (lf 466967) (lf 466967)) (node (lf 12544308434414017740820) (lf 7231763262812585050120) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980599019) (lf 114362363281476) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404224882845128286226) (lf 1080971124630487086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916399665325) (lf 1026943871886327904) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 9395503116) (lf 15504023779) (lf 15504023779)) (lf 3293453))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 7084252369413516525592) (lf 99517413499043) (lf 99517413499043)) (node (lf 47833655336967) (lf 98415820406798) (lf 47833655336967) (lf 47833655336967)) (node (lf 139104127639781) (lf 882786895388868628) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449485359) (lf 9297942725255005323292) (lf 7449485359) (lf 7449485359)) (node (lf 15906480269) (lf 1062939679999754276) (lf 15906480269) (lf 15906480269)) (node (lf 2056439) (lf 1062963868517138464) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190661) (lf 963877533244899358) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023591) (lf 864785697729937448) (lf 2023591) (lf 2023591)) (node (lf 1108003719927611542) (lf 1071931485487104008) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980549869)) (node (node (lf 33537051025421) (lf 954870335869190202) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697948) (lf 8412580087702768582708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789637) (lf 7305757406889440149516) (lf 15369789637) (lf 15369789637)) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (node (lf 3154452519) (lf 6641611576436974796824) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453641) (lf 1112496870032703508) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 114359142055956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1216014782356905990) (lf 3441023) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 62126769446959) (lf 954848890963263516) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893165199) (lf 1112503470323793988) (lf 13893165199) (lf 13893165199)) (node (lf 8389566549) (lf 7674737337554715590692) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 963877533915988008) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 900815594529030190) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 7674728314962298044424) (lf 1794139) (lf 1794139)) (lf 17114734817)) (node (node (lf 18144022454287) (lf 1135014321366990912) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575599) (lf 882803942382665736) (lf 12953575599) (lf 12953575599)) (node (lf 13208400238163494748198) (lf 666610812324053006) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 8264852999531353325596) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 1062947928685772826) (lf 114912455598217) (lf 114912455598217)) (node (lf 9372026984762365821102) (lf 103364428267546) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 13959807116) (lf 1035935126880305176) (lf 13959807116) (lf 13959807116)) (node (lf 1482805) (lf 9298239962830412316700) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1112518863621029958) (lf 5839167571) (lf 5839167571)) (node (lf 2089207) (lf 1071965570347876400) (lf 2089207) (lf 2089207))) (node (node (lf 10330428900450345598996) (lf 125357413204068) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 1080966176693944378) (lf 1548349) (lf 1548349)) (node (lf 6107619359) (lf 7231790286609372577804) (lf 6107619359) (lf 6107619359)) (lf 3318163)) (node (node (lf 53328528793629) (lf 1135023667417153620) (lf 53328528793629) (lf 53328528793629)) (node (lf 11806208975238779568176) (lf 693631311851765772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175112393) (lf 7674584203072756809742) (lf 16175112393) (lf 16175112393)) (lf 3326257)))) (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 1017911383462019235) (lf 1080990367493259366) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953868501719538221060) (lf 1112503466565697548) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040960235) (lf 130851414065166) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152082650513412) (lf 3441009) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 1008900885000749084) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695883) (lf 882795691481915428) (lf 1695883) (lf 1695883)) (node (lf 1974481) (lf 130849266073632) (lf 1974481) (lf 1974481))) (node (node (lf 83417800140907063963435012) (lf 1080971123422527516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515699) (lf 783713204634501150) (lf 1515699) (lf 1515699)) (node (lf 117112149942421) (lf 8781289765007005958152) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114816731) (lf 130855037943876) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 878307492533633076) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021021) (lf 1135039059036438640) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 7305649320498383061004) (lf 1876069) (lf 1876069)) (lf 3244303))) (node (node (node (lf 1335443) (lf 3408201) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 7084261376612771282968) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 891811142040076302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590605) (lf 1071938082557001748) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 7084387479601361141788) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747535) (lf 1466416) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1071986461069115424) (lf 2056403) (lf 2056403))) (node (node (lf 6641530511650192507012) (lf 1080971123556745246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 1008900885806055464) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 7305649318299359805448) (lf 15101255833) (lf 15101255833)) (lf 1139548161054703804)) (node (node (lf 33537050976269) (lf 1080971125435793466) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 8855464099248444571744) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 107761535320076) (lf 15906676933) (lf 15906676933)) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 11745435815) (lf 810731503863889944) (lf 11745435815) (lf 11745435815)) (node (lf 1477224663142137864) (lf 936830094340128788) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826438094895) (lf 130851816718356) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671480967) (lf 756688304778575896) (lf 10671480967) (lf 10671480967)) (node (lf 1369155863667154990) (lf 9371909845535072895004) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62128917192777) (lf 16577495108) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852433461) (lf 8707800041680603316260) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 1080971124227833896) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1080959579624177710) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 108860778528776) (lf 6107586587) (lf 6107586587)) (lf 16980517057)) (node (node (lf 2080595991) (lf 1008916280780783688) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 936823494652878856) (lf 12819325087) (lf 12819325087)) (node (lf 16040911047) (lf 693632410088325134) (lf 16040911047) (lf 16040911047)) (lf 3424553))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (node (lf 10920724719606218145800) (lf 9297870667660967264284) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1712329) (lf 103366105989152) (lf 1712329) (lf 1712329)) (node (lf 62129856946225) (lf 114359544709146) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1543675923) (lf 1144021517937393688) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9372080982320913285148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 13959618640) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264583224) (lf 15838576688) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10268893333) (lf 13087637624) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 900825490133680192) (lf 33539064504349) (lf 33539064504349)) (node (lf 12913153246644708950046) (lf 693631310576697356) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3547567)) (node (node (lf 35736342732825) (lf 1035945575126450262) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208974138999439392) (lf 76973800161292) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 131956832239816) (lf 936826793187737614) (lf 131956832239816) (lf 131956832239816)) (lf 3506485)))) (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 131954482544752) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167502018) (lf 16577036300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846282987) (lf 882786895388737556) (lf 16846282987) (lf 16846282987))) (node (node (lf 13490004103) (lf 3359091) (lf 13490004103) (lf 13490004103)) (node (lf 129753983254668) (lf 1135001674567352348) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794187) (lf 936838887815667748) (lf 1794187) (lf 1794187)) (node (lf 1007699) (lf 13153894432) (lf 1007699) (lf 1007699))) (node (node (lf 83418980840616371454885892) (lf 878294296917508126) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023609) (lf 7084387480700872769566) (lf 2023609) (lf 2023609)) (node (lf 134704470204565) (lf 81372987424776) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065756268) (lf 129755660517446) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8043618171440365453450) (lf 1026927929504596020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557073053) (lf 8264952088618760306734) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918501) (lf 8781388846397831544844) (lf 64328745918501) (lf 64328745918501)) (lf 3391763))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 774711505085333528) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489772093634) (lf 9530433550) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298240007368016167084) (lf 7674728321559367811092) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 147336437276676) (lf 3375485) (lf 147336437276676) (lf 147336437276676)) (node (lf 104465350049934) (lf 9371783744745506291740) (lf 104465350049934) (lf 104465350049934)) (node (lf 5302181903) (lf 882808893070671932) (lf 5302181903) (lf 5302181903)) (node (lf 1728691) (lf 11006246948) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957683957892) (lf 94569274826792) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 1144008874627416104) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 891787497708060680) (lf 14295834777) (lf 14295834777)) (lf 14093884496544902529086)) (node (node (lf 103914386186381) (lf 900827140743299136) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523358271) (lf 666607515064238088) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 8707754992490189996044) (lf 15369543845) (lf 15369543845)) (lf 3178785))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 1080947481506611224) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1112518860265586708) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332299202606) (lf 891797393312579610) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 13892837519) (lf 878300893584719896) (lf 13892837519) (lf 13892837519)) (node (lf 434227) (lf 1008892086491807772) (lf 434227) (lf 434227)) (node (lf 1513271053890756686) (lf 1112503470458011718) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443547861) (lf 8781713118765142343716) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 107214062059566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 837768498280611892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 137453652033690) (lf 8707800026287440527368) (lf 137453652033690) (lf 137453652033690)) (lf 139654890127552)) (node (node (lf 105014032031887) (lf 109964249989192) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 9127223304) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 738668406630514702) (lf 131407143297191) (lf 131407143297191)) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3506535) (lf 11208302727) (lf 11208302727)) (node (lf 11342766217) (lf 6862945485923151052828) (lf 11342766217) (lf 11342766217)) (node (lf 745551) (lf 135802974158880) (lf 745551) (lf 745551)) (node (lf 1657386792662171696) (lf 8781713113267584204826) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403094675) (lf 107213927710748) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 783720903766032414) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 16577822828) (lf 14430134419) (lf 14430134419)) (node (lf 8389615723) (lf 108864268189756) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393365) (lf 878304193596047406) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311925) (lf 1080973873275338824) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 84671790792716) (lf 1843297) (lf 1843297)) (lf 3227913)) (node (node (lf 10625612834976808796184) (lf 1144031966183538774) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1597507) (lf 1112479277309526028) (lf 1597507) (lf 1597507)) (node (lf 131956832010408) (lf 103363622961166) (lf 131956832010408) (lf 131956832010408)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 139651063988344) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 1071955127001006092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1639371844329750628) (lf 6936714443421567451156) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 110511187370117) (lf 3506547) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 7895990175650529263644) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 12013830180) (lf 15906513101) (lf 15906513101)) (node (lf 2056437) (lf 13288128544) (lf 2056437) (lf 2056437))) (node (node (lf 117108257235091) (lf 878304192522305566) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564839) (lf 1008893186003435550) (lf 1564839) (lf 1564839)) (node (lf 5839052823) (lf 74770012176392) (lf 5839052823) (lf 5839052823)) (node (lf 1711436585663037500) (lf 130855843250256) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 18143888236557) (lf 1135014320561684532) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100905971885) (lf 8855446057362144362542) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426148) (lf 9395634188) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 864785696656195608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 98416223059988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007367613317292) (lf 7674737328758622568468) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758734477) (lf 3539325) (lf 13758734477) (lf 13758734477)) (node (lf 1071961176664227982) (lf 8265042150715703230492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448519) (lf 1071960077420576828) (lf 14027448519) (lf 14027448519)) (node (lf 8121131109) (lf 7305793448880598712356) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838675991) (lf 878304193193394216) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 7084387486198430908456) (lf 8120639529) (lf 8120639529)) (node (lf 123159665344664) (lf 1071931485487235080) (lf 123159665344664) (lf 123159665344664)) (lf 1148555360443678910)) (node (node (lf 103364630364308) (lf 1026927930309902400) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228243487) (lf 806234502379896840) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 8781587004781436207116) (lf 1892455) (lf 1892455)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 7084261378811794538524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 882803943590625306) (lf 13490512009) (lf 13490512009)) (node (lf 140203773452463) (lf 7674584209669826576410) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026924169) (lf 954870333587488792) (lf 14026924169) (lf 14026924169)) (node (lf 1482931) (lf 1026906485001322524) (lf 1482931) (lf 1482931)) (node (lf 15101206729) (lf 16577511494) (lf 15101206729) (lf 15101206729)) (node (lf 991351) (lf 13153894448) (lf 991351) (lf 991351))) (node (node (lf 18143619751945) (lf 109964250415176) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004373065261234) (lf 1080962878159061044) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510272543) (lf 7231763265011608305676) (lf 6510272543) (lf 6510272543)) (lf 3162371)) (node (node (lf 104464276209806) (lf 1026937276360065108) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738356162593) (lf 1062947927477813256) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023721) (lf 9529720846) (lf 15504023721) (lf 15504023721)) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 12416524425) (lf 756690507358601244) (lf 12416524425) (lf 12416524425)) (node (lf 1695949) (lf 135803645329440) (lf 1695949) (lf 1695949)) (node (lf 16175194349) (lf 11006148640) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 878307490923020316) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 963864888861179934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 1071986465699643500) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523833403) (lf 7674737355146901635140) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 963877534318641198) (lf 32437673631771) (lf 32437673631771)) (node (lf 11658900736126696718364) (lf 1008923975818674262) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6913040483) (lf 846753699786391564) (lf 6913040483) (lf 6913040483)) (lf 3178765)) (node (node (lf 10625756967207516209176) (lf 123158389522528) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 811075) (lf 1112496869495832588) (lf 811075) (lf 811075)) (node (lf 7315742819) (lf 8781532962685419290638) (lf 7315742819) (lf 7315742819)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3195197) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 125357412778084) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 936825693676134412) (lf 1613893) (lf 1613893)) (node (lf 909419) (lf 8707800029585975410702) (lf 909419) (lf 909419))) (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 163834346553378) (lf 864785696924631068) (lf 163834346553378) (lf 163834346553378)) (node (lf 1695939) (lf 129754385448992) (lf 1695939) (lf 1695939)) (node (lf 1974509) (lf 114354578391072) (lf 1974509) (lf 1974509))) (node (node (lf 46731190542357) (lf 1008913529384468508) (lf 46731190542357) (lf 46731190542357)) (node (lf 516135) (lf 94568604172318) (lf 516135) (lf 516135)) (node (lf 1531287650685190164) (lf 7674485120582419595272) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980599003) (lf 8707800059272789360708) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404368998033204142098) (lf 107214061633582) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916399665309) (lf 1080987067414872160) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789603) (lf 1062926485121400844) (lf 15369789603) (lf 15369789603)) (lf 3326221))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 8264843990133075312664) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151012359) (lf 806234502782550030) (lf 56630151012359) (lf 56630151012359)) (node (lf 139104396091621) (lf 891794094777827348) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 26941189316623) (lf 9371729701549977747484) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1071955128611618852) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1071971067906097184) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235077) (lf 1008913529518686238) (lf 117108257235077) (lf 117108257235077)) (node (lf 2023575) (lf 900814494748966952) (lf 2023575) (lf 2023575)) (node (lf 15101255893) (lf 738665108900970504) (lf 15101255893) (lf 15101255893)) (lf 16980549821)) (node (node (lf 18143888187405) (lf 1008913531397734458) (lf 18143888187405) (lf 18143888187405)) (node (lf 9298023808194401632412) (lf 8855446060660679245876) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369789605) (lf 103363488743436) (lf 15369789605) (lf 15369789605)) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 6912548903) (lf 783709906099617816) (lf 6912548903) (lf 6912548903)) (node (lf 44535120437257) (lf 891811142442729492) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 8707800032884510294036) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1216014783430647814) (lf 3473791) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 62126769446953) (lf 9298113862040845713436) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040714383) (lf 13153894451) (lf 16040714383) (lf 16040714383)) (node (lf 8389566517) (lf 108862657576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671562903) (lf 1008913530189774888) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 954858790057574446) (lf 12953526441) (lf 12953526441)) (node (lf 745555) (lf 107761266884616) (lf 745555) (lf 745555)) (lf 17114734785)) (node (node (lf 2214846491) (lf 1144021520621748288) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 1112496869227397128) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012120989734) (lf 6051198666989325418510) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3457381) (lf 1543626759) (lf 1543626759)) (node (lf 31339370061833) (lf 8412426952121298173980) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646789) (lf 1071955127940530202) (lf 1646789) (lf 1646789)) (node (lf 9372026984762097385646) (lf 107762474844186) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13959807112) (lf 1080971123154092056) (lf 13959807112) (lf 13959807112)) (node (lf 33538661720085) (lf 9372026939125384740892) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 1112519963132674118) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 13959299120) (lf 2023655) (lf 2023655))) (node (node (lf 10330428896601853558792) (lf 126456924831846) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026805) (lf 102266125090874) (lf 35738222026805) (lf 35738222026805)) (node (lf 8523571231) (lf 81373255860236) (lf 8523571231) (lf 8523571231)) (lf 3326211)) (node (node (lf 35736342749209) (lf 1144030866671910996) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238779568160) (lf 693631316415168524) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175112361) (lf 90169483231246) (lf 16175112361) (lf 16175112361)) (lf 3391797)))) (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 126456924405862) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 9395658764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726115) (lf 7231817312605183361044) (lf 15906726115) (lf 15906726115))) (node (node (lf 9740205152083657170950) (lf 3457393) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 1026915283510263836) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794243) (lf 882803944261713956) (lf 1794243) (lf 1794243)) (node (lf 1007733) (lf 12616957984) (lf 1007733) (lf 1007733))) (node (node (lf 83418980732527781374738436) (lf 107212853674012) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564857) (lf 7084360459103108497438) (lf 1564857) (lf 1564857)) (node (lf 16443416773) (lf 666607513789169672) (lf 16443416773) (lf 16443416773)) (node (lf 17114816699) (lf 114362497499206) (lf 17114816699) (lf 17114816699))) (node (node (lf 6862900449933387776138) (lf 900827139937992756) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138605) (lf 1144046258291196016) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162520133) (lf 7674584201973245181964) (lf 59930162520133) (lf 59930162520133)) (lf 3260687))) (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 8264852997332330070040) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 1112497969141694478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 103364025614356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 147336437276676) (lf 3539321) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449468943) (lf 8264979100320919928860) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 974896) (lf 5436465167) (lf 5436465167)) (node (lf 2056371) (lf 882795691481890852) (lf 2056371) (lf 2056371))) (node (node (lf 7822122132367603810436) (lf 107212987891742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639465) (lf 1026915284315570216) (lf 3825639465) (lf 3825639465)) (node (lf 14430052505) (lf 90169080578056) (lf 14430052505) (lf 14430052505)) (lf 2089087)) (node (node (lf 10478020867438799962132) (lf 107214866939962) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362592315) (lf 1080987063925211232) (lf 4362592315) (lf 4362592315)) (node (lf 15906676901) (lf 8707745985290935238668) (lf 15906676901) (lf 15906676901)) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (node (lf 11342766215) (lf 8265006119719660945432) (lf 11342766215) (lf 11342766215)) (node (lf 13490512069) (lf 12013699092) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332567834702) (lf 8781713109969049321492) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11745222791) (lf 878294296514854936) (lf 11745222791) (lf 11745222791)) (node (lf 11216124835161333678120) (lf 8412724189696705167388) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12396716473473078771784) (lf 1062957276212330564) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16980549861) (lf 8781587017975575740452) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546503) (lf 107213658980392) (lf 10671546503) (lf 10671546503)) (node (lf 4228358203) (lf 95669055324206) (lf 4228358203) (lf 4228358203)) (node (lf 8255135771) (lf 8707754990291166740488) (lf 8255135771) (lf 8255135771)) (lf 16980385985)) (node (node (lf 2080595983) (lf 1026930679290298440) (lf 2080595983) (lf 2080595983)) (node (lf 17114325179) (lf 936847137911209992) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 6051225688587089690638) (lf 16040911015) (lf 16040911015)) (lf 3457321))) (node (node (node (lf 4765048839) (lf 3408231) (lf 4765048839) (lf 4765048839)) (node (lf 10920724719606218129416) (lf 9371657643955939688476) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399305) (lf 107764152565792) (lf 14027399305) (lf 14027399305)) (node (lf 62129856716849) (lf 8781587012478017601562) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 878288799225069596) (lf 1812111379) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 774711505487986718) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698586323) (lf 16577593424) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161144) (lf 15972810800) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 10268893321) (lf 138551552737404) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 1080969475228827712) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913288357932333383710) (lf 693631311650439180) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3383707)) (node (node (lf 53328528777241) (lf 1080981571400237142) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575613) (lf 738667308125552652) (lf 12953575613) (lf 12953575613)) (node (lf 131956832239784) (lf 9529851918) (lf 131956832239784) (lf 131956832239784)) (lf 3522869)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 10773132748219717271556) (lf 1135039060579942512) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7822338331541218279556) (lf 1062947927746248716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 936830091722489876) (lf 1941613) (lf 1941613))) (node (node (lf 10268778629) (lf 3391859) (lf 10268778629) (lf 10268778629)) (node (lf 129754989961356) (lf 1144008873822109724) (lf 129754989961356) (lf 129754989961356)) (node (lf 1925259) (lf 936847139790258212) (lf 1925259) (lf 1925259)) (node (lf 811091) (lf 1062957271447273504) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371656237060) (lf 107213927727134) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564851) (lf 8265006123018195828766) (lf 1564851) (lf 1564851)) (node (lf 1098995421161226388) (lf 7231817306008113594376) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020088513050675347516) (lf 130855172161606) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8043618172539877081226) (lf 1035935128759353396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472877) (lf 7084387489496965791790) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162274341) (lf 882782497342357516) (lf 59930162274341) (lf 59930162274341)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 6641584554839210524696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 16577052686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855504637150434525356) (lf 107762072190996) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10537246853) (lf 3391869) (lf 10537246853) (lf 10537246853)) (node (lf 130854635823270) (lf 8265006121918684200988) (lf 130854635823270) (lf 130854635823270)) (node (lf 909391) (lf 1112496872717058108) (lf 909391) (lf 909391)) (node (lf 9224480056518695862450) (lf 1071946878650023972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957885309060) (lf 107213927809064) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 8264925063722461151272) (lf 4362543129) (lf 4362543129)) (node (lf 15101141145) (lf 936823494652854280) (lf 15101141145) (lf 15101141145)) (lf 17114816751)) (node (node (lf 103914386137229) (lf 954870336271843392) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341807) (lf 666607519627640840) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 8781541968785162420236) (lf 130307497435301) (lf 130307497435301)) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (node (lf 11745419399) (lf 6198817663272125448220) (lf 11745419399) (lf 11745419399)) (node (lf 14027399367) (lf 98416625713178) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735783) (lf 936833390257373210) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600842271574514024582) (lf 878304192119652376) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 483379) (lf 9298167905236374257692) (lf 483379) (lf 483379)) (node (lf 1513271053890756680) (lf 13288128563) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443547829) (lf 12616958000) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 107214464712756) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 864790096044884020) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523620443) (lf 129751499767816) (lf 8523620443) (lf 8523620443)) (lf 139654889996480)) (node (node (lf 855771350710796430) (lf 1135017070347386952) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9371810785588751483038) (lf 12013600776) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870067985174806694) (lf 78068547059726) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3539303) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 7084306414808068325404) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 114354578415648) (lf 876623) (lf 876623)) (node (lf 1657386792661942320) (lf 90163174998048) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 878297595318222876) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460757) (lf 864785697058848798) (lf 134702859460757) (lf 134702859460757)) (node (lf 8043744303020015894674) (lf 15972810803) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615707) (lf 114361826410556) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393353) (lf 878307492130979886) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311901) (lf 1080980470345105492) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223393) (lf 8707556834106585333772) (lf 6510223393) (lf 6510223393)) (lf 3260681)) (node (node (lf 10625756950164884652056) (lf 1026943873429831776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 565315) (lf 98415686320140) (lf 565315) (lf 565315)) (node (lf 131956697792680) (lf 7305793436785970806798) (lf 131956697792680) (lf 131956697792680)) (lf 3473719)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 10773348927599102173188) (lf 1144052856904466556) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1630279) (lf 1071933685114978316) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868458) (lf 7231862348601457147924) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11342651529) (lf 3539315) (lf 11342651529) (lf 11342651529)) (node (lf 3288719399) (lf 8264925057125391384604) (lf 3288719399) (lf 3288719399)) (node (lf 14027432077) (lf 16577232932) (lf 14027432077) (lf 14027432077)) (node (lf 2007267) (lf 1062958370958917664) (lf 2007267) (lf 2007267))) (node (node (lf 86321931657349) (lf 878307491057238046) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564823) (lf 783720904437121064) (lf 1564823) (lf 1564823)) (node (lf 12618104419007622332438) (lf 882780298318970888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599021) (lf 8781713142954398154832) (lf 16980599021) (lf 16980599021))) (node (node (lf 33537319477275) (lf 1144021519816441908) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100905971869) (lf 1008901982096457774) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604253569890156580) (lf 1062926485121531916) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3227927))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 900814493675225112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 806234503185203220) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664227982) (lf 9371846795140289593372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730831) (lf 891820490371940420) (lf 16040730831) (lf 16040730831)) (node (lf 8121131093) (lf 7674728330355460833316) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838659603) (lf 878307491728326696) (lf 5838659603) (lf 5838659603)) (node (lf 8120639513) (lf 8855446054063609479208) (lf 8120639513) (lf 8120639513)) (node (lf 117661972889752) (lf 7231970428395444469768) (lf 117661972889752) (lf 117661972889752)) (lf 17114833137)) (node (node (lf 103364630364300) (lf 1035935129564659776) (lf 103364630364300) (lf 103364630364300)) (node (lf 8523341871) (lf 98415417884680) (lf 8523341871) (lf 8523341871)) (node (lf 61029808365639) (lf 129751768203276) (lf 61029808365639) (lf 61029808365639)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 7379409283991684235292) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 891811142845382682) (lf 13490512009) (lf 13490512009)) (node (lf 9372026984762366017742) (lf 90170288537626) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026907785) (lf 963877532842246168) (lf 14026907785) (lf 14026907785)) (node (lf 1532083) (lf 9298185919634883772444) (lf 1532083) (lf 1532083)) (node (lf 16174948553) (lf 1062958370958917683) (lf 16174948553) (lf 16174948553)) (node (lf 1040503) (lf 1071964470836232240) (lf 1040503) (lf 1040503))) (node (node (lf 31338296188949) (lf 116561320181844) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227824150620029082) (lf 1135006073687605300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510207007) (lf 78074720927756) (lf 6510207007) (lf 6510207007)) (lf 3195139)) (node (node (lf 104464276177038) (lf 1035944475614822484) (lf 104464276177038) (lf 104464276177038)) (node (lf 35738222010417) (lf 1071955126732570632) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175128777) (lf 6936714440123032567822) (lf 16175128777) (lf 16175128777)) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (node (lf 828755251310133384) (lf 9371702679952213475356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679555) (lf 417824) (lf 1679555) (lf 1679555)) (node (lf 132507192107217) (lf 1062939679260966944) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46730922074131) (lf 900805696709787676) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 1008900885134966814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531287650685304900) (lf 6051162634893771505672) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8255266875) (lf 108864805060676) (lf 8255266875) (lf 8255266875))) (node (node (lf 32437539397651) (lf 1008913530592428078) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115557187765) (lf 1080981569856733270) (lf 106115557187765) (lf 106115557187765)) (node (lf 7181475939) (lf 882782497342226444) (lf 7181475939) (lf 7181475939)) (lf 3195149)) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 891789696731340812) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 7674737325460087685134) (lf 8255283307) (lf 8255283307)) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 1135032463510175844) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 936847138179645452) (lf 55531042054213) (lf 55531042054213)) (node (lf 876643) (lf 8781587005880947834894) (lf 876643) (lf 876643))) (node (node (lf 9740061028098481635332) (lf 3309935) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 900814493943660572) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794255) (lf 130853897093152) (lf 1794255) (lf 1794255)) (node (lf 16175177937) (lf 393248) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801155093) (lf 1026927927893983260) (lf 46732801155093) (lf 46732801155093)) (node (lf 516119) (lf 1144008873956327454) (lf 516119) (lf 516119)) (node (lf 14295916741) (lf 78074452492296) (lf 14295916741) (lf 14295916741)) (node (lf 16980598971) (lf 8781587035567761784900) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404369013426501156891) (lf 1135014320159031342) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399599773) (lf 1144037462198173792) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 1071933684510359564) (lf 15504007331) (lf 15504007331)) (lf 3162383))) (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 6198817661073102192664) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848834) (lf 846775145766289422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057823917) (lf 936830091722620948) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171595) (lf 3449251) (lf 1171595) (lf 1171595)) (node (lf 34637904994319) (lf 7379508363183486566428) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465223) (lf 135802839924784) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 15838576672) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 1026927928028200990) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 954857690277511208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150809) (lf 6936714436824497684488) (lf 14430150809) (lf 14430150809)) (lf 16980484285)) (node (node (lf 33537319477269) (lf 1026927929907249210) (lf 33537319477269) (lf 33537319477269)) (node (lf 9298010295745849426076) (lf 8855446071655795523656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 125909316706469) (lf 7305793435686459179020) (lf 125909316706469) (lf 125909316706469)) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3162451) (lf 9463472261) (lf 9463472261)) (node (lf 6912598055) (lf 8264952076524132401176) (lf 6912598055) (lf 6912598055)) (node (lf 1477220814650114056) (lf 936830091722645524) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826572574767) (lf 8781587009179482718228) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1216014783430770703) (lf 878287699444989976) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1369129474381430824) (lf 9371900838335818137628) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1712209) (lf 13154803780) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 8707755005684329529380) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429659287) (lf 1026927928699289640) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 963865989312331822) (lf 12953526425) (lf 12953526425)) (node (lf 1007707) (lf 8707745983091911983112) (lf 1007707) (lf 1007707)) (lf 17114603713)) (node (node (lf 2214846487) (lf 954873085252239432) (lf 2214846487) (lf 2214846487)) (node (lf 17114341567) (lf 891811141637423112) (lf 17114341567) (lf 17114341567)) (node (lf 16040911075) (lf 6936642382528994508814) (lf 16040911075) (lf 16040911075)) (lf 3375401))) (node (node (node (lf 2617368583) (lf 3506533) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606218145828) (lf 8855148809891132719132) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490495625) (lf 1112519960179884058) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 108861986488346) (lf 1974385) (lf 1974385))) (node (node (lf 13959790728) (lf 107212585238552) (lf 13959790728) (lf 13959790728)) (node (lf 64324987297813) (lf 1134992876326813724) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107619411) (lf 13959299123) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 1062963868517138480) (lf 2023639) (lf 2023639))) (node (node (lf 10330428900450345598984) (lf 131952938975299) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 1135009372222488634) (lf 35738222026781) (lf 35738222026781)) (node (lf 8523538463) (lf 8707529812508821061644) (lf 8523538463) (lf 8523538463)) (lf 3416479)) (node (node (lf 53328528793625) (lf 1008923977362178134) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806208975238779502624) (lf 76969236758540) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15369576617) (lf 8781388847497343172622) (lf 15369576617) (lf 15369576617)) (lf 3424565)))) (node (node (node (node (lf 548871) (lf 3473729) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 1135033563021803622) (lf 29139809902627) (lf 29139809902627)) (node (lf 97926681115941660810297348) (lf 12013633548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 84672327663636) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205152083657170948) (lf 3482023) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103365704188044) (lf 1080958479038808092) (lf 103365704188044) (lf 103365704188044)) (node (lf 1925315) (lf 891811143516471332) (lf 1925315) (lf 1925315)) (node (lf 958547) (lf 891820483057057824) (lf 958547) (lf 958547))) (node (node (lf 83418980840616371656237074) (lf 1135014318951071772) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1515687) (lf 8264952079822667284510) (lf 1515687) (lf 1515687)) (node (lf 14295802005) (lf 6051198663690790535176) (lf 14295802005) (lf 14295802005)) (node (lf 9372081034554964132026) (lf 8707800060372300988486) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043492070650799079562) (lf 954870335466537012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557138589) (lf 139649520484472) (lf 106115557138589) (lf 106115557138589)) (node (lf 55531981545509) (lf 90169349013516) (lf 55531981545509) (lf 55531981545509)) (lf 3293455))) (node (node (node (lf 1597603) (lf 3490121) (lf 1597603) (lf 1597603)) (node (lf 125905424130181) (lf 8855148807692109463576) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 9529876494) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497500845) (lf 8781496937186935144468) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17985282052) (lf 3187075) (lf 17985282052) (lf 17985282052)) (node (lf 131403384938639) (lf 8855274910680699322396) (lf 131403384938639) (lf 131403384938639)) (node (lf 647239) (lf 2023472) (lf 647239) (lf 647239)) (node (lf 1859795) (lf 891802890870849572) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309074) (lf 1135014319085289502) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 1080958479844114472) (lf 3825639449) (lf 3825639449)) (node (lf 15101239497) (lf 8781388844198808289288) (lf 15101239497) (lf 15101239497)) (lf 8523833455)) (node (node (lf 86322065875085) (lf 1135014320964337722) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592303) (lf 114361222750288) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 8781532961585907662860) (lf 16443547845) (lf 16443547845)) (lf 3293467))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 15503532199) (lf 8855446045267516456984) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 16577101844) (lf 13490512069) (lf 13490512069)) (node (lf 110620845065368920025317422) (lf 84665616826394) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892706439) (lf 107213927677976) (lf 13892706439) (lf 13892706439)) (node (lf 1369155863667154984) (lf 8486511165991677591580) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1513262256791076936) (lf 1112519962998456388) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549845) (lf 129753378816036) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429708439) (lf 1135014319756378152) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 1135002775152721966) (lf 4094124059) (lf 4094124059)) (node (lf 14698569883) (lf 8781541966586139164680) (lf 14698569883) (lf 14698569883)) (lf 16175079617)) (node (node (lf 2080563215) (lf 1035937878545055816) (lf 2080563215) (lf 2080563215)) (node (lf 12819226783) (lf 936823497270362120) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 7231817309306648477710) (lf 15503777959) (lf 15503777959)) (lf 3522857))) (node (node (node (lf 9597689991) (lf 3424615) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 774711505353768988) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399305) (lf 135802839924768) (lf 14027399305) (lf 14027399305)) (node (lf 62129722499121) (lf 129752707727386) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82814444134824463330082835) (lf 878294296783290396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447589) (lf 7084306415907579953182) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 1062963873282097232) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 7305793462074738245692) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 139651064365182) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 1135012670757371968) (lf 68723570860061) (lf 68723570860061)) (node (lf 12913288357932064948254) (lf 7231817308207136849932) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3178761)) (node (node (lf 53330676293661) (lf 117660831383638) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559225) (lf 806234502648332300) (lf 12953559225) (lf 12953559225)) (node (lf 1080990369708572840) (lf 1071934784022118414) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3359031)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773348927599102173218) (lf 1144046259834699888) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412634141899923931268) (lf 1112518859728715788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930667) (lf 9932374036) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11342520453) (lf 3424627) (lf 11342520453) (lf 11342520453)) (node (lf 1062952877763625100) (lf 6641611578635998052380) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8634058124478226382986) (lf 936838890433151012) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 111830139851395718072385586) (lf 1071964470836232224) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86321931657363) (lf 878297595452440606) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466535) (lf 8265042151815214858270) (lf 1466535) (lf 1466535)) (node (lf 1761367) (lf 84671522357256) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756220) (lf 8781713137456840015942) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1286173) (lf 1080971125033140276) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 8412580084404233699374) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328208785445) (lf 891789696731316236) (lf 64328208785445) (lf 64328208785445)) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 8264898033328603856920) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 1062947927880466446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007368015970476) (lf 8707745989688981749780) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11610988677) (lf 3416479) (lf 11610988677) (lf 11610988677)) (node (lf 130853629116558) (lf 8855301932278463594524) (lf 130853629116558) (lf 130853629116558)) (node (lf 647183) (lf 891816092325429308) (lf 647183) (lf 647183)) (node (lf 2007157) (lf 7231970443788607258660) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 878297596123529256) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 6862999535715749363752) (lf 8120705081) (lf 8120705081)) (node (lf 123159665344712) (lf 9127198728) (lf 123159665344712) (lf 123159665344712)) (lf 17114816703)) (node (node (lf 846763051944411276) (lf 963877535526600768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228341791) (lf 806229004821676040) (lf 4228341791) (lf 4228341791)) (node (lf 134705543946405) (lf 114358605185036) (lf 134705543946405) (lf 134705543946405)) (lf 3277089))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 774706007795548188) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 806234503587856410) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192058031) (lf 10335027226) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9597722761) (lf 878307490654584856) (lf 9597722761) (lf 9597722761)) (node (lf 417827) (lf 9371954881531346681884) (lf 417827) (lf 417827)) (node (lf 14027432137) (lf 13289021510) (lf 14027432137) (lf 14027432137)) (node (lf 16443416757) (lf 891820483057057840) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143619768341) (lf 107214867365946) (lf 18143619768341) (lf 18143619768341)) (node (lf 138001394393243) (lf 900818893063913524) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510305311) (lf 130851011411976) (lf 6510305311) (lf 6510305311)) (lf 139654084690112)) (node (node (lf 87421510402190) (lf 1144024269602144328) (lf 87421510402190) (lf 87421510402190)) (node (lf 1581121) (lf 9127780360) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 846754799298019342) (lf 16175128805) (lf 16175128805)) (lf 3309867))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 12416524453) (lf 8264898035527627112476) (lf 12416524453) (lf 12416524453)) (node (lf 876635) (lf 114361222430752) (lf 876635) (lf 876635)) (node (lf 1657386792527724592) (lf 891802890870751264) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14161240211) (lf 878300893853155356) (lf 14161240211) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 900814494077878302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 15973376110) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 129754989428796) (lf 8389615675) (lf 8389615675))) (node (node (lf 828746454143238280) (lf 900827139535339566) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570810909) (lf 116559776251988) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556703776) (lf 738667307118886924) (lf 193520556703776) (lf 193520556703776)) (lf 3293449)) (node (node (lf 10625756967207516225564) (lf 1035951072684589152) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 581699) (lf 135799081664524) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 7674728318260832927758) (lf 1925227) (lf 1925227)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 5829873772398985314328) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630151028807) (lf 806225706689396750) (lf 56630151028807) (lf 56630151028807)) (node (lf 1639378441399517284) (lf 7674584206371291693076) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13490135177) (lf 3252619) (lf 13490135177) (lf 13490135177)) (node (lf 4228259887) (lf 8855220867485170778140) (lf 4228259887) (lf 4228259887)) (node (lf 15906480325) (lf 1062939679261089828) (lf 15906480325) (lf 15906480325)) (node (lf 2007251) (lf 1071965570347876384) (lf 2007251) (lf 2007251))) (node (node (lf 99516339658901) (lf 900827138461597726) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023615) (lf 810742502201393192) (lf 2023615) (lf 2023615)) (node (lf 14430134471) (lf 9127067656) (lf 14430134471) (lf 14430134471)) (node (lf 16980598973) (lf 130857722298476) (lf 16980598973) (lf 16980598973))) (node (node (lf 15944730714125) (lf 878307492936286266) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905906333) (lf 8855274923874838855732) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604257418382180388) (lf 1071933684510490636) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375385))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855876) (lf 1080958478770372632) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535120453701) (lf 846775146168942612) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 8707754996888236507156) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622121) (lf 8265096193911231774748) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448463) (lf 1112497972765573188) (lf 14027448463) (lf 14027448463)) (node (lf 8121131061) (lf 107763145932836) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 900827139132686376) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 810743601981456430) (lf 12953526453) (lf 12953526453)) (node (lf 123159665246360) (lf 103363220307976) (lf 123159665246360) (lf 123159665246360)) (lf 17114833121)) (node (node (lf 103364630315148) (lf 1080971125838446656) (lf 103364630315148) (lf 103364630315148)) (node (lf 8523341855) (lf 846775145363636232) (lf 8523341855) (lf 8523341855)) (node (lf 61029808136231) (lf 130851279847436) (lf 61029808136231) (lf 61029808136231)) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663433) (lf 7822131141761518780444) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399365) (lf 936847139119169562) (lf 14027399365) (lf 14027399365)) (node (lf 9372026984762366017710) (lf 936833390257504282) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9530605704) (lf 1008913529116033048) (lf 9530605704) (lf 9530605704)) (node (lf 1466531) (lf 9371972895929856196636) (lf 1466531) (lf 1466531)) (node (lf 16175079633) (lf 1062958375723958342) (lf 16175079633) (lf 16175079633)) (node (lf 974951) (lf 13288128560) (lf 974951) (lf 974951))) (node (node (lf 31338296188937) (lf 117660831809622) (lf 31338296188937) (lf 31338296188937)) (node (lf 1126003273486450842) (lf 864793394579767354) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523620383) (lf 666609712812425228) (lf 8523620383) (lf 8523620383)) (lf 3227907)) (node (node (lf 18144022470681) (lf 1080980471888609364) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221944865) (lf 666609714087493644) (lf 35738221944865) (lf 35738221944865)) (node (lf 16175128745) (lf 7231862345302922264590) (lf 16175128745) (lf 16175128745)) (lf 3244337))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 163831125229602) (lf 783720903631814684) (lf 163831125229602) (lf 163831125229602)) (node (lf 1794253) (lf 1466400) (lf 1794253) (lf 1794253)) (node (lf 1974511) (lf 1071946878649925664) (lf 1974511) (lf 1974511))) (node (node (lf 29139004465171) (lf 900827138327379996) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 1026915283644481566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531270608053633044) (lf 7305541231908302716936) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8255135803) (lf 8707755023276515573828) (lf 8255135803) (lf 8255135803))) (node (node (lf 50031738724379) (lf 1026927929101942830) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187757) (lf 117659287879766) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778806307) (lf 891789696731185164) (lf 6778806307) (lf 6778806307)) (lf 3244301)) (node (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 891811141905858572) (lf 1630403) (lf 1630403)) (node (lf 893035) (lf 108861181181966) (lf 893035) (lf 893035)) (lf 3506491))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1144039662764933220) (lf 15235080355) (lf 15235080355)) (node (lf 46734143692805) (lf 936825696293617676) (lf 46734143692805) (lf 46734143692805)) (node (lf 1007723) (lf 129751902421006) (lf 1007723) (lf 1007723))) (node (node (lf 9740205143286557491204) (lf 3342703) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 954857689472204828) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925327) (lf 846775147242684452) (lf 1925327) (lf 1925327)) (node (lf 16175177937) (lf 129749620228128) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801187861) (lf 1035935127148740636) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 6862972508620426952734) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916693) (lf 8707502788712033533960) (lf 14295916693) (lf 14295916693)) (node (lf 17114816747) (lf 129755526299716) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404369013426366930962) (lf 878304193998700596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021037) (lf 131952939040880) (lf 139100906021037) (lf 139100906021037)) (node (lf 8634112179769926238370) (lf 738667307924226060) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211535))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 95119098552453) (lf 6641539518842936737816) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 882803942785318926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091565) (lf 9932505108) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 61027123601455) (lf 8855247889082935050268) (lf 61027123601455) (lf 61027123601455)) (node (lf 663631) (lf 417840) (lf 663631) (lf 663631)) (node (lf 2056419) (lf 15972810784) (lf 2056419) (lf 2056419))) (node (node (lf 117110136348821) (lf 1035935127282958366) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 963864889532268584) (lf 1515577) (lf 1515577)) (node (lf 15101255881) (lf 7231862342004387381256) (lf 15101255881) (lf 15101255881)) (lf 139104664527037)) (node (node (lf 33537319477261) (lf 1035935129162006586) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808193998979228) (lf 1035945570093285462) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613413) (lf 7674728317161321299980) (lf 16443613413) (lf 16443613413)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 11342766243) (lf 8855247886883911794712) (lf 11342766243) (lf 11342766243)) (node (lf 1477224663142154248) (lf 936847138716516372) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 69826438291503) (lf 129752305074196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961593105864873598982) (lf 878288798956634136) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1369155862660497448) (lf 8265105201110486532124) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 53331750412361) (lf 13154312260) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564533) (lf 114360215797796) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546515) (lf 1035935127954047016) (lf 10671546515) (lf 10671546515)) (node (lf 12416524441) (lf 1008901985586118702) (lf 12416524441) (lf 12416524441)) (node (lf 745499) (lf 8781532959386884407304) (lf 745499) (lf 745499)) (lf 16980517089)) (node (node (lf 2214846479) (lf 963880284506996808) (lf 2214846479) (lf 2214846479)) (node (lf 12819325103) (lf 1112497968739041288) (lf 12819325103) (lf 12819325103)) (node (lf 15504007367) (lf 81373390077966) (lf 15504007367) (lf 15504007367)) (lf 3408169))) (node (node (node (lf 4764852231) (lf 3539301) (lf 4764852231) (lf 4764852231)) (node (lf 10920724715757726105608) (lf 711654511084814364) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490495625) (lf 98417296834592) (lf 13490495625) (lf 13490495625)) (node (lf 62129856946257) (lf 8707755000186771390490) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 1144000075715772444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102157552558725185994768402) (lf 13960110160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 206716307161204) (lf 1071971067906097200) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10330428900450345582600) (lf 131954482970736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 1144016571477246010) (lf 68723839311931) (lf 68723839311931)) (node (lf 12913288357932333449294) (lf 8781316788803793485836) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3514795)) (node (node (lf 53330676293663) (lf 1026938375871692886) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238511067168) (lf 98415686189068) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16174882985) (lf 882783596853985294) (lf 16174882985) (lf 16174882985)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3506497) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 1144040762276560998) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940565910645915652) (lf 9396215820) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943843) (lf 81367081943060) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268778631) (lf 3539313) (lf 10268778631) (lf 10268778631)) (node (lf 129754989961380) (lf 94568469954588) (lf 129754989961380) (lf 129754989961380)) (node (lf 1925339) (lf 1112497970618089508) (lf 1925339) (lf 1925339)) (node (lf 1007715) (lf 936856480001851424) (lf 1007715) (lf 1007715))) (node (node (lf 83418980840614172431630340) (lf 1144021518205829148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515671) (lf 8855247890182446678046) (lf 1515671) (lf 1515671)) (node (lf 16443416725) (lf 7231790284410349322248) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 8781587036667273412678) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263818) (lf 1008913530995081268) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472885) (lf 7084360467899201519662) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918533) (lf 8707601870102859120652) (lf 64328745918533) (lf 64328745918533)) (lf 3326223))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 711652312061558808) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 12013649934) (lf 127008023044231) (lf 127008023044231)) (node (lf 9298240007368016167116) (lf 7305793440084505690132) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 17985404941) (lf 3219847) (lf 17985404941) (lf 17985404941)) (node (lf 131404458745999) (lf 9297996768450533867548) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 135805658841136) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 936838887815643172) (lf 1859763) (lf 1859763))) (node (node (lf 7822230218758660702340) (lf 1144021518340046878) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639541) (lf 1135001675372658728) (lf 8120639541) (lf 8120639541)) (node (lf 15101239449) (lf 882780298319101960) (lf 15101239449) (lf 15101239449)) (lf 8523735103)) (node (node (lf 103914386186389) (lf 1144021520219095098) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592287) (lf 806221308240166920) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 108861046964236) (lf 16443547813) (lf 16443547813)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 1008889887468552216) (lf 11745419427) (lf 11745419427)) (node (lf 110514274869385) (lf 1062947928283119636) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361578709332567638062) (lf 882790193923620890) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11745353871) (lf 878297595049787416) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 8855446047466539712540) (lf 1466419) (lf 1466419)) (node (lf 1513271052884099144) (lf 936857586157355078) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16980549813) (lf 130852890460196) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 1144021519011135528) (lf 14429642887) (lf 14429642887)) (node (lf 8254890043) (lf 1144009974407479342) (lf 8254890043) (lf 8254890043)) (node (lf 16846119067) (lf 114358336749576) (lf 16846119067) (lf 16846119067)) (lf 139654890127584)) (node (node (lf 87421577519247) (lf 1080973874818842696) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 1112503466297262088) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 84671925010446) (lf 131407143526599) (lf 131407143526599)) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3457383) (lf 10134560903) (lf 10134560903)) (node (lf 11342766245) (lf 6420223628153316507676) (lf 11342766245) (lf 11342766245)) (node (lf 1646729) (lf 108863664209952) (lf 1646729) (lf 1646729)) (node (lf 1657386792662171728) (lf 130852219371546) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10134659219) (lf 94568470110236) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 8264898036627138740254) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 15839158380) (lf 14698602707) (lf 14698602707)) (node (lf 8523849851) (lf 107764756545596) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268876937) (lf 878300895061114926) (lf 10268876937) (lf 10268876937)) (node (lf 35738221977629) (lf 1144019870012129344) (lf 35738221977629) (lf 35738221977629)) (node (lf 12913288354633530064926) (lf 7305604284502109274124) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3211529)) (node (node (lf 53330676293657) (lf 1135024766928781398) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115624304824) (lf 738667312688955404) (lf 106115624304824) (lf 106115624304824)) (node (lf 126459139653800) (lf 7231970431693979353102) (lf 126459139653800) (lf 126459139653800)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 10773348921001831055364) (lf 138551552344184) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670170696942895236) (lf 1071933684510515212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68727060930661) (lf 1062930883167911956) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13490004101) (lf 3473779) (lf 13490004101) (lf 13490004101)) (node (lf 1062952877763625100) (lf 7084333436405832597532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027432133) (lf 1112503468176310308) (lf 14027432133) (lf 14027432133)) (node (lf 2023669) (lf 936857579513495584) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190675) (lf 878300893987373086) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466519) (lf 8855446048566051340318) (lf 1466519) (lf 1466519)) (node (lf 5839151175) (lf 738665108095631368) (lf 5839151175) (lf 5839151175)) (node (lf 1711436586065690684) (lf 129756331606096) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 18143888236565) (lf 107214464286772) (lf 18143888236565) (lf 18143888236565)) (node (lf 103915996946589) (lf 8855337970971087274030) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134604257418382426180) (lf 936825693676109836) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 783720903363379224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 806229005626982420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298226494919463764140) (lf 8781532965983954173972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11611119757) (lf 3441021) (lf 11611119757) (lf 11611119757)) (node (lf 130854635823246) (lf 9298023790048298139676) (lf 130854635823246) (lf 130854635823246)) (node (lf 7449731087) (lf 12617932860) (lf 7449731087) (lf 7449731087)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080579607) (lf 878300894658461736) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 7084360464600666636328) (lf 3825541145) (lf 3825541145)) (node (lf 1008923978503880856) (lf 1062924286098276360) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114718399)) (node (node (lf 86321998758028) (lf 1008913531800387648) (lf 86321998758028) (lf 86321998758028)) (node (lf 8523341883) (lf 98415417753608) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 8707800028486463782924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326241))) (node (node (node (lf 13221798021) (lf 3342687) (lf 13221798021) (lf 13221798021)) (node (lf 15503515783) (lf 6420178592157042720796) (lf 15503515783) (lf 15503515783)) (node (lf 1646791) (lf 846775146571595802) (lf 1646791) (lf 1646791)) (node (lf 140203907735727) (lf 7305649328194964455450) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14026924173) (lf 900827138058944536) (lf 14026924173) (lf 14026924173)) (node (lf 417811) (lf 8855464061865049227292) (lf 417811) (lf 417811)) (node (lf 15101206733) (lf 13288529990) (lf 15101206733) (lf 15101206733)) (node (lf 1135041811574325428) (lf 936856480001851440) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 18143619768329) (lf 107215270019136) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295844221082) (lf 1008905284121002036) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8523620439) (lf 8781713103371979554824) (lf 8523620439) (lf 8523620439)) (lf 138554573062336)) (node (node (lf 104464276209814) (lf 1008922877850550356) (lf 104464276209814) (lf 104464276209814)) (node (lf 35738356260913) (lf 16577003528) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504023753) (lf 882783596853854222) (lf 15504023753) (lf 15504023753)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 11342749833) (lf 8855193845887406506012) (lf 11342749833) (lf 11342749833)) (node (lf 1486246157188972610) (lf 114357195898912) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16175194349) (lf 936838887815544864) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 878304192388087836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 954857689606422558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 15972884590) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523833435) (lf 130854501072956) (lf 8523833435) (lf 8523833435))) (node (node (lf 1269787) (lf 954870335063883822) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767516) (lf 1144030865128407124) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1843409) (lf 76969035431948) (lf 1843409) (lf 1843409)) (lf 3326217)) (node (node (lf 10625756967207516225560) (lf 1080987068958376032) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 680003) (lf 846775145632071692) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 107761669537806) (lf 7449976939) (lf 7449976939)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 6198808653873847435288) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 806229005224329230) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639378441600868452) (lf 90169885884436) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13490266249) (lf 3375481) (lf 13490266249) (lf 13490266249)) (node (lf 3288719375) (lf 783712105122873372) (lf 3288719375) (lf 3288719375)) (node (lf 13758931085) (lf 1062947929356861476) (lf 13758931085) (lf 13758931085)) (node (lf 2007219) (lf 13959299104) (lf 2007219) (lf 2007219))) (node (node (lf 117108525703317) (lf 954870333990141982) (lf 117108525703317) (lf 117108525703317)) (node (lf 1368215) (lf 837764099965665320) (lf 1368215) (lf 1368215)) (node (lf 14430036119) (lf 1062924286098145288) (lf 14430036119) (lf 14430036119)) (lf 139105067180221)) (node (node (lf 33537051025429) (lf 900827140340645946) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401697964) (lf 9297996781644673400884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676963) (lf 7231970430594467725324) (lf 15906676963) (lf 15906676963)) (lf 3408153))) (node (node (node (lf 2483200005) (lf 3260753) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1135001674298916888) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 882803943187972116) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 8781541973183208931348) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 8412670146501176623132) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714439) (lf 936856486645727300) (lf 16040714439) (lf 16040714439)) (node (lf 8389566565) (lf 8781532974780047196196) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517438318590189256710) (lf 954870334661230632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 864786797510000686) (lf 12416622761) (lf 12416622761)) (node (lf 123159531028632) (lf 7305793433487435923464) (lf 123159531028632) (lf 123159531028632)) (lf 17114833089)) (node (node (lf 1302559) (lf 107215269593152) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 882780298319126536) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219110) (lf 8781713105571002810380) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3375461) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061861) (lf 7895918118056491204636) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027399365) (lf 12013748250) (lf 14027399365) (lf 14027399365)) (node (lf 8855513644349823500462) (lf 10335158298) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114358739894408) (lf 1026927927625547800) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466515) (lf 1080949680529866780) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966728) (lf 1062958371697426502) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974935) (lf 1062958370958917680) (lf 974935) (lf 974935))) (node (node (lf 10330320810210796666888) (lf 123158389948512) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126004372998078618) (lf 954865387127341114) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8523571287) (lf 666609713886167052) (lf 8523571287) (lf 8523571287)) (lf 3252619)) (node (node (lf 35736342749213) (lf 116561319755860) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737953509409) (lf 666609718650896396) (lf 35737953509409) (lf 35737953509409)) (node (lf 15503794345) (lf 7305649321597894688782) (lf 15503794345) (lf 15503794345)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 163834346455074) (lf 810742501396086812) (lf 163834346455074) (lf 163834346455074)) (node (lf 1925325) (lf 974880) (lf 1925325) (lf 1925325)) (node (lf 16175194321) (lf 107756703318048) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801122323) (lf 954870333855924252) (lf 46732801122323) (lf 46732801122323)) (node (lf 516153) (lf 1035922482899238942) (lf 516153) (lf 516153)) (node (lf 1531287650685304852) (lf 76974940848136) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17114833147) (lf 8781541999571487998020) (lf 17114833147) (lf 17114833147))) (node (node (lf 32437673615379) (lf 1035935128356700206) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115557187741) (lf 1144031964640034902) (lf 106115557187741) (lf 106115557187741)) (node (lf 106993846205060452603936802) (lf 936825693675978764) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3260685)) (node (node (lf 319523) (lf 1035953271707844708) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 891789700019830796) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 8707754993589701623822) (lf 7449960547) (lf 7449960547)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p36547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66c6b850699b02068472a50679266255c15e8950a0cb23e405b8956a0c70b6c1ad506185c204ba3d2c7b503e11e4e3d2810b115a1e4a824c3dd0591128e25684a2a07316c411c486d914a21b23f0c8050fc13ede27486b29127224c34a487b809a06b4078813090ef008411b47df8e9a2a323cac19b2071128e2518ef089ab21dc457883a8947412482a857720aa035c251408d915e1e52045c08d0002022a251cf1120aa12cc78986811b5e128c74c8fb709663c4c340847307ba40a43c0885510f61f7c30c82cd0b12096c26a85f2a0bf0c6c1f7505d8d123eda3cbc89d0f2d213e452884ea0b70924159435985b60d6282cc1f10f4a22b43d850578cfa1d3a3dbc8050f6d41562538f0aa05f0294817505387ba07d2828c293046d413e19e83eea09b0fec02584650829412e25384b31e1d412625a8dfca08f00ac24a504582a604aa821c69b0d4e1ca2820c70506b140fe20086b290070a7c1644801915e200a3e7c34507dd0dde1bb87cf115a200281ec2ef025d40ee7b28874a0730d341bb4783900a1e0a81bc67d0e6619823dac8830f6940d63ed82c8a0671f3c45687d8a063066c732502f81a640b603680e4a0570fec24f80510b621052814c1a7015d409e01880ac95ff2bd42168afea04b0b8411c502380620222810c12b071a04ba3d5c8830f55407e02580a08e471c7439186b2a03b01cc2278434a027404c056501b8a1a04aa80cc67d0ead405e23d8481202b0b7c16e802ea0273cd430d501184c2084a807c5c9089a10d2806c15303de028412d82cca0171d5c32b8752a01321543ef416d84f205b405050078072068c05550058486089a801c03901623cd430c500190aa21ea7ffc49f01790d5e02b841685ef0b6c1c082f905ee0d5c029822101e200ba7fec04b08ca105a7fdc6ef0db619143984ff985b204741a082f89fd30b6c7f44ff783fa3cca7fac5cb04b13fce33b862e906f20dc23b4ff1902e20ea7f7c03d1fdb02b42668feb8f0620144214fe987920d5a7f3c0ad0efa02243b8c89d0ee13f96341862e9fc702940518fb901c13ec61a180a091773ec445d4fe18f0e3f7e45788769fbb3e541744fd78146029404e80dc9fa73f5c7e986891f713f6e13b823286a30b4c0bc83509fb30b4c1a84fd78aee3f4a7eac09b01b922f645e88ba9fa7028c7e8c0a501c13f3e2a381cb03053f3607581829f973f0c0564817915e205a7e4c67f09bd3f1e3bc80aa9f8b060c79c87789f871e0c402881c8fcb22943f24fc1820a0ba23fbc8bd0fed3efe112828c8dd71b643754fbb879a0ac2705c5790b2d35861e08fba8fc738446b081991c151d963b287e305d13ef62cf86b283b30764174479f8f3e0ba27ddc24905613ee624484811f6f11a426f4f9d85a21af436c832f1f390aee1e7865704920aea7cbc3cf0cbd3e267cb8f888fd709047d747698ed21faa174c2d105d1212645a88489f6735f46bd843d1afd3e5e07c8f97014e028c7d94fb59f4e058a7d9c1a3032e35c23d1c2d9071e0cf436782f88ecf1b643d1876711521ba27d8c8bd113d3ebe19c8fa38db23e8a7d6cfa104d11f2e44687ca9f57202c451c8a511453ea60b28fa79f0a22a217ec2d905f93e9632b82b491230b6c4484fa384d21ba47d0c7cb111a229a7cfc2d9067a0be27cec6e905ce07667c988a083ab075418d81d89f3713843b3884b09fd3e663bd88af0f6520463b488109f13029c0518f891c193e5e05380a31b0238540ce8e548f4322943d04891877e0d5a437c88d10dd1e7e3cf81608ed71dac44886948f3b21343ce479f9f261e7a7cac8091f2722d43f147ed8ed61fb41834f9190161f2645287c890d322f4434488b911a222a7c7c6ff0d653e3636982fa9f1710f45e24f899ac63e1e0cc8e148b871b7c321841f0b853e163b387a29f070b6c370870b0d650ade36e8579056d3e0616c82f685f70b6417d4f7f82de02827bec869117a1f127bdc5fd0c35213645e884c856f107c2e042b5856a0c6415b4b39840609623ccc8830f310bd616c82f4966f29cc59b836916713de616d870506b93dde19a832f166d3dd616d83569ee71b343944f45860e3d144034f718966129c7024f6f90f2206644e88189e5f0144797443587fa10d20a3c2df028e3cc27b6c03b1ed702b41638f698ef622bc3ed4f67868e3cc27b2c8ad0f9d1d7e056877d0ebe20642054f6387e6164c2054f6187e6164c021840a8fab0944127865e8ec31d843ea4f5f8c1212527aec04307e6102c10c8f5b90361f0642a87c08fa322bc3e84f598552030a7abc7850f713d560618f379e6e1f42799c03b1e6602b27a9c6850c653d460218261087e3d3e03080889e9b180c150827e9e9722d4449481f915a207a7a4c6690c313d1e2fe86189e8b22f43f64f43805a00842e484349e831f3c45687789e7f019c0614f3d818611cc13f4f3b8ef21e1645687849e7322b43d24f37915e1e1a79ac87b10aa1e02799c2170efa1ef644e87bc90b31b0438a411b90b6216208ac115023600ba798c6e3049a0c92116c4c301a5087e10f822d005d3cbe24f84149e5b0ebc0f383e69e571b8432c8f2984aa174a5d0c32f066a2e82793c521028a14fa792c5790b313c8e05b81bc9e4302dc14b4ba78dba1b7c5d34f1f86520d8c1f042278af216fa10ec21d044e00ba373c6d90dcd292619483331491) (ReplayFast.packedGroup 6 0x45ce3c29167896a459a8b8c0670962459a8b7c0c11e773cec055516d8b7217ba8b5c2ab018945a61e4882ea2cf071c060516580b6021a8b1d14d0155458601e80aca2bf0564043515d897e3c7a8adc5a911053cf614f81fd1e7945662508289009e02f28abc6092159455601e9142a24312748905153a2623cfa8a8c4b5039603128a7c1290daa04aa8a6cfc30815452e306860b0d654526094812b228f1b547c0514581d606747e75143915e02b2866c60303fa43328a0c589081544fe1fd849d092944f630187f0a277096c044501b80aa406a892c49d224942de30484bf0cee42da855c4b5215544e60148236a24b16cc838413384c2449484c412d82660064096513784c244d68139075204544ce01891318ef61e1a897c54d0d6544b62908538a25716e42144fe784c23f9a894c3c7105d449e7a89125a0ea409a84dd0270ef21e1484d48af915e1de2891c7210d6522ce3c087790ec21e144594f41807607f40588f411e9944862d48ffea23f22b43c39073015d44763ac8fc6a23716a42318882a233113420a51178b7244562568428a227015c2d98418a2231d5c3aa86ff0e71443e1e5870b0e713ef62d38fbca21b166442e87f2a13712dc84d510b88f244262438632860f21bc183510780aa16a488151059e8209fa881c50d083144062318414a1a312dc86850ff8f5611da87ec6090cee18ca87dc5050a161aca87cc81d0f0602aa87bc04b0a1a438287ac051093e11342d88414a1e7013409850f18f0a0302877c787018143b6387861ca1d7031c79b827ea1d31b4428950e783fa09fa872c5c90861438e38486b2a1c3119420950df80e600ba86ec5250865436e14f90d90f0e030a86cc7d10bfa0a7c3f8801304fd435e2fe87f0a08342bc2054f55853e3d5482050d58f3621d2869c27f0fae20da868c05b1eb142c610290b0a19f215443550cd855609fa865c4c100f2432614c80d2a18f080c01745b58a121aca2d2c5a50b6a1aca0e6c1cd0fe943164088694a18716e42f450c1910a193285fc349050542f6078818ca17717f43cd50b9897e42de2e4865ea16b016c06050b3897e10ca858c5a30b8a161a853c05b2155426e02d82ab018541b602d80c2a0bb130403c80d2a08317f414f8280a06f09dc050500f8e160f2c1ac500585523cfa7e2c1cb1f9e00240604f878bee0aa43274f2788ae10d278fc5c9086922d600580c69167030c005827e915f1e14456c29f1e7d22662a38898914b214438a489d853e030a3afc03d0ebd226e3728f26913300e47e24897894a426a44ac3f3214d224e261906c911b15dc82e487f8c2240da0b6c04702d9218e36e900490c306747c342278dba089a2e0c6dd0b8116fe36e85be88130fcc204440d87e61032207c3f3081d102e1f9840a8dd31b64374451b8dbe146a398c6db0e6110ae1fa842a884b0fd4212442987ea10a2173c2d105cd0bae16882ea884f0fd4213485b87563c7a417c2db2081204e25f900e8fff204c3ff47cd90261f32402c8a5105d1e4645287908ec720143b147d7900a1f5a3e1c8050f851e3e402878e8fe322bc3f84015915e00523ddc8af0f75212e42d884a905b216c41647af90b61eba42ec88d10c520ae446882a90ab22d444940ed916a03b2428c8b51165211645a88608ff322d43fc457f90aa15fa09fc89d027d1d7644e875c9047227441144e7915a139a3cdc8ad0f351d664568758906b22b443f4833915a214234ac89b0d2920c644c8694905f225434a47f3912e1a522bfc85d0afd139e42284e688ef20cc23b47f1906211da3f7c83508ed1e6e4178476860f1fcc18347918fe20c1a3adc7ef060d04fe3cd813e81db1e4407640158eb600523b1c76300291d763ae80148eb31d6400a4f3f89623cfa7ffc04b08293ff61fd8ffc9ff7028c7ff4f7787763fea1abc3fb06ad3d0e19c8f76831f029c0c7418b814e062a0c8c0a70321064e053819288730ff421c443187fa10c2116c0a50459034e05280d294930cd4524435f85b60d7a1aec2db06b91ce63708738831b029c0c644f387fe13ca05ec0a30179104e1fd841281ef0b7c07b42f985b20be2794c6e31e51174e37185d2886f0ff421b443387fa10ca2c3c4010b0d10461fd841088330fec20c441787f6105a20ac3fb0829082616e82089e5f12fc7a145218dca14825d3c6d9174d220e1fd8f2e90a7220c4294fc5833a03ac7e280b0a15f205c3b750ad897e1252855c1cb0181221642a8884a15316842d686b2841b0834084477b915e1dea853c03d0b261d7a3bdc77b0159429603780710649428e2fb864ea1433df4132509f9ede186284ec43d007a42742674777900a1dda84ec83b20e602aa84dc441099d42660309022a12f11a429e509584ee08da7a5c3070d2a3d2c3f7423d84ea0c9211ac23d003608d282ac4ad20a9424e3658728a1230cf41a28128a11f073c192508d801e061a845c00b0109412e256904aa11309e419247ad8ec21eb2843c29905891fd618388130fe91e9e45787a6a10b3a7c0cd8e68a1070d0c1f750819182228c373507f8a0e143c3594f678a7e17cc7b385e8a0fb17cc2f885810ba541ee12d82c4a0f30fec24b8412a0ef368c74581991cc141d63b79073915e1dea838c3fb00ae1052837cdc7033e373a836c737055e1982835c34520be05d21adc2db07920d6a834d069034e)) (q (ReplayFast.packedGroup 6 0xa2487e41878bfa0d3423b87ef0f561d840c3800f24ed3d760218f6310361d84800859303fa17f47ae92770c3a0b841a4870f07494bae1ee82cca1c3011424f90e0a5d3069c05852e78cda17f426892e589aa1862971c03708861022970d187044d4b7e0308428a5bb1a6c28952db8b5618c296cc5770a7d140e356869b0a06125c28945038d5a1a6c2c084150a2513f6226907083ef0cc40fb43018a061a3427e41678d82140a0afc1670602057a8bbc07b22ed4b5e24f8412a5ab026c1a38174869f0d3c7a552d38a7e14d40a28f670be60c2c04d81749f3307e47cc90068833014420c522da45a021a968c46b259f05bc29f52cd913614d2965c061087e021a964c265258f3e8437452c5816e0a4a931c2eb1f26498a961c4e109fd498e4509262a15b0ff485652c1833249c295fc079098210ca872c4bf21c9200e8048802a08f411c0c852bd8886133295dc4a90cd6133a95cc57324c92d4e1d591e296a312c493d4a8389561332091c6bb0dd104660918119005d16962d28057083129fe5a88b5314fe0d8c5414b5396a20d941b48b529e4f016c878808896db172432f82b116cb01e47934b5195022d441b78b5c96b74ae45b68b5b06c62d9295cd2b916ba0dac5a952b986ce0dc45a852b7806e410495a52a5824a4a9295ac443006e021a959c4ab01854ac633e85f2a1e70b6416f90f2a55f00dc01a8c8a9f8b3ce43c284b51f8920fe3d5883ea55b41cc41d84cea48f19e49235163807a458a955c149005d4aa624784850cfa171432f52a78f561dfc05852a58daa0bea951c6ef24be1c5442888bea4db0eb415e824124d94a8625580c4a53f019c25880c6a53b0104204529b951a2a2c30b8a909fe7123c23e8ff2a39b1af48e652999146222294bc7f711614a56237853ca52700f47e58408a5231294267528f8dc61b8432d528d806a4a2e02d8088a513014c094475f87e61d7a90bc2c90946402490b51519f9e4542216c521085a14fa7e4c4bb1f914a1e2fb84a90f354a1633684d0a50719a430d5281894e1fc293fc067085149f60cc80aea4f7019c21352799fd6134293bc5fd050549d60308426a4e73fc42045271807a02aa936c33124d91fce3e587f2a4df090c13346398d721b9a318c63108fe18e2936c2691f220f9a0b2c13703ca0592381c7010e061252935c0cf03b549a61dd8730a4cf0a841405265887a1332931c6bd0dd1498637c8fd8a4bf1bbc398525d8d820ccc1b88fc08ecf1aec3b38160a4b70ec41f15259875e0f8a92bc4971ffd49561cd8ff886b706241ad5253875e494619a86e9249f3eac1f1524d88e620f4267524b8cda225a924c4ab099e489406152478c1218d2922c6852487126426f51f78396151c8fb80c0866f1df483988191ec60cdc2055241807602b291fd219112d48f61e88738a30f07fc122827e866f01843b78821010e02242148337230d48ee86788628fcf1f2c3f35239a38242f291bc48f0c6548d62c485b904b617aa919c6e91f560f828afc03322bd16d628885b4a46306b485e522f8ae61332916d21d099943c6878876ca17f1f4483985fd0fe202b42a08005217e0642915c7d120e617f43f880af015a05f40028282a23b07f488e52298b5243f2812d025021d489e8788838a44b1e3c42152238f3620e2910c0eb21dd487e90d87c38f8621f290ec777108503b6076875aa43707f410b5219904620f290bc841099d48567f580aca42700e40565211858e0314907c7850fb1481625b92052199480e25a9202a41b0a7c3c28f651eb2482e00591d2a413173419252078fa23d32902c7610f1a480e0e380c4a403007c05051ff861e0c2c0ed51fd89623d528fdc87910fa1dc43de87e1042e0b3400581e9010947e63048660a3ef1e3c41b51d98da64762860d0c10fdd47d6205881b103a1f043bb821723e7002c044519b8532466a831c70520c547c62c48882a1ab17dc86a91b09eb73d6c10b513d895e44f28f7c777011147b60048084a3d7160435951e984c228c28f3c04d093e460a8f2c5fd21aa18628f1c7f5115547860218593081d477e03384b10181477628f8432a08b00dc204808709ea41128edc31f03b547661178f80a243119c890518388c6460a8dbc50d236d475e15480c4a3ab0a7c8e9c5fd04fd45a60c891690319474613b8238a35f01cc8d751cf801e09fa7acc4b71eb1473619786e8a3970aac79f51c9863e0aca8e3c1fd0029471622b915ca38719942f951c1879206427e7c7870f4e3f3a8dfc8510e2546f615590eaa37719348dcc8850f1946de2258412a1df0fd403381c1002a43ba8dac02f236709442c28208a363164c7a451af88b645727a4c5f71e9142261389088a35b05cc0b58324a3571c3c2fe861ca3530d0417c51a7880a26e28d2c02901ce08e41708108a34703ac8c951a1855a0abc192519f8a2a10928cec0f10321466e0df80d2a333104c20a85a121f5465e111802ea32b096c2f947ff8ffe1a528c9c1c30a8e060a8c8c5710a7d08361068758a07b05c481e518f855e40ba8c6c60304fd462e03a80770649423e0e8908e8a9706440e8882e8a9315242a5918989fe20c64258830a30f090c8508862a30b015424e91838a1a104a8c0c05b22cd45fe0b88169064945f679b80c4a2af0ff48ab517ba2ce07cc8bcc7b50f153dfe0238f7ea2ef01f419251758ef2) (q (ReplayFast.packedGroup 6 0x3d32a05c66d094e50746c285f70542502c8d8541d8b26129ca0dc57325cd505e7ef91b0a81310ec26080d500f210d42e685b925fa0fcca0b8d9d1b36361c6bb8667095217dc0248277014215cc0b984d1108220e444293ef0c9a50246b554178876130406a8079086a16e497e94171b0636fc9a9c4a90cd6180c9a9541989524d4e1509352a82f10ec2608079086a16e497e80d51b0217f433684a725ee21044428dbd282b0a84326540985325022a09c4d525ed50460d69364a5cb4b9497b540f85921934a06c8350fb1502e326883510e94d4e326935325ed5026847902ea80f029403680492029500e74f8e6923463902430c861280650160d18e54a807218470651978462465a89cc019227144ee02c913b10ed4f260de93c903755006763918d1e314ffe37186e500f210e29fece8b035238529fdc4a9094a35329fcd215099d4fde25484a51d394fd63718438a31b07f48c653f3837e15b29f8c4af24e9152e078854b21793fc67f8922ea7df129c9f6c5470f354fae17082f11c8205648af93e9801204229f3c4a9094a3c4a9f2c547038606129f1c2df05b606429f0c68508da17ca9efc43d099d4f7621e9290a7b71a0c31953d98aee137a7a9c4991ea54f5639293d4a7af03c40d7805305e204c29eac6850c614f4e2a7912ea5ef15cc97b53d18ae6129c93c47d78fae210a9e7d27901554f3600e802d04654f2e1768234a79303c40c953c7890600ba9e2c6d31f014f0e372814d06494f061cf8189074d4efe37185eaa6a720d441c52fba5f6102a9a6c2f104693d6e0218f5aa23b00ec88e51f7896a47da910c4b1244146662319198a1df12c487752e985864d4a8bec2ab22f93c9e25a8f26a56f110c95b476786761d9a929c6b724a547f603391fc9f0f19a47c35011806a404293dc4b124f549ae35c86e88aff00c497444e7879a49aa1fcc3f90afd0fde1fb84e68b8709142e1534b865e4d3293fc4b124fd0bae35e82eaa30701548c15261876e49828dbc055236d427e84f840a9f3f0e347cf52d7871e4d2a952c05125ad106624f8418a4ab0d0495250b18d9e4952307c60f21614ef67f884cea777180c9db4ff19fe2102a902c2ab24094ee623785f2a76f0b4c16a8282a76b0f249d9c14303b54ec61e082b8a75f20ec91753ada42a4aea9d5c6690c994bfe3ae87889f2f3e5c32d52578f321dfc803476380a64bfa16bc4ab07e60b5c16a805b088600dc267876310853fee0288ffa9fff113c7ff446188c2495a9d4c49f2099404616a82d120214e9e03092b4a74b129422092dea747182432f516b89561e148b553a1a35a02829cfd21509a11dee01e877aa73b12e4219539ba45e20fe41f91a2a733228c3fd53979eb2002c7a65395887a3d829c9c8390f0a20ec3e8829f241622729c8c7bd0fa54e3e25990c0a71b045c017538b80f24712917c4a7245d4e262a193878ed622c438a503f87fe40fa8d1c19723454e16231902aa7071624973538180c2457a9bfc45d11054df6042800b042d4dee2548667099d3d8e22f85b11ec54de62918432a2070154881537780a24dd624e845f0b5210529b9c49d08964dc62d48410a2271274889536f8096113c209536d902a207440c87850eee20f40618089057e133a7adcf5b08154dae130805b006a45ea9b4c7d123a549ee21f927aa3df013405e517b81123cf63b687850ede1f4479e5129a3de2072331c1c722f519761c39128890f198c243865ca6cf128405e536581e2062a863c3fd00fa431a83bc6c705d141a68349076a6c71b5409291a8a6c31ae49afc3390dd14d7619d8122a6b70ce437553599016228c3755357866a1baa9aac6f50e294d4e19892338d7a48ca9a8c6b70dd14d3e36182e8a69b1af4173534b867a4d263678f80911f204444741b5823a06d26e4cdd5069a37229a3c14303a54d1637a8fd8a6870f1c1af5341917a1cc2846cf651e720a0413e847521194cfe3748715267b2144450517d896e45f4866530d896e4c327e1c03d015a3f0c8f052518d6e494299dc33f0da608ac17d5339a5223fac057447188a645720c1c4710305019603180650f214cde13b80dca66b07f4109447188e203027cfc6d5024e3e7a999c7250c694cc63b88084a65f0b347b480aea41f031490782c8a65b0b1c19882c8a65713a4290532983fa3d32993c26105994c9603c802ea63f4344154931ea14f12d48535323853e4c8644e931fa41e0b1a98ec04f050a02f2933c60324cd4c6e2b984d2a6330d1c13d530380c211049815317863e09ea981d303112d4c56839883b25e90bd61a082f48ecb00d413084d31076210441e87bb20121dc416692eb0112022c1ef83d90016017402f81590426085c3ad86c70ec94be603c884125f2221423a864aa61b4c34061531382a607e2988c48d005d4c3e91184caa1e343c40434877802e21da986c78d110a193a985c64d26131f5c443530789721154982c07308694c0e90e8088a6030cfc17a52ff85e208ca97ec07922b94bee2c48234a5f313044208839110a20cc2b58567037e14540698439053216e432852f7894e134297ac4a7099d48de23e9236a5e7012c20b42eb865e0baa978c24325df15e42e04f27838e3c9a976c4c300f2173c21a50718952199c2685047814e153c1aa90469ec7125c83847ef8952133a3d5c5f70c02443223bc5ab0942) (ReplayFast.packedGroup 6 0x162c2c785890bfa186c1f987f1100a210c3db8839103e210444288170fa21e9c13b806d021e11bc7bf85ef0b7250542128d671836305c2b0929d0ae61fea402c06d045a19b45fd84a527be20ec7ef8f470b1206fc13b8049021e20146c48be120a1201613b806d08de3dfc252866d27be210c3db8839103e210441d8bdf17ba15cc4024be184ee0124036846f0142054c252866d27be20ec7ef85fd0c361c3c7a38589037e130c42187b71072207c4208d89047208dc16c838b26a635f40f98be3032e2f826c4c277009201b423780a102a6129433693df10763f7c2fe861b0e1e06fc26188430f6e20e440f87d1108207ec16e820324ee4d4c8d682d307862f8c6bec57120312f8e40281f3032e2f8a5fdc66d04e6043c5fd92091b112ffe1578bfd88de4e825fdc20b04e635f45ff8bfb00fe043c5fe8db3257621046b7d009095215cc7be4bfd84e635f433692f70bfa09cc1f98839098609dc5fe846f26a64fbc6b752f98386505a402c885102e1f443d38fdf07e617f47a387f10c3620141508f4d108f193c005855f084d2016379858b0b1e1fec2048001084e10a427290cf25c11fee37984e310aa20143b5886b0ff6211c97084ff0852002c8e99277053a468c7ec81a520a509ce06a8272a49b17f48734273898201b408782731b3646bc22d8dbf086a12a433592bb0b722fae4208baf910a5052139c273021e2fac6c38f61235e2eba904cf610086164c40c924d213d2fbe2fb909e97d71304036845b086a16e48d7827300fe043c5d78f6117de2fac3f98d9084e703541394b1588b605b4904843484e709cc6cd91af1b3a043c1f985f7095235dc333931b10724fb46b5857307fa501c02484c100da116c13b8433086a02842dc85cd02e614a497c908f162a158c943521f878e0aca139d21f1b061304036810f08b210cc21a85150b72129c2b9922f108220e44428833284a35cc1398dbf0cd65056301941484e713040368459086a1744219851f07fa501c0248c03014209cc798908f282550e60df90caa82f066c8295413855e417290fc66d021e487c42092f4a43f19b480083fd280e012422c84c100da10d421985fd0c361c3c13b85cd014214a4668d1ad179f2f3c82e83c307a21d4a5e7c3cf07821d4a087c10f243e4ffc5e3cbc7179e10fc6684bc7888610f45e353ff89824ffa90fc10f19d61b94371843b00da10dc21e80d518013f3690f8f469f67164c6bad0010bfa2fb47a34c19832e3f325f6c7610f82486c15f90e697b319b497b4baf903220f45d78d9d1aee199c97b4baf903220f440d90010cda4bdc6c291b11ae9043e0878ce708760294221843d17da2f645dd8bb7175e2f1433692fd07fa01e45ed9015009e4bdc5dc941710752fb65f680d517f92fb603680a507fa501c80a804518262fcc5f38bed0cda4bf42c98c1928263d22087c10f1f6650e4a2247c38bfa486c3e1861ca6fb1f043b8937ca8970a1417881b3074951260078110830f3bcc82a8186a88f06b4027914f251204ac1778507211e1acc2a79230a88b3c2c21f8d4ea887423c2e59432a883080c847543981aa50e2a1fc2af287b0ab48d6503b8bfa40eaa1dd1ad0a7d43561f990d4a8733ecc6da543784e2172c2f854358b1e4e1aa19d08f019e2ce2a16c4c3285950c617183788ec70a143b1423d84de08f2a17c0f3032540ee81d940aa85b035413b93529f6710f4221810f1f663522937c5fd27d93df633682a10fe64b9c163932d25e23df49374fb381aa3ecaa14c0430b2646c43e182169f6710f4221810f0876100c1f98fb31b62365433692f7107250a46b7942b8bfa4fbaa14cd950cda4bdc4209009107615cca14535380da01249a980a0a8533f7c2538d950cda2ffc5fd806d07e617f497387f12816163c2c585430a8a362442a804904ee21ac05094291b66130c9a9542985421fcc97882c6a6a709dc0368c03055a463e2e58b38980705cc8d6908f231d043e9a98c03021e039281dd03b21cd043e0878f168f2705648d1819701d61e4aa13c19b069a499c3d693e4a84b070c2a38568a81f034c14c940ea847151c87f91a2a83f3f7c3ed410f821e3b8a0c3c19b030d043ea0f843b25fa130403c84350b9a043a5e4c3dd03360d34164908d0fb1043e2dc8bc9021e17dc33483f309660a8486083a38a8e39a2087ce9f096617dc33485b92842034c14c82b30c9a0f041e38881110e3f7c04687e12362504401b86190c360b2416384050e1e0f740418ef30362062c1d183a101ce0a14170810f1c3950862dc908f284212cc2fb86690542193444087d128015086259804f04ea2f362fb86690542193444088871fbe1f443f086191e9a0b242c481fb07ba08e41768ef297932f245e687f2a83f10ec97e8f18a83303c40d6812aa79703c40d79288980f0a149e54c03a6a610ec06a8db725fa130406a8db91b2e300c603940980fe01e421a85b90fe70a842fb866907e612cc860864d0a86151444088871fbe1f443f091b10c323d3499682c70b1e162c0ff87f304cd4d4ea049352a817164c30c5353888634d422184c1087601e421a85b925fa502c68f93531aad502e97e84c100f210d42dc8d550bee19b4a0c8d1ca81310ec26080d500f210d42dc92fd2812502c6ce8d9b1aee199c2fb859325c9507642092f6a817502c6df81fd095219ac30182a12616)))) (q (q (ReplayFast.packedGroup 6 0x4024442877119ae055e254815699af19b401b85fd213e20ec40b92e30b1e162c66b8fdf1ef60fcc94084e30de633cc67b918899af20ec40b92e30cda3f7c7bd883d0ee21f4401b85fd213e162c2c7815922be13dc045800b00ba098c8e992771e9a0b4c37a8cf710aa04fa669cdb30f8a48bc31d938b0cda20ec7ef8f7b0bfa00dc40b840b0b164b8c36283f320aa43143f886f309c6219c6698cd723114316336883b1fbe3dec01b88170816162c97186c5107a1dc43e8815922be13dc4338cd30116002c02e8cd704c6474c93b813f0dea2152792c3dd20920694a1c81f090cf12944334db38f8a3c949178db320a319ac78e4db39b6621048048f1d1b223bd26d9c0371076205c2058589107a1dc4142913b1b6620f43b88841110a056478e93a7095219ac78884c108ae50542dc84349ce33d34738503785422f227bec25b04713c963e2922f006e082c31d8839103e20f43b8883b102e102c97186c51b364e2c7884db39076205c97180370816162427a8bb11c8d36c61a6819b1551366e252806125be022412e8bf09063181c41844e589ca433a3e2c7c51a3936565ac8f9d170d361e33692f48f8b1f146a98c011a5520c62b994250f9b138441892c28f8b354c3e6922f094e20e440f88411076082c3e24bb38bee186a3e2c66d1aaa2f545e887c48f9b354c33687cd099e12949c58d488f9b354c25387cd000a010441d87d11fbe19b41f985fd24ee186c3f883490e1e1504688944b1a7a0d346bb8d148f9b20ec40b840b0b1610243628fdf0cda0fcc2fe87f10c36138c37987cd01f22f545e891889763013c1428d868f9b4e2c41d83f30bfa1fc440b84090cda3f7c30d86f309c6102c2c586c50f9a2ec45d991888f9b20ec1f985fd0fe2205c204866d1fbe186c37984e30816162c3628839103e2104804808d0c76082c6ca8d3d20924bac0d2829b1a922f545e8869510aa1f3443582670b7e056c19593e90851365641d83f30bfa1fc440b84090cda3f7c30d86f309c6102c2c586c506c22f545e893869b230f746c4c2a10591361e0d982f1026200a411d4d7d81f61d626bbc1ad233935be0aa80e4982b4d84604c86f114d3006336920896cb17dc15092670f36186c164932d0c9e1bd41b384e3218a496a3adc4c116c9055e2fb881725c61f447ef866d07e60a849dd91d3050250543f8861b265a0b248c3800b0dea0eac36e84e3256a21540ab875a90cf018460047c58f8a35ba396c58b0b1e00dc33683f324961294981883b10723f7c40b87f1103e186c97184e30de648ec96f42a7806e4aec41d881708161024362883d0ee220e440f8841110a19ac25493a725be49d42dd85bd0b3205740ab84e110be219c3fa87ab0ed60a9c396864e980300dc44b9303107620e441e825d102e207c3b8840908164b7c93a915f0d8a089c961884b10e12fc6792822710d2217a0aac15517e203546044bf181aa2fc25fac285046d2fc60aa810f182a2fc45fa47c5902e3d841f982a10f892fc69ff8c01094a19b49ef883b102e3d845f88fdf0dc63d1c2c48d7384ee35ae23785ee82ab03540aa8db49ad3012423790369acf0c6c8e44d659eca474a6afc3711f392fbe2c98bee9abb07ec8e94c1b81e600ba60cc0430b26427a609cfa104cd2bd616c82dd0471055606a81548ac312a42528f1482ab043c2b08d8302aa2064139c83d245d05562b08d9b02aa363c021810f081616241398c191b36360c609806d045a0a6415682af052248bc420900908de46b457a8a3b03c60b14164825b238509ce2b0810f02aa363c1398d9b183336fc95d8c1790762fee3e8932884e7043c2b081551b1e010c20484f5081616241398db11b0612942b9922f107620e43d3846f17f609c42e585ee97f711bc419881f1826360c5fd82790136423c6b994251807145429d4bfb88de130c6098d8300da2f746b291a31ae6300c2f7853b0b72467a5f9c6652771055613b85611b36043c0aa8dbf25762104442883b102e19ac1398db1094a01b42378bdd1aca01042058be78b122f8e2f788478b7250520aac0490ac2304c0368155055a0abc13b8bfc82ab130c2b08d8304e636c4609806d021e08b40df8277231e055423a922f10761e9c2378bdd26a6359460c8d7282ab09dc02484a5182601b41f9922f10724fb46b981d117f904fe14d829d0eb503a6074806902aa146409f4561821e15846bb88471b0e2f862c980431fe12f762378f7e908f09cc2b08d95094a35dc0878bdd0cce3674423922e97bb158413b806d08de3dfc6af804104e63654252810f07e64f7c41d88411072205c442881f081616244238bdd1b39211e41c827708de2fcc1f984c326a649bc6b54561821e2fec2b08291108d2f7e0d78190908f129433693df1076205c7b083f300fe210441c881f0f8a0a846c8846f0cfa2dc22b0c56104ee2fec252866d00da043c1f9846f1efe35749ef80411076210441c8817110a207c2058589108e36145eec5ef0bee16e4212864b0abe4a1a423c27708de2f9c2619353285635a22b0cbfb021e2f742b047c5910a40243e88fdf0bfa474c3e288470fe11f162fe8f4723a60b1c996800b03fe099c21487c510d24b825eec299094a19b49ef8839103e20ec3e88fdf04ee11bc7a391d30b12002c89585ee900b08e43fdc5891e8d15863368bfb094a4f7c41d8fdf1e8e) (ReplayFast.packedGroup 6 0x4a4c3bc877d20e6207c3b888191076102c36288711b3622569178e9a90e348bc68f48678a5610e23d5c05d007a21c45d88ee908b222549c588670cca199c7448eb304ee1eac7f8486780ba2ec477488951d6201744388bb1007a4e2c0368d6902de219c7448e0f09524ab49094bb180ba00f45f7805d176232843358ea919a7129c3b94ca180ba1dee97a877b10752ec69c5887180da01744388ee9176222546508e811dc23ab433384a9099e20ec8398d69200e05bc7114ca188de225401e80ad0ebe41cc2c4883b252219943338eb3180f09dc2f94bb1807a2ec44338e809763129444a875f1fde16245d885731ce521c602e803d10e22fbe3368bcda62a02b25d8c46f147709dc958487180ba00f44388a3b275a3c5251dc8710ac228ec02e4b658a2a14d251dc03d08de02b49498fef0efa41cc27a8571103220ec20592bb2522162467c8665232205bc969487180ba00f443884a500ba00f423780ad25263fbc3be84f50ae22064205867d0b1214fc0b7816b10f74b542f948719d36219e0569073275d1f160db8a848f5716242f947738ae63fba3b2d21525211d8e2a3938e8ebb12cc9f6472f8cae19642f5472d8bee43022ffc5f70c99132e12d916c86a74e2c6a542d58542180c0fe90d2830f17fc3d541558c9e154c265410f8b26363202fc3c105650176087815500ba35bc771805f1d3d0576077802e82af066c0ab405f9a9e3c5c0c3805f1d8d03ee9c58ec080bf0d4c6a78f17006e0fcc0ae8ef307ba03ec3b787750eda205c804881f0816163c2c58ce519d21a5416a8061095a49d402f84288d2b19a46c440fb9a9e3c5c1a9815d1de600dc34a815301f617f4026803707e633ac6738e6901e206b4095928909ea0bbc20488150e5e3c2c030808904b61cb2397c0f1009a02941fe8079218e00bc10294468e5b207c6738ceb1e164154214879b0b72150485e908f00ee50ca34ac3dd010e002c030872d05ab1a5478540fb9de60fcca13869501f5057601b815d05aa206c00580610ec23c2c7a68695a7163c621a9cd4f1e2e0d4c77983dd006e1a543b787750eda1dcc40b9009103e1ed4204840b19ce390427a858902b206940fc81f10ae2156c2ac92751e16115c792866525a51a5672083dd1e2e05640d2915f19d6339c34a805900c239a478584c12716115c78c84350bee19a425985b90b9a5084a07472d8cd23d348198d8886a7061c76380370e5a39a4397876f102e102c2c481b1263a11f49f18ceb0eba09bc13a908f031a063c079835306491cbe0d8931d08f20a14027872e8ebb06c498e847d27c60a140279139180e08dca20818c8e5f39040ac915f01160164030825b1e164e2c22b8f19086610d451d84b30a3e16e45e681748e5b05dc396876f0f4e500a396c28502ee00dc720940302b2065c3d4808b0f2e206412d93eb25f5055e97c87b30f4e055a34ac1c320b2468a16ac03702ba42bc044808704b6054c0d982f10ec600a494441f78bee12bc3cd4187806e3d842c98261103a3d6c3bb91f282bb102c204858909ea2ec207dc547030d017e28b87d10bfa435c9708545219d01760aa810f1ade129c07d82d502ba34d401b805d00be3a24739866717dd017e917883b102e3d84758405d81f63a1407d82d502ba013c69a803707e60294917883b108220e441e8843102e22143b887b725c6102c27a85891dd6017402f8e27176203c40d6887b208a43cc1778061250e1504918819103a20d64350908f218e3b7202fc5f727da397a02ec5f70cce00dc205858b0b1e4b8c1f9815909ee1d748af8ca71956022c03c84c108ae017402f8573086a4a1c2dc85450c961a54397856303ee1fd20aec72d01f60b549c58e85094e18ec3b2922f1076205c7b0815d1d591d9631d820b245e129c76e815d806e20ec40b840b107a1dc441c881f00c24b7c9d3808910c6090c0ae90a08ebb05649d38edc8e5b03ec69a42d581f63ba2109c19b02af0d349f240fb8426361c3e28157042603ec41d88411072402444284a7271600dc40b840b0b16163c971866d07e61f447ef8c7b18fe2d9475340fb8cda4bd441d884110723f7c3e888172012221407d93f71d4e3a6401b840b0b16163c971881f05a903ee31d8e99006e20ec40b840b25c620f43b88839103e19b4252930324ea4b7c9d382630dbe04e443188711f0a03ec0b042d58cda0fcc93a86df27762d9207dc0fb00c200dc41d8817081620f41f985fd0eba0b5439642139d4a055e3e28cd3042630043b2807902ae4aec8e28ece82af00dc41d88170816162c97186c5107a1dc44208885201230049c581571d9d1d963e28cd3042630043b2924b1d851d963e28cd3042600dc41d88170816162c97186c5107a1dc442088852012055c6008ec30cda219a153c67d0bd5084e91780371076210441c883d102e4024419877125c60a9c03c8ecd04c2022c044815302b2002c00487650cd632843d387bb0fa213d403c821305c204b443d8195232647147384ca1a38a392a3b2c7bb04c2404416681e303de129c3b286db0dbe15b2153c83d0ee20a9c7a88f10993b47cc10942a7806e20ec40b840b25c61b1441e87711072207c64e8ca11d8a0a9c6cd50c585c6084a6d9d3a7011609847624cd79b363b12669c7c51b66334c66b509f8cda4baa66bd22f0cda00dc2fe909f0b16163c41d8841107a)) (q (ReplayFast.packedGroup 6 0x17602e80fb117702a4072486580a640f23f9c4ad27d91dae14c8d5c8b3312b496f442d8af21b142cc8f9b10c903ee19b80fb085a3a849c58ea318ee31cc22c84c1281110b607d8459098201b421a85b900fe0cdc02e803d271610b405687810fe61daa44cd08f20b91fce07d84c108b201b402e8337085a1fcc01e80ad0f0222148008435271616e478c85f70cd212cc7a4864d15ea432a3f9c03d015a1e0422c84c100da10d49c585b900fe35a43b5cfb31d96324464a87f283ef0664953835281f70cdc02e803d085a03ec74b81f7015a3a8c257866908de1e0480088851e9246c42c48e7704ee2f8a0fbc0fb066e0174036842d18f231d40fb943f045a00f4056878102de384c2378c7918ea06fc44c8e53285a3ecc73b41f781f60cdc02e806d1ad239dc92080fb066e0174216806d1ad239dc2c9803d1aea1e0207dc05d085a0cdc01e80ad0f021de480080fb03ee1dac45d805d007a0cdc21680ad0f021de407d81f70ed605bc237900100da012413b8bcd0b1232125e6c153015a1df43cb80a90bde2f3472081a323492f360528c450ba63ca41018bcc988b1004102802e8ed73ce404d8be70ed601b404d822d055a0abc0b7846f0cfa17c437191ad05be0b6c62394072346122c0c98c5c97cf11bc2b041f780ba01b419b8d6903ee00f40568781200222ee6388f491aea3b2a0fbc06d1ad200f405687810ec240243bc822d05320abc0fb876b9aea3b1a37ec5210a7507de23783f30b26163c2c585611d82324464a825b117612b42fe828123a60b1409a879b0dfa07fc1ef83d90a863d2a07dc05d007a10b4056878120020cdc5f380fb190a017419b842d17ce03ec825803d015a1dfc3da81bf02a605bc3c090010ef20fcc2c9858f0b162bd47658ec11922325470e85f703ee18040d192830a861dac0f888b107ba1c5257ac58902de11bc02e807f066e09dc2f785b915ea068c6224af58b1211bc13b85ef0b7201b402e803d015a1dfc3da81bf02a605bc3be87970ef23ce403f8337014a07c41ee8ef32806074457a8c459c8a311462487f281f700f4056877f0f6a05bc3be881901f6103c27a8cd103463902668c1bf08de19f4a1b8ceb02d6054c0f981f10ae20f5429a87550a421cdc35891ac81f711bc2c48a3b01f52f9e02e803d085a02b43c0900100da0cdc6b48be7194331c4642cf491e3131c62c98ec697cf01b46b4805d007a10b419b80fb17cd2fbe16c812e97cf02b43c08d7500da35a476340fb88de00f4056877900da0fcc2c98c9301f6325c2568be71c3a2f740b68271211e49bc72c4be78b2611bc01e80ad0ef23ce48d18e590ac207440e788ba979b4f1c8174af58b12012413b8af504ee01240a9846f0b1217bc8d286e3235a080c11c8237005e0b841cb88fd080a044a45dcc93192e4222300c6010a8a1e6a216c3371e2d0d4e0cc9192866f017401e83f3066e10ec221843d06a610b46988d3700f2130421a938b0b7234e444ac4a70f5717dc33380ad0f021de48398885250e20ec325855309a110b602e833708760d4c44a842d07e63ba48b0907310761e044428779094e130403684350b7222ec74486670f5522ee02e8353112a3ba48b09073107615cc8388eea912b4e2c216c337087a3b741a9c337087a110c216866b0cda22541a98d56912b225419b843b085a19ac33688bb1e392ebe36585b6917713040368f1e912b0cdc21e842d0cda3c42438c8bb0e611eae2fb9287112a41c22ffc5b90beb1eac056442d80ba02a421680e489ef12a42ff442d80ba00f427b80ad20e620ec3be88190f0222148008779066e10ec1f9806d0bea130421984350b7221c43bd84a709a22ebc2b885cd2716147428f93ff1cfa32142c991e10c3e13d4216870f19a12ebe2fb9287112b154c32548718bea0ff4a03833708761304036843508664ffc02e803d09ee02b43c090010b9a35a429491ad1ef61c3c5e745f580ba00f427b80ad0f020cdc21e85f510e23ecc73a48718ef601722fac05d007a13dc056907310761e0444290010ef20cdc21e843b07e609dc3bd84a709a217d474e85f7250e3d242a9858922da192a2facc6f18e201b46b4942d0cfa3944a1b93ef0bea46b23bdc03d27a202b22fac5f5112515862c492b089ef017405480e50ef6017401e80ad20e620ec2b084a900ba0cdc3bd803d015a41cc41d84f70ac210ec260806d086a16e43d5cbaf0f01158697b8ea889ef017401e80ad0f021d843bd8337087a3c5427b93291d8913de19b843d00ba00f4056877b0ac2337c66d8f150efa20643c08761110a1de403683f31ad205bc71e87ab081e13dc27c86031e9a505493391870f3608042e086fd219d1eae13b8781110a10ec5f3477b866e10f402e803d015a41cc41d938b25ee3a6a19bc77b0f56017419b8ee91942199c6698e88866f3ba49c5863b007a02b4839883b007a129c4388337245e3a02438d22f1a311dee02e88710cda1dea438c05d0f5600f44388895271602b45e690730cd620ec9178ea8912b22545f7866b1da23c548938d5697df00f45f780ac912b33e431d803d015a4a4c3bc877d20e6207c3b888191076102c3628cd7224e225267ccd4b1a3e12943b94bef8f021df483990090ee220ec94884d31a963a6c7628db303de4c9a438c87120a232825d8c33d064921c63d5805d271618ec105803d015a) (q (ReplayFast.packedGroup 6 0xf7447c4b1181fa028c02782dd05be00bc1fe94211952131416c823b0466178c07185ab0bca273c02e866d19952ace02782d905ba0a1411d85ab146703f4464c4c501c6017466240fd85ba0b640288ab301fa0a142d8823a81fb32a45598051288a0c541898317162203f403682b11896074c51988c918ce30ec6118c55053e065c0e080b714ad28ce16c82df0366023c09448c99566511407e806d189650e4588828b195201644648c4f1466001401f8c43183a30dc2fe84a5053e07048754c4f862a0c4c184831718a2337461a943318c1312e0d8942a946732a4a22806d287201645198c2909560a7c44e8c399e6e4932519cca9288a01b402c849f288e12946ba878d113a30ba464d44501fa01b4a1c8ab316220a2c65493a91872320c6378c21007e22b46ba878c81fb31f4a228ab316220a2c627905506120c5413d8bd319520c5c1848ab3189e05d414584c5288a03f403c80e281fb00d41308c4b006a016416c8159010a232451980b70ede287c07e91c6a0ab32a42628c671876327c5dc866d01c601e46468ca388824872627c1b321e5312e6278c430cda4c0a588cca915660c541848ffb193206cc588827b16b70c5c184817518fa312c5e9815923d12c465598ffb036606c4654944500b250e403681fd1622317c6258cd5285a30ba588c1fd18de30846298c3907ea22b4075803f25fd2c2e220915e956732dca258ca918fa0f7488d831306120fbc0289445098a038c064807920aa2d6c651828f016e2acc8798ca90cda0f7418482dd062e0b640ba8a210ae21344420900925d6096c9c1823895670b6c16c8b0b14b20da45884a21944207940ee8ab29443292c0f08a2096b70f74355869f05b60b64a2680b716b5513616d82df031636c4630544ba2360fec051944b051e0244815544b86260c241f78ca38d561a7c16d82d916b71ca45ad4b9597b609846514b3785b60b6459080b7166d2aa616d82d9167e2e4c5ca8b8f016e18ac1b48aa8a75316249d450f38a1a43caa23c589209950e60519438a88b028c1fd80512029510628692a4a87f07f4944c03f251150e602290dea86707f4a16c03f244150ae189831705b60b7ca11c1db031545ce8b98838a0730b7416c9038a8433e2c5e0844119753e2e2218f8a909f2304427851aa1bf0b7416f83fd21bd2fbe1fe82dd05be011c86f4ab780da18f2554cab706d62aa204bc04702de2fba048c091012e4052a07c6c326a9502636186f51016201c3f287f705d23f6407c8177036d500e145936697772eec3358bdaa7df16ac2f953ed833239929f5cf351aad4fa628693d6a32706648c953e586da0a0a9e5c00d250d4f1e056803d1a85464e79c875d0022464a5efc0f106aa2f7a9d6c6d30d6546460a99190a74f16c49d0c0550a1a118c20b51078332398a881c49d220d16ce2d9849d220543fe2a390ff27c94e763e890e6a71f228437353718cca4bee01b92faa43b018444b921d22bd4d4e2208d1aa6371c3c3a753158a2a14f2985c5b108c617ca97dc43d245e48d6030843d107620e441e8817103e1dc420593a5246a0222139c77104e54be623185eca5eb228c31c52d98e461d5a09dc49d08c64dc2076c13b01d94b4e0788bdea59316e412d85f0a5870ce413250bf832a03c485f48578f06215a31ec3fb009640520fbc5470386066425981f7015600443bc907310664fbc41d856b0c7a4bda953c6032616463294ed3d1200d2e064a9821112c12d5e01f81a525392ca65ab8b2904222e0294ec2e302114a26171821889ab13546ab4c5198a2313c19252818b12442a939c4b3284549be23785f0a47738ac0d08e0ca4634f149a48630a42b050c0eb4e238dc61a5c3518e22a41708447ce52099f3641f20c2cd1d033234520c0c181030a003c23a8282a3930e5c09751c3869209f28d2cef5034e3a925aac07308aa4e72591cb2304222d528cfc4a524c93e660d18f98a33b16245f94ec189723b028c7d10b1119462624c9187897222328b6c46925b144ee8b38e9ea19b43346954c2b985230ac3594a83807a02b4839883b0ef2207c3c290a1150544ae3c2881f214134de3018d36a1e312d46cd50cf833239b2865c5891fe1431e22d8432a15f1c6c359415d83f60572850cb510ab2477a84ccf9b00e241f282cc3c50cc141160398bdc97df0b7c5f7503d88de4ac2812c1af217934de01e8d36a0230b6416e82329f371b8c2f84f4ba35e377a792c1a31a213c7e0d38d3c9da31624762c46918e12ec616c8bb09d83114c26f4e97903e1de2738c077231d39660a181749ca74e4490d4e5188a210d2725cccf087e2f2a71ec3392591319618c85d298c7318c63283249c4716dc2f74e0f8da646a26d9c073086d366e02d90f0890f1b842434d878fa209fa6bec6e10ea935be2fb86670c35355e2fb86670c3134de25b8d31855622ce45980ac99f31d543ab8cdf8dfe0f3c39c4cdba7a6064a66bc70f0ead334605687810ef21d843c28cd099a749cc2674cd1a416030a648cc910d9617ca64ac5c90be132462f985f10b0216da642c5c90bd531e61a681a1211a3f1a63ac1710a1e14fa325c6db0dba192a638c6890be5312617893ca87f308041fc4c45a7fe33625f1d1af1d652f3633384a927f12bd600781fb20490cde0b78d6880bb0cdc02e8ee28997132c16340fb887e4262043cd7d010d) (ReplayFast.packedGroup 6 0x19ac41d93f90fa22cde0028f4c966b12ac8364b2980b645ea591c45719291fbe42087ee963b193c2af93f09623110c95d922521a12c1e9c582b121710b7e05282dd05be0ff49924aeb880a0442559c49d15652ade2319124956716a488c4a7f96a215642664a33893a48a2402d2370c5e1abe392828c8c7b40cc16343a5862e1482048c4c501220e9431e805d0d5e332c3bd80e48d5f32a41d284c50c7a017416e82d90cda29fc519877b191601243578781200209dc40246af8c7a28cc53f83a5098a01743bd8c8b280e122c63586af015e49f40ca93e318b129fe04884c501ca32a4357924120e620ec33683a5098a18f402e877b25ee31aa3bdc0a5156d18f6262809101c10e961d2863d27a231f231ecca90cd633d4253863c8ee740b4116463d8c7a1c9430483a520e620ec332877318fa42e440d8cd5257233121d2c6af0c7a02bc920819519320a1c1d247738c7a1c9418a8313056619dc18a83130566182440d877318fa0244606877b19891dce18a863d06260acc30486650ee61c9440d8cc48ee70c5418982b30c12199415884c318fa024453f8cd5181a129421e8772955300dc91a4a7f862a0c4c5b6481b893a16a4317463d996e024431e828d06260c241f784c51466206c0704a338122232626280e4903732a463e83dd05ba0b6c16c8049280e26244ce836b138218ac8e8463d8122206c5fb84c50122206c07080e5014a0b7416f806d0c7a32c4464804717de00bc5198cb4919331f461e81a311920b7416f80a500da437c017863d196a32c4519c43d08de2562464cca905b2012c0248cb1190e3d0465c91af08de32d421e9163012a2c8a40dc4c51952024463e831306120fbc16e82db05b20b7c1ee8a7f1fa2255c07280e100da00bc02381bc8d5f0244606423b8d061d5a07ec99506c626a2059c43d18010246059943901fa32a404880d50d5e319c6358c6f184212944568785047620e4641866d27bd1abe05980910d5e326411dc04505ba0b6414485ab04751abe65480fd0166024406a9439008a206c3578cd5094a23246658cb1184e19b41ee829f1263071c90748c985ba0b6425288c9186a309433693df107621047ef90091e8e427c2c48f7c9037322c6468c9f184605fe21e806702fd1abe02282dd05b20a147ed40918166035465480fd0166206c4988043287202446378c21094a10f445687870f121e1440b8823107210245a8926509ea14542b8846f0a690246654831506260ac407e80b3103624c402181fd2872028c1848a3307de1abc14f8aa9016e2cfc4a883dd012232d421e8b4095530c4c18483ef062e0b6c16c942b03a62aa41ee8b93171e0da454b4aa985b632d462b81c121de2c1c0bd8a568d5f32a41898309103603f4059893114660fbca1c86af0d561a7c3588c2b184a10f41ee8aa9016e0b6ca158db1183d2aa60518b6912ae0242519cca9062a0c4c15880b32872028c18b8c4b0516074c617829f12a22bc404881c1168210f462d4931a8720c54189831718d632ec06a8c2705620a7c0e38f3f0f1a40244988c4b0516074c578493198d60c4c18482d907de32c41ee82c5171e0844554481b816650e407e8cc51952131402e881b1906337461a88c9887a22b43c28839245d206e3368c01207610f414f8c288eb30a7c81d417f8cda0a7c92440cd8886300205ac62b0b6d02ce07e80a319521314189830905b6038c05980b5016e03340bf8bb5176e2f0402e828b07de30745de417f898a32a407e88c901c602cc05b80a3016a03340bf8309062a09ec189826114660a2c1f7875918ae314c1ee8b368eb332a426280fd1192038c05980b7014602d4066817f04c20c2418a827b06260fbc65b82db05b20d3459b8a7106de2cd20bfc31306120b6c6338c8b18aa017414583ef183a321a066c2db05be062c9f180c909164052059c4c501c6232405182dd05be02cc588802f019603340648c9901fa23246548ab30942028c16e82df162200bc02c807910364abca108309062a09ec13080890ede1db43dd8b1b15d6028c16e82df15664d9c588802f06120c5465488c904f60b6c58f893100b21284189831703fa486c15087590b1205fc87e8c63035a2d6a40dd42106120c5413d8bb917822f140fe881b1eb62c6c2c482a121fa2f6a40dcbb903fa129440d86650cee4f7c5ca92071075206e0fe84a500860b6440d840b0b12084487e8bbb16b1206e40d88150ec2207c7a6842917b616e49d14b1186120c5465488c904f603f416c83fd28422c445db8bb91782010c499895304223fc2588cb1d126502ce26280e315660c4c18482db05b2013405983a507de2ca45888a7f18d10e9616d82d90e4a0e92594c31306120b6c16c83ef14fe2ef2588cca911922c4458ec26119312c4607e88c9198a110c18b830902ea0c5413d8c9905b60b64518815903fa3d6c58f8b1d14da16241b481eb03d230f45948b210e960e92559c309062a32a4464827b01fa028c26282dd062e0b7c02e8c6b1996322c5e0866d04c200d44999303197601e4017804d02ea30fc0ac8a30919303f40518ca9098a0b7416c804f15662c4480a80e3019230dc11d85ab119130de189830907de0b6c16f8289016e01740c58c6b1962316460ec3dd1b612c466548ab301fa13140118b110512122c189830907de02dc07193e300ba31ac62c8cb10336))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0483453a98cd20a845a4538d9dea3a940cd8e6c883310648ec8ffa8e032f240b78700a6a3026c2f74701a6a206549b18701243a4cc41e18bc926ca048493e8341271a128424f936927470174071538d832a02f407191d908324da402e93838d061d3a9b4ceef1d22066c73153518e0249f4344874ea0871a247604e8ba82a50346c44701832a0d049a491590d9e4cc41e18bc902424c9493e87290d521c0404d8225017a126c9a84701a4fa4c9499883c3179206543a4834126921b3c8ac87290e021aa482180a3022e048474580bd08f211ec24d906f232e023c9a8c0e320ba148457d506f8be621dc04e80d301c53a2e3a48341266247642f9809d08d2115c2f580e31126174a5e4d33107864c9493e921d0f460d0417c874f0cca05d4369869d26c6027496a8535113641745e48ec501c12f261a082f90da64d8c0ba8ffd05ea06548ac80db1792063c2a08e8b20de3a1474f8dd91d223a9425583f3053e17f486d800b21a541be0d28e411b8e391c7308e269d173b4c7458df11dea3bcc730c57323a12f269a88bc91c5639840cb8e8a979341bc9b48e0d1c2a0a7c5e45369834a067c72a53519da6389c0cf8e5ea6630d041f7532586824c5e1e083eea5ff0d0417a8f8104964be634d8208a5d70d04125802f05ea01240ba45858b0a115c2e952cf8786075a71ece3d151d48d61a0811724694b06479824111d938f65368a871c7a29f295cc11d037148fe1a0923ea55f080c11b529f88de05d20d4c1a91c5639840ce8da29c7b090471e4d31896e17dc69852998dc617ba946c5d30bdd41f65368a7d151e09047d0442f8cc23e0416c85f30be241f490b85a3085e13ca941c3c303a513ce279870d0d6549f637083c51761499632292a2a48f0f0437182551761074ea1181d2a47f04740ba523b9ffa05d291cc11d037906a60d48d63033e35c20d4c1a9247548d617c869d01ed48b6128825704953e8696186b71f4138f635d8e3c9f433e84373522b8a6617ca90ec34124392b1e1df835894bf297c9158ac70aca2b52915c55d0ab22b2252fca6114be155c5355229a4523b6c3338ed6a45319b43348f04a44f14ac21a8520a43b0efc1f75217a32e4f12125c1212719091e12582468573092406782b8a40f0d1c96a809b262d47ce37c88bd054249a232bc657056547c624b888ca3df10f481951e9897a22328bad175200d475e24d888ca1e3071c8785131807a44c48b3514d806e453481351d189564e4c94240138fa2435c150801323a529fe0e38c22902b12ac40a88190f0a207c41e8a7f23bd2dfe1128b7e848f091c01751c7820241da8dfc683277146f628692cea2f7164c60e51738cf6490a89ec683215d3d7e05284c31ebd44666298494a1f34fac05750f3a1120282877c6bd239a437e8df88a0993b00d43ed87dd0f761dc464e50afa15e452c39085a70c6142be31986350b4e167c857421b806a021210ac21b000a085286ed29f1e6e09f285cc6032379427e2c182088d4f1a6435385b68ce719cc374506d841246cc2c185e8a0ab1be43984fdb83663f6a81dc319061609ea594c035165140ae839902b1076467a81cc199207107de2b9803d03ed40e67e28779258140ce0338f8689ab13548384c3780c230da816c5c70c1540ae895877898a711fc6295023855e08b27eec54f0a9a42a27edc4a1051647ba339d2990ce53f4637a8713252e3f627e4c2111abd2e1635386a90a420c7c2e94b7f867e4d2238bc7170d161c625bec3c303b50f961f482ff07c92de61948fdd24b52c0e5818b8d0aca2df2582c6bd03b307648e64afb95f22de457d856517092be65bf8af90aae2c125bfc5590aba2dfa7c3d173245d3d6e8b3922525ed3d3e01a82611e9d3d5e025844f00e60282738c1a31c5535d61b5940e972b0ccc5ca426f84de39c23f9c3f50fe503a60e280e88f2700cc3c94ced87ea44f266ec4b71f0d334606b805c999703c491c4cbb80ae40e25ddc4a117750fe630283f899730ce49a844e78286139a65bc09119d932d63099216841b00fc1064c9f8aee3f2264cc78720e64902594c8ad1eae2ca264ac5771de53236130803124823ccc3be800b2661322e28490a8990f1ccc32d4c858956016c91392bc9907162412d8c8489ef199c27b4b1580e62c52637c5f709664eaa541c43d150531ae01e843d0ec931a6227807304ee16c480f8fff25e611e486e4c67908e2d6a631c1531ad13186233902a98b700d4130808898b301445594b299652098421d91f12435315e130928c98ab118c2f84c538c224662628c443189f12ac3369393099d312e2c484570bd1310e81185b904b64be261dc813002e2aca61bc4a5088248b261ac2890c6530ae7cb82b0985317dc9414c278d0e15dc9214c25897622325fbc05517ed308e25b91d68f4b1e943c54c218a4214f215cc3cd0571307e41688a8983b00f487c840e97ef1174286907897bf153c5ef40878066021a5f7c2a905912f6e14f8cd0978b017406f4bc18cd2483a5dec66920912eee1458725248d2ee633584a909a12ede0d8931c976b07048ef4b9583c649623f3c2e70fce099a305c60b0b0d2e4e9b48786903b010c205881d0eee09848f9826108863d6a0a4c4f1029203da5c7c091197d2db691f93a496d341cc056800724552d6e03c84c108692d4679b918c965309845944b41a576) (ReplayFast.packedGroup 6 0x13cc3a18a6708d20392533c1171fae02f423d83b5245a17aa279c321022e3f5c04e82d90e9e02ec26d80bd01c611ec23e847f00ee13cc103824a94c70e3c1f5927d07aa0b845d88bd719361d3c1308665193a0b3252ec0b9087612041c5838d14ba3ac477484631eba3b6252ec0b906820bc494f40998682048404c817494b7126c05e4a57a5a62f7c897449389264c42248c491091600ba43dc87b0be523ee20082d917624294103802e90f73cc42f4426d84da4aba3d1c0e1011e034a07bc14901ee13b429a4701a20e3a42242c0e51fb605d2240c0b9071e0e2c318443389da144a1dac48108f6091a05cc34101720d4618c83ee85eb0ed41a841c986da4d520dac9051fa600ba09ec8fb11fa00ba05dc09d09b6039205cc13d0e961e8c36780bb017206d4380933107864c9493e874914be05bc07280dd0a56417425e92430a421aa439441c58c8a49a209ec0bb017206d43809331078649f41a0843323b204f40e28a6315ba157456541c5a6c61c0405d80b9036a071435c86c5158107169b1921d24fa4cc41d483c30e0202ec05c81b5086604f4992887b14ae1d3c0e282250d060a5a0e2c48514be14ac535824105ea15745738ab10db21b9c19c82d3113e1fb40e281c91ca90bd69b18a5d14ce296c3738405114e228442e884902ce13ec07c869305ea082c2cd4a6b94f615745294a57957a2b445558ad315aa1b14373889f117a3ddc92f8acf0c8e2b342ee8a6115a229d45348ad490f7295c551855d153504f621980bb017206d4380933107864c9493e921d0e9a04f452b8aa30aca14a454c413d86824d8c1d491d910f604f456e8abf15ae2b647bb842f210104f61a083a923b221ec35f813d15be2ab45328ae314d229e453b4a6985a61b64120833926be227c45e87ed24be07140e482a11c9904f61a083a923b221ec09e8a69156104f635f83a905a629a45738a6b0db229e453d824106724d7c44f87ed027a14a45644a79844a026c81d4a698c2e19147bb88c11186228c445866f0ce2131415f863914f2026c072487b955e2ba45508adb15c22b9437c864510f61cc2219c4330e0202ec05c81b524fa4c9453e933107862a4452a8a93151e1f7c544874d151a3ddc43dd2f511811f7e2ae8a928c631a0c318448f95222a1c5498a8114fa2a3c53686c123e6227c9af4433817602e40da870115160d049e2822b04161c0405d80b9036a4cc41e1932524fa29f4548907d14aa2a4c536855d057e1f7c544442f8d761b0457244198672090413342218672048a05cc0b90d9e42c41a0934922b21ca435487490e964cc43d1870107864c9493e8a5f0a4205bc82e80e309363b0205cc0b902de02e4090834126c602ec95c84190e024874110827b22b2089405e849b01c633442478a8084434cc418e80b9024202ec95c92350e020f0c1d4932524fa4874110842f086516967798d3b08823bb2247ce63069a3bba219c34126c64ae420c8ec514be14ac2478ad50866485a247c6db091e2b445558abd14c22b2c54d8ab914ea18e419c82d3080a090444f87ed038a0724727448f8aba297452d8a63080a485a242cad314d215745744433958a2aec2028adc885f1d34915422186824d8c20c80a30da64f148ec9159017a11e423d847d08fe126c0718cd104421d34299842e8443126c90b8a88817302ec95c8701264a0bd491a8221068205d403f82f90d6a082c05c92d514da2a3c3738339114e1f2c133824114f908861a0817500fe0be435a82f5009e082c05192d5017a088404792eb11e6242c47682410dce0ce460940bba6620f0c90e80bb091e063c0c98ff9023a1b4c17a92d51e4644e205dd33107864874219847d031e064c7fc811d247e1b4c17a81bd017609dc89c4433a6620f0c93e921d26c60f5421990b11ff2047491f869d0da60bd42d2874f24724b542378ffd009214d406a8f23011e036c89c82370c6e064c2428521244e16e479785350cca21ec7b88deb1d16382243dc66510f6485c7838ed923a23c0243dcaf710f63a1257bc4b515ee21ee0e3887a95ef3a2c753487b95ee2bf42028afe8b4b10cc08e8ff90da61d34299887a886710cc3a690690682487499883c326ca0be43699363031603d40c7854f063a0b6417a85a5090a1c0493e8a5f0a42106c96a817500fe4e349f58ad1157a2b2c55c92ff14e94fae2ae8a5d14b6298c202888d242d4e365738ac515762b7453d92ff880a4d8460f8444a42f3a442b98f00a0d3487499883c306824d9494f4433a64a487499883c3031e12140c5801f06824d9417c86d30d361e8c93e86610e9e14cc29484328e034cc41e1932524fa48741a081950e021d3483493650316063c17c8529003e1214247869b0da614cc3308433886641be2e985e8a0d3065491a9069014641bc246847f242e02f400b801b25d5485e380906f091a0d0483480a3266247649f592ff0e9a14cc047903b0be541be1a093250e021d343a5906926620f0c90b906f23b24e34a03c4a10c5d41be91a906f094218d290bd3250e021d34834923526620f0c309940720df0d049b181950832028c9b4940d009e334405e847b0936038c04d808f242e11e4837540d81460d0417a8f8102421a6c05e820908f6126c668824b011e038aa03cbc927d70d048ec87010e9a08949154bc98c260a3a380c19526620f0c90e8bc926ca)) (q (ReplayFast.packedGroup 6 0x44c253dc499193d29b612d8ec494bf17542f08b5a94b7117420a47ef9ade40043f74a5585420b1a477c45116b503ee01880fb015920d68138f351e911f7e99487610f1a40123bdc6890b051a9615484b7264103ee83a80fa8d4746c4308c4a910ea20d43c282a919ba3d6406285632795168e2bc886b108a166a2c1c09119cd10be9ac83e28773082c147438f8dde1c52125c375193908c62c482239e8e3f8444e4221853e3d1ca0f82c6831f4e743ed41499eca4932090c05d0ef632fa08bc03504c23f3207bc03127f103d622080310ec902e614f8c39115902664098017089a439423f86110826105427490a880e30ee409b87ec803f0d0405c838f071a0e2c04c86d3022e007c0ba812505e201c409086a5014a0fac2198bb100ee092c2c18a5b01ca2fdc25e85b70177126444640718dca1a8c370853514b602ec3a7401f813202e41c5838d06f60e3c0a48a8105e201c400f8f8911dd01c611582f10da60d84015848b092606441da88ff1216243447b88ed085e299c110401f803e0d0405c8a8105e20264118822302920fac08b838b071a0dec1c7802f044608ac36982d90b5616c42d1846f0fbe01c43a78f9b0be249f42e58a5501ee03d406c805d031e3c0c74985731511063e9148a8c81eb03d4359854f031d29565428a5501b2076a52ac4f3090101c62c485d50d1219f453d84f300e23c1a3efd2470be21d0c34480e109e6033c2408a890fbe2952038cbf918da31046608ccd034643e200fc34101722a04178814907d6045c1c6837b05b2007c038806d214a49f494194230dca0ed452f443387f6100424685b70d0629aa0a4c0990da602e41c5838d0682028c02280bd011e11ec0a48f8d14da296a0a4c0b907160e3402280bd08f6023c7fd80a301321b4c1789197086602e4178838b071a011405e837b011e0264051847b232e11f404e80d507d6045c29a8149031f076c0c74a87807a3f2c2074a85876a03d40c7854f1f361b4c16c91eb14f5124e1ff83fb0a25124611882230da60b648cb8493092229e2540c099068205bc7c64a7b85b22ec4852825894f31c3481f4a6d8b06092a535c3fb08f618d42db4a69885e1adc5614a63a67a072252bccb906723eb2180c6bb0dcd045e3a2874d017214bc2b8809907160e341bd838f06c20f540a98117267614cc1808a6914d60ed40bb8a63164a2cbc58f8a571661298e1da817714c62dd45bb8b5f26b64e649304a63876a05dc5318b6117122e2c52bca57252e4982531c3b502ee0afc5318a57116e29b4451935b16c5298e5318b4c94af1b0452b4a6d916e22c445187f726b649845c64a6b951e2a1c5488a8114da1aec2474a699c4e36647cc8e8486030d0408b853301720e3c1c5874d0e8a026499d8f8d0462082c0ba85290a5e0e341bd8361017a035423e8b7d031e17c492383011c4e3a1472f81971c790c061808a6916e62c9415f8b4294d329a45978b1f16362cc459686c1076e4992534ca6915e215945a74a69857e2e1c5b08b8917162c0435d83b714d10c065bd8b45057e2c9a08bc74d01720264369838b071a0d04090811705e229ac05e8a5b0602160429985f094d705bc2bb80e494c7491c2f84a5b9fb63fec2db48fb9d324fb46d747018e0236a2352c0e314b60372240c7eb1b510ed64308d711ac6065c6c0426d809209b204cc099024a495427a80b907160d040a992d50a4a05d42978093255e49f41da88fb0902313435248fba4fa30443524481a4fa0b842408c810d4b2ec41e18afa890300e40d1925702250ed605c838b0132049496a9255068205d404992af0daa0e347fd85130d4a0fac5d8430181360ed413d409994c605bc04c424781b2017204cc09914d602e453182f1022e0484180848107160d041238cd111f6363467f8d9904c22caa123ca6b0172298c08b830107160e341bd928326ca091c6c08d5b1ae2070457e42478172298c090838b071a02f424d80e2813329ac04c8a630242105c05c82f1022e0c041c5838d068236a405e847b02de350c75e8fd31db20984595824704f529ae04c8a630242105c05c82f1060212041c5838d06f60f5408780bd08fa126c9698a6b1e0e3a4475e8f0102de350c76c866d04c20b34804941c94d702f424d815319a229e47668ea51e2e39b47038043038229ac0b78d5294d712ac5354a7982a6164c73c8ec71cb6378c25581c102de34ac01b8a6b8886366a087cdbb021e36a2531c34102ea023c04992d5013202e42f9874d14c5299e99e935494c714d42f786e307160b641f58bfd255e173417d869d1135295e0e488590dde2d9a247c6f506724cfa180c099090202e41c5838d06f60e3c1a0830125aa05d491d848e8fd738cc0d18e90891f01fc1ea85ef0be6491c3a18a57151e2a2c5368a7d091e1ae43f54a578cca02a452b8e911c2a3a1427992130cfe03643c08ea71bb240245f74a578152068c52b8e32860302a405c83410242045c17888fb060129768678ea494af1a2427948fb81363f5413d80e5097a0ed444643018132048420b80b905e2045c07c848107160e341a083011c4631c417980a9071a0dec16c80e501c213cc052870126ca295c1e188fa89e701740704301951e2a145458a8714da1ae420283390dd222844248300813302e41a0809d02ea0bcc178809914ba14ac299843b07160e341bd838f14c6) (q (ReplayFast.packedGroup 6 0x13640724b81970224ca93ed27d13ad4bae120824312fd23ee23d83fb003a0ff477888fb28064c74353525787f60ffc0939256a59f23c41b6895486f70dec2484a79891a122c18e83bf14f14b1e4f0840514094ae64ea8a07080a278a957c961080a256a956c97d080a25da955c925080a247a953c9cd0bba24f294fc3d124294a5e9328523132e14bc4f688e503d204e43cf528387fa38ec23d801d28064c747238cd11c3e389c05c8dc6a4fb10144f95279940210144ee526587f60ffc92bc6d50a25493e4c7810713ad366e6cd898d02022362924c9dd020e26520f0c02b032a122c0c889ad13f607844965247a45a144a3f1c3fb0fc5490e48b8107123d48fe20f8a08a4771b4c2db5239a01e2b8a82cc48d09060f0482c52358c2e2582916c01d005604a42978130a45711ec1fd83fd0fc61f9c98e8ebd1db237dc77d80b91e0d489e246848b07fe0c741e283bf0e1a3ef26c4c8412012362290ec6cd0a25195620083fd0caa3ca2908d00f135547f6016801d0b5608e27b5cf6b05560a846f351f59db20a7c6fb51eb8dc21bfc81f4aab86522aaa8e4c949042226528ddc3fb1a86469e1fd83fd1e02110477d519789622f6a8c5c34d030145e6033889ca083122c820516b870a063289cc24d0ba544c623780e496ff0d248fe4369933a23e4852836916fe2622897c98906d6267288ad1a71365441e4ab836712d530d64ab836312a530564a98ae392aa0dac4b54873982a218a16bc48d08f616ac61a41cd84ba098c01b8ae30816019c255866d24960b5c5b6924910721b7443182a50f0a21cc0e690b4a1f319ac9ef502b887a40ac93850cf8cd631aa566c6c504ba207c41d8acc84d70ce413550c7933e0d8c4c550a7938226641b189aca14b23e44ce836d1381060e007800b1e721e140c1509380e6431a83ed07120eb45ac41c506985564a82831cd8d01723662820c02b031a0e140c94e718e661c32060c4ad00ce071c060917920a5060e0e08182983739c460d81a7034a358a7b5cedb053e37e2352c6690d4a0aa40008f6a9ff71134872438f8d6e0e3a7f5c3c307dd3f5e0828e3c9fab1bbc42c4fcb9f563cba7dac3c10f9d076619d81d89f5b3b4c309866d0526035c7794b9f86e60dbc5cf4e71a7fa36026bcc7050e512e761b2836f17390c1635b92510dd20c147d44c1b983639c46d14c1ba7fa35e2135d2c704d501be053806f18353e9e19d8fb502451e7e19681010d860dd43cf4fa585860f827ccc18906bd063e2fe818e9f13033c0704f7d8c56424a7b8c6d50a7d0e260c483c907113d761cc8b7e9e6f0cec7d44f35844a4c02797c3ad07c13c0e19e838b07dd3a2e3e783611f39394e12182688ffb119480f47afa55a02ba0d5d34503561ebc3fe4e4f8172354a726d18b01a538f6196934e9b37041c08188d09adb37d47838ef91dae02e475d41e182f2078472a4d3b91da23d410889048fc71f8c0ce8d3b1af51f9e1da828b19a238cc74881971cc51b1e36382110fcd34ee0cb8d6c997f3ea43744c9d86d2076635e810103b131c63718255064931b630486770cb5317e2c98f32989b050c9674c39a1a20aa425b91ba98271a0c38d862e97f30f740d3932e97b70a7c5ed85fd000a000413f8f3711392fbe021921a9763071c9084b8d9ca64ca25c5c6e50a792e260fd8f7c96f712ac9cf4b7780763fb25bad27924812d9e0a6852096c7194c3a94b61815a3fac9424ac395864902006c7850bee1e6c0068f5888631b94371843096bf1a1425c8453248506760ce940496a319ac9fc46318e4a18c25a7c10705d12d360a183d11e6118a61a3853c8c4318843148494968b0c2c187818903ad2d0e8e4812a966f06cc98e4afd891a11ec1458afd0c692cc614c887e965f11ec241888c96570cbc5824b2793123e744df4b25891a10041ff84830b5e175c64386b295ff1c6c390903e95fb1c7c393903e831f063c1634afb806e47d257bd03b21052a4636782f8909f091432382268feb0b4409c833b0db209043fa88ab239921360a292268d1b21244288a9109f5099612082bd04c91a2e417900f0ea5146e28d889f0dd21a2c346884f0e61146e45e884d0e621a4428d4af1875a49423c1cf4910ea21f43c287831eb200040564ae980e6116c0504ae784c22b22099c44102652b961558b5125652b8e02d84ab006e110c9b6455189de154217ac6f505e92b861a1824904f52b760678fa495b73f3c8534ad98b62118c1ab4abf89321a142d38abf0c692b5e22e912495ab16ac9ea4ad3806e410494545d180fa174421a4ad185424a9a566d2bb17e24e92565cbf1222929b653680fa8c7b157c85142d58c7a4ca20aac43d095219ac1f982a12652180c16a87610fa221044408154959319a498f4ac5892e3092561c7810ec24ca252dc49714b52b0659b80ac957f1c7c3594161820205847d391cc957b0dd408387e895771adc99f4ab983be4962558c1e924a12abe0f4810324a20c143b347a38f460392556c33503da493c0914aab8d860dc41734aa389c204142804aa183de0f8a54dd20704163e7254cc3971e452a4e0c4884b819e07520a7c14f25551e7609c84e1020a146c3ce816287130e2483147e98d820ba43f48769109622e427f8a918d221c52547c4b908aa137a545c43f25bd2a260cc8c5e906f17dc25b8836950b14b43ab4a8180ce) (ReplayFast.packedGroup 6 0x3dde807899e968b1eb42198743090611ec26f83c5168a38f429e4f3586c200b400e802300563c0c1c8898b03b204f271ec48d08f6026c3e780e301ca01741458634968b16e43d687430be11eb621989c913aa1d9c4ea89c90aba2d9c48e47678aae271a219c7671e6a274421989d50f5a0cd419d832f1362235c4c5801f028a050c4e3856512391eb64e889cf13aa1eb44d8874b0686274c35b86ef0dd2227c45088bd10a23ddc4ba83c107de0d8438a47ad93a2273c4ea83d50ea21bac44f88a1115621a43fb88bd1f2620443d68b45133e1c141b089d5091a120c4ac865d1efa19844ba89cb2272213c4e64b4586c6262c7ae89588f5b0ec492d83e1058225d44ac8f5d0cba262c4cf86bd26960ba437c8fd90e624ca43d691a288673cd44e8802d003a008c015873d0e8a274c4d886b7066a1ba444f88a111561fdc7c9881108660c3c185833f068e262c46b83711c7a2e54080891d027a2d140eb899f02ee431e37a83ab1fb110ce79a8433013627443b389cf0e8a26c419a873d13a61adc20083ff0dd222ac40890c725d216ac2d3827b1f0609244cf897505824cba974c7671e6a274439e89d30e8a26c435b83350dd222847c990c712b208a4a229207131603e41b882e8a18f274435b83350dd2229c44590c7139d10ce4e88767139e3cd43a289b1066a1cf44e986b70866271437488a71116431c4e8873d13a61adc3a289b1066a1ba4450885108020ffc3688f83133e0d9c9aa443391ae26c44e989d1139e13d49ae88a71142222c7c9925d131610cc863c9cb0c2e273c20083fd0bd23cac89c89750c760b043384433803a00ac369822b26764f145a184329e6b27443b385f30ece273c49e8f3513621d2c3a289d313aa1adc65c86ef113e228445e88511eee25d42bb83c113a61d9c86387130c260174953c5f10562172c15a50c793a61d9c246847b005a0074011802b06c21f3c1f780a1067a038c072898b00ba0dd431a80b702793cd649e83390ece273c1618ca91832274c39e89d507621bac455881107c23e6c57f8f35131651144ac4f3586c21b2c1b1899f12b218ac6bc4d5f805a0074011802b0a5e235c0f481e3027a2474a2d8389218d30661ea8339139e1004016801d07fe008c015870f197237a43a888a111563e4c4088fa5133e1c2c7c193ad0da2262c4e2837125d22d3c1d78959027a24741c2835a8ecf1d9c49e89d106721d343a389b113a61adc37488a70f96357c60c89ca9abf24f42c485ef0caa25d43418265057a164c774476793a2096c95383ff07fa1d343a387411362274c4ea83350d6e1bbc1d886e9113e228445588bd1f26204439893ed0c7625d415c891d0aca271c29485230a42235c4e28135172a078c92e83610ece262c4ac80f91e693066332874713a61adc3a687411362275437783b112b21894a22898b26be0dc48778d5f113e306445e85f70e6151de3129444a8eb51c44ef547392160dbc4cb547193a21014501546f91ae101446f546d845216daa35c229016951a616c86cf0d650b9e194836307720b9a82aca0720aa2692a33c6cf23d61d52a32c09115fd518e32e89a8a8c30d3472e545fa8aa473437486bb131926be1d883ab135d25764b689130aca2572a2ec40107f6188c2db545b824e124aa2cc9250aca279a848c01d00564242582c32f01f22c12a2bc311063a0fbaa2ac11f28a71b3424954518d9a47aa927d24f1205513e4cb821114054d96a2793651429513e3228647141151361e1814303a53e8e19c82431f45512e2ae8557125a2d9c4f74d33887e34caa22c22f2475510e246847b0c5e476431a54338c261c5a9e5c6750ce6184c31d93caa587090c9615047891a122c23d840107fe120c0158191208e0df46f486b29a6710f4699542d8d7a498a992d3251299429e89790a6a85728144c883711371508ea11861714063e744c85423932a3e74508542192a63e744b441b5805a0074011802b036a185c484523b88020fec91d541f891a100491a822b0da629aa9d6c40107fe0b649d6541d87563f42a0cd00f225d503e4ab837112a544be99e912e9bd31b843a841cb9cba3b9c6f481cb281a24526f0cb4d0a79340e1fd83fd1bf637d4701843f0b26340c13b8de0a81b0a841558de8a8131324337513988020ff489c53b392424ecc46d5263865e498a7f5c48b00563fac0c9540586761ba2199c33b066626fa9fec6c30d6e265a9f6c64724d14ec612493b0a7d7285c9358a04a7bf3b5c2c98ee4a7ab0cd41f3880b11461ba435b86b914092d9e1ff83fd16cd3abe1fd83fd1d5e3ab421e8eaaa46b25ac91a89669f5f01fc7d753cb8d4e1ce29ccc40107f61ad435f86b70b6e280a9c6c1750372050ca174b7d82862df29b6c55913e14d963218a0ea68b27ac50a856512514cfe45588111f494cf61b88367130d3e961988fa4a6630d9c4d34fa587560d9c7d2532f87560d9c1f05325926e0dc449d4657879e195a53cc3c514f1060e0cc8182a59700dc9654c138c1a304a5a6c34716992d3e3648b4e95132a246064265866209927e0c32d1f812abe1b98aaea37b11948de5321807a102a27ec5b109f9394625c8e5085eb0db417a458584a216128b9c4bb22e54c7e026941884df0ab413745d1897e1742064c0c928854c461b59408a13b129484e4bcd80762f32300c4b30c014bfe0c883b4a5eb)))) (q (q (ReplayFast.packedGroup 6 0xf969a587170416184c4ab83851e41048e3bd80b507fa048c4df83e50baa26ec1c489c10d6e178c49d8edd087e3e8a3b3c9c10d6e26743b3935528ee441a3b3c9891aea26721f2c123016a26fc4dc8405136619f431c88a110a21d9c3bd84051366514431c88a11f260f923b3c77b28a227044df86b908020ffc36a8f83133a10ce4ab935506c242940938f2287cb270488782bb9312267489786f52696164c87742b78e16403c9a18add2081048e05a840107fe1cec09189f913f60cd435b82b70cfa27cc37484051156275c408932f13463e0c36a898f06e23f24797894312f6092490f42b793f21cec4fd86b7066a1dec37082b70dd2275c45088ab1f26204499789a30e160f2c9d6898f06e24d3c92e83e11e5e493c46e83af12f6248c0678189268d048e15d812303da242c1cac6830d1213cc05b89688577048c0f781e7066a1bac4558811168a0aec1f28394885f007401186830d12178c02e80e303b6050c05043e587a21a0c344805d03b6050c29e4395866a1cec496932f123219f488742bb96ce149446342659e6a4aaa091c77b016a048c4fc833504ca0adc4eb86bb0dd222ac40882ba87131b2c8f542bb87ca0f9c1b083ab201e268a15bc9f9066a10041ff94510da227ec7c186b713461ba47d5932e84cb27e419a877b13e6101435c89d728a24f543748303075e0eb444f892312f621a45b3865513ca0adc4fa41238e76048c198833506660ca44a58a1711ca265c09e89ab0dea0d9c1f2880910a221644ef9255044a25a209ec6e108020ffc3858f83275a1b54a3a41238e76048c1f28f2d07ce0d841d683ab027a261448a897106e61c2c1ad88f2827b1cec09183e707563cb4805910f12322d9c273853c824702d4405886d11461f243758123016a280c20083fb07fa04f450585dd1e56252c341868913060994936844327bd04f615d843f25e204f215dce53027b252c1fd86830d12017415d8983048a4bbc21e8d3327be09dc75741239016228c375880f02361f242ea8a0b0bc6252c1218269088615d205ac43313920e544d880b5085e274419a81230e76274c1c49359005a0074011802b265e0f94796899f06c20dcc48e870b06b604f21c4c9d31362274419a802d003a008c01581ed03ce04f448e83d10dd622ac408932f133e1c2c7cc4123936227244e88335005a0074011802b0ea6048c0f681e703de04f448e88d721620e244c5945f133e3eac42d412393aa0ec44e489d1066a1dec20083ff07ce202c4518123138a1eb43b386e50e463b4a3d6cafd0f5910be2198395016a10bc4d889c913a20cd439d89d3155a2d1437588ab10223ddc4e3891d24b20d841b893631315271e21989c9072a26c405a842f13a21cec4e98aad168a0cd41fe86eb1eee22a408d88a110a21adc33283f1005a0074011802b138e04f41b987150aea3a6437886f3094e488c9ee4f77805a0074011802b03da079c09e891d138f047c0a192d5127a0af44e34f3596ce14d25a2c3ff07fa4b32556c53f13621cec4e9840107fe2ab41b883671316267c36a8f82955b27244e889b10e76274c46b81ef24a62bc448e89c795ba25d2217c9b1139227541d889d10ea60cd44e38aad11ae07bc2174aad9392275455689c50a4a1d9a556c335076200b400e80230056048c556889f115604f4408925b03ce24741c4899f23e6139c4ba49c793aa1dec1ff83fd0f5a2bf45a290b113160d8c4cf8389123a226c2b289c6968b0d84016801d004600ac09e836f06ca262c4ac899f0d9e189c6bc4afd86c200b400e8023005651549b1813d06de262a3d6c401005a00741ff8023005614fc3668b8b0d661c144cf836306ca262ca2d813c816b0e542198755016a0e542198756816b02d41ca89b1086627446be848308f6137c20083ff23d62bfc39186cf13163ddc8e688ab10220d8c42d8ef51de630047ce40b5872a26c44e789d108020fec1fe82d905b61a7c654898b133e0b041b1897512b23cac7ce820b016a17a21cac7ad0e7e1eb43a487ad086611ec24184df07260e54184831307dd0e563d689d5139e2744246848315fa0e544ba86610c8a0afc49e895922723d744e6898b048a473444f8869117a16fc34781c4872b1eb4241843308f6137c1c98b4506864c5a1c9c47b003a0e541c98ded8e4a34e605e84f2968b1eb4219848308f6137c200801d07fe008c69c4afd8f5a275421989cf090611ec26f8401003a0ffc0118afd195e2d1469ccf9b15fe1c8c02e8fb50142038a657c40107fa18ec3208f2913992d161a1848d08020ffc24193170e464a3c6574afd8f5a275421989cf090611ec26f848d08020fec1ff89750cc219146578aff0e4601746f68afd04b644e42f485890d962b4c2db82771a712bf61fe920906a30c341a847ad95fa1eb421987430dc210041ff83fd168a25d47958f350e66226c29083170d661b442f44f358f5a1d0c5a2897507fa100479583c5056609242f84b4595fa1eb41e28b4507de3a2e1ff83fd061e14825a2c7ad13a20f145a288d71e6a25625a2cafd13a61eb44e88743139e120c219847b09be0f141fe8153028a38f400f893d13160afc1208edd1dc63a2c1088a5700c24ada57ec9d30f5a27443a189cf090610cc23d84df078a1b8420083fd168a273479589750a7a38f449e82bf048232a452b807f01ca038c3e78afd00b9) (ReplayFast.packedGroup 6 0x261416086431e5e223c3384211842209948ec833f0be10996369848d080229ac11585f084231b849d6873313821c2c4d68a1308020ff479585d3130a0c3416091d9220e3b4a0bec33d02fa0d848ec896a82fb048c50980b5091a11ec00e84830e8a27ec26f84c91de604f61c5838d024f18d469c41238e861d0405a8359057604f41b8836706e605f409183610e76049c99e89530c4a1c2c1e582b7113e25bc43482bd264a17744c982450422089c2f1942a842318ec39c412787fe0ff413282110daa049c9b1843284cb1b841fd93ad0e160ccc1178954842302d41ff83fd24fa111c385835b2556084420285591136279a108c70b06b6008c241895b016e0adc4bb80d3057a24fc1128f210d0e03820bec6e108020ffc47a88f70e163e0c9d686d50d1504f61ac82bb0cca04f49fe817d04ca0e544818211131d0eb6368849284230cd48e68abd11423e4c4288210872b0aec05a8359027a05f413283350e764ff433283f107fa1bac44f88a1115221a4428811b072a23d40f6925115e215d438a830312de10f4263868f0de21bcc80585c121823c4a1cac0b505760d6409e817d04ca0cd437588a11f262aac37588a110a24ff439d877b0cca1b8420083f107fe0ff438a87170dda1bc437986b3041a502c27a8abd10ea1b5c3cd85d5098e241c344841d1e1509969fe866513f2242c4cb81ed0652099455c83e312560eb456e898284cb0ca440588090fca21445a7821195561c5438b86f1041905f61ac813d27fa0aec370840107fe05f41ca89f9132e0ca413289ab0e163e0c1e586d114061da44038211101e202c3f2876715551da61e5870b05760ebc3b4480f87c6079c3b4cf99125509961d587691406201c9aa8211916e22e43f2881115560994105821111ca481c4a54807865203e408f907711ca3e4c40482648ed31dec20083fb07fe1b44359833304162aac3b488b926a90e561ac813d27fa0aec19a86e911420aec0be84f506b204f44288f9327fa199438a871726aa1bb4378820d1556261ca108385056e0d6c4b78917131e079c578420da3c23dbca05417d86b204f49fe80b505761cec20083ff02fa101410686d728e22e847c186eb14ce111a106c2bb027a083445b88a30c4a47341ca4625a6ae265a106c0b50ef60aec1ac813d024605f49fe86e108020ffc1fe87150e2e1bb430986b3041a1a242d784239d8e10f4761420d8baa4ff42f18689041a24dc15e935512a625bc15b8986841b1994194820d12960af46ba896913060adc4d5420d832a0fc43758b2b113e041407f88690e2a1c5c34786f10de6502c43a88790f2e1eb44b18933048608343cd84230b8105f69fe877b0e761b844ef898d066a1ba44508f9310a22aac0be86250d12256c3d6c0b709e51896312895a86671a0c353417da7fa10041ff86d713b21acc2c986ed0e2504f61ac80b50ef60aec0be813d066649f440789df066a1adc37488a11156214440887ad088e1c2c403480f816a51c435d83350dd22284455885110221eb442c84470dda201e1c1835b2556079c92c47ad8dea1c4c30992af072e4b12223c9a1080a2692199c6e108020ffc36a8f830d661bb41f286d513f226ac50183ab0d7e1c5445c881104ca2464472426586662a8209ec17d06b20aec13289f9121604f44d59471140607b41d589df0d7e4d5409288b911ca204419983e284cb0aec0be8359066a1adc37488ab102209947b8877b0dc210041ff84470d65099619a80b5024a1a2c55c82648d1723fc202890482fb0d6405a82bb0cca1b842ea93ad0dda1c2c34583e502f90496092926482fb00ac24581910dda16241f889f9121626ac0f683ab0f5a239419983e3100e202440787f710a2046c7ec87170aea05f426391e48f5b282c48583ff0046120c42689ed083e23ea345c2bb0dc24eb4399870b0dda1b4c1ac81230d161eb448cc11d23520e5c4b447ad93560eac4fc83ff07fa239419981ef07c62024428885913be049c99d853d1296148415e8d6713051a2e37093ad088f1bb41f2c33515750d6605a82bb0e76048c3708a1713f60cd4375889f114e228445587f710563e4c40883590baa283434587ad135a0eac1f181ed03ce07bc486892d11ce0f445b389ef083e111c4cc93ad0dda0f92223d34b1656082c07c9207129a09844b584470c4a02dc26284f28f5b1cec370840107fe1c2c7c193ad0d6a1b444cc89e116563f0407c88e71536253415e896b056e2612345c73b06c21eb44d683cb0d151eb61b1910728ee26621acc0b50ef61cec50b89fb066a1bac455881111423e4c44f87f70dc210041ff83fd140a10144f0835913321b547c186b3135a1bb439a83e506c20d949b1890d024e10ce17c830f18410f961d58fd907c605dc0f381ef125a48544734359866a1cec4b5835926962cac10880f9129a0f941f183ad0756261415b89ac87cb07bc54d88e686b321a4011848306c20f741b78363121a26b438582b706b6261406982bd129a17745068245044e0aa46ec42bb8ef602d415d89c128a20e2488a42bb816a26fc38786b707ca26e42028639136622847c9885106b2267421982ba86b326e420289b308020ffc3858f8307961b544c4835926961d9e2c9871687cb1adc38786e108020ffc37388a11f2621443b3870b1f060f2c9d686d1131226cc1978abd11f20f941acc36106b1)) (q (ReplayFast.packedGroup 6 0x1b2c23d83ff09060ff44c4899d0d7a0cbc8e6873d1142137c4db8f930992333c21f8bcb0422124c96642118d9610041fd802301f20cdc17485b70c5630d20f0c73f024d04f609383891952048c05a838905b626ac37086ff275a265c50886cb08f610041fd84830e7a1cfc26f89f9137e132416183631de6252c4b4872528d9049e091848b08020fec1ff813d05c2049c3a281e106c208441ad8a11137e285c4ef83290da23e0c4d5839f07420eac05b852f11ca4c442898b9504ca4b4c495884b13050d6e10881e106c204f41fd83ff16560d6c07c90e913c10d6e091813d024e1d140f0836104220d6c197840107f647347ce88a11156082c428881128660fa42db82650da227721f4d1cd115620444508851165603e47ce820b08020fec1fe94330b6e1b444bb8f2b0be2092454d88d9172a247c1f0c0cf1f750d6e20083fb138226cc36891cd1f3a22841058851286616da108c1e106c2048c09e81270e8a1b241ad8211137e473459588a1020e21449aa88f9133a0e144ab4211824604f4093874503c20d6c36483610652084450891cd11423e4c4288b4f12124d544d4838512cd084609e83290246049c3a281e106b60d842b8843307c248cc10891cd1f3a2cac1d788a111560414083885110221c5c1f4861503e64e743d943e186521b241b084ff11ca0f8440588090fca21445a7890b26aa26ac1c2896887c309941f08983075e139c49544ff865204143f44433824604f4093874503c20d6c16082c3083a25a44c1894b049208a426388e508663e5492e44c781364c62219c4f506c223945ca892b16ce14ea20ec6c906c2473459588a101f20414083885126aa107454d88cd118a0e14469441d926623b41c2893886b70d845098a1713820c0459588ab01f20414083881111ce24341ad82c3153625321adc32f13820d84170923310b60ebc4d6892d070a4f0494f426585823cba0f0c0b5027a049c3a28265138207841b1900f135909963a2826482fb0ff40be8ef284cb0b84a0c81e187fa32540bec43d1de1049e09e8123016a122c23d83fb090600ac26f8757024e284c50b89fb09921af419791cd11423e4c132836105d203e44b5839106fa24340be819103c21f9ca264265878a3bcc91c82e1003a00ac3e7817902520eb429f41798f9e0074011835a824f048c3ab83c5090611ec26f813d016a0074011812713f20cbc8e688a11f2609944af87cf11ba05e41ba835b120505e636182e10b120ff477982e91fae10f40bc8a87016e3682132d1cd11423e4c19786c305c20d8417481790722257a0bcc0f9075a493a093c13d0d86048c3ab848308f6137c170812714220cbc37588a11f2621440bc836105d203e4132839112120eb49244265891a11ec00e863509e602f41bf8d75135105e60918757078a1f3c1f78e8b0a79049e091848308f6137c09e80b50992049c0bc8ef306d648420bcc4c90eae122c01583fd12d20e441be819112163c2c74f8e69087e07ac0cb8d4f11ca05bc7204127816a13240918757090611ec26f848d003a05e4132837d06fe049a132c13d0d86048c05a91cd11423e4c19784c902f20d8417480f910a21d5c1328391075a10746ba89a0883b0cbc5a78d7511ed09966ba895482fb03e417083ad1b3623fc7e088c482f3048c3ab83c5090611ec26f813d003a008c779837506d648e43e7817906b623da0bcc40107fe3e0c368853e827b048c05a847b090605f40bc83c50e8a137c09e899527fa263c4cb84c90dce22844548851023609944a9801d00461f3c46882bb11ea0d6e05b90830142039215dc1eb0ae909964a9839106fa23d40e48986827b120c091847b02f21d1426f86e1091a00749d68733027a0cf436983fd1f024764115826524122e1418f801f0a7905e60be81230dc202d40bc835b13124eb43858733133a10741329107057510761fe843286b705e40be841d132e05f40bc835b083b048c37083fd275a1ccc20e8433872a476220ec6e1275a1c2c09180b504ca0aec1b38954872b0c3419f920886b705f40bc812312a650641ad8229201e261c37a8bc906b105e60be81791312048c4cb93fd066a1ba4450885110920d8420083ff06b60e5437a89871f061b442d7898d0dea261c348895309fe0e1407c88f5240e366a1cac36108020fec1ac861312a608a42db86d110b226321adc997132a10041fe89370be20b0c795821112dd05e61b0858902461b8405a801d275a1bb438587350e660aec1328397288a08bca0186130be2096c82d817912e60d644c1417986b626fc4de899d137623e435b83b30e263f4445b817910da246c2e18b6713690d6e1ac8a1114160b043218eb31fee36721acc6b7066a437c37442bb8dc24eb4399840107fa3cac89c82bb137a28444c08949057a084215dc6e1275a1ccc89c83fd08023cac38582bb12e6260c4b88935267e32e215dc6e1275a1ccc89c82bb05820afc49d42bb87fa100437093ad0e66174c11f91390e6a1c2c1fd82bb137e24ec35b8cb90672295c7d088a70886082c44593ca857708444d5894b06623e94405880d12d21f24445944504d2184c221867484231adc19a8fcb0dd105f609186e108020ff45098a1713324eb40be89c10e6a1ccc19a821106c20aec7959139130a25341608f2f1f564d6a15dc361142e0cd45098a0d04ca511430985f120b6) (q (ReplayFast.packedGroup 6 0xca6701940d17623b9217fd42b24ae0fa2134cf1b087a3c520c4c01d0046028409e4125824a14bc08d4127824a0d8408d848d08f61d34317852f003a008c02e80e301420d0c1f79059024504961b08071023600741ff802307fa1d3c3a9813d024a06241a287cf023e0efc7f581b8824b01c43a78753027a0d8408d802d003a049c134812501361f3c11c83bf259e1a0c14742698ea600741ff802307fa0626050834307de0c6c610413d81ca038c3418cd0824f01c44fd944b1435046e05a80712572046c09392c728ea0074011813d0d121a0c02e84f301c6062488a874d24fa18e445088510aba4aac1e1838f06c21f3c7d883ee831302d420286b7091600ac19a83b10dd222ac408895b016e1a2c1b98ab907c64aac0f481d503124ed40c8413d82360ffc1fe813d09ba4b3209ec11b0d0651d405a80712572046c09e8127258e1adc377805d0dce227c45e82ff0bde1954956926900e2049ca3a80b5258e1adc08d92b9027a1b9c02e80e3113e22f417f88a110a21bbc134871085ff1bbc2ee89ff27da0ad4956426980e2049ca3a80b5258e1adc37388a70f9601fc95c813d0236100400e83ff00460ff44a285ef01420ce432a85d302a64ab418f823f0632192420c826921aa158c2af85212765059674d843d0d123a8209ec12728ea04f44ec86bb2102046c03880b525724b1c377813d0c761cc493483b1077a25f44dc92ab0e9a139c29f413d8c76046c03892b928ea02d42028127258e1bbc31c889f10d222f43989269060625dc113865513b5049e08d83ff07fa1d1c966411b80e24ae4a3a80b5091a120c08d8127222a0cd41d881230c76198409e840524d6227c45e87310df2111c32e895a827b0ec44ec8301113e22f482a865d12c1049e08d80710e96120c23d84df091a048c33083931f6a14fa091c5f3227217a208dc5e928ea02d496386b700e24ae437792790ea217cc1a191390c7641641f783610236276430b8713116e22c445188bd24d60bfc92f411ba58e0c0445088511fa901c608d812700e251d405a812324f204f4370840107fe008c24183fd0be617a479591390c76059406992ab0e8a1ccc88a8335075e4ab41608ca927aa1acc0f186b5031219cc04d82d1898a038a0c4d46f11b1059608d857716ce049c09185e90be601c405a83fd0a76026c5a68f8b1c95046e0388123027a11ec24184df06b61d5c1e28e3d0a7d01c6093848d024611ec09e862f0dc202d420083ff09060ff40c484df0eae0ca41e2805d06b60d0c71e85e910f63cac89c863b0e661acc35a86d50236099429e807f029a05944fc89f7131e25ec49188dd0db21b9c168832f113e229c038888b0cde19c421e82a31bfd05962198a11132e24ac4729409065a05943d0888888671b9c45388a911163e14a0488e312520aee19d816483cb280c46f89f3124a0cec0f28cbe82371b840c4813d02460ca420083ff06b6049c2f491390e661acc35a8757078a120c23d84df1c7a02d491a84331402280c46f89f3280a1324454811b057624141c88178886710cc0938123027a48d43708189065210041ff835b0bd244e439986b30daa1d5c1e2848308f6137c2c98617284626541b0837502f22422219c127024604f491a86e103120ca420083ff06b617a489c87330d661b5435a8757078a120c23d84df1c7a285c50288e71332164c9318f9d02020d840bc890c86b7049c09185f28313048c093840107fa062418c873720dd0996132843f087a3542132cd4b08863c320c4c123024e04f41ad848d08f618bc370826503110c1684485f284cb0c3c00e80230aee14bc02e90f301c506263a28123024e04f41ad848d08f618bc3708401003a0ffc01183fd031215dc297852300ba038c03f80a107d210cc18285e904e23cac2e987330d661b542878265137e13fe94b890a84cb1afc37388ab102213fc47c890911ea23cc524837104c913fe35f86e7114221447c984ff131223541978375238d13fe1b987168867285c4e0890d13de239c31c8335027207a47d44305836a185c50889bd060a238a1f4ca051372280c46f8905060b0cd41b981e90609062629792570e8a048c093813d06b6123423d862f004600ac2bb852300ba13cc05b923510f605440ea93c103123bd48978ae313310d6e246847b0c5e0b6434f857703c232dc27980b7246907861fd83ff248d04f639e813d024e048c37080b508f610041ff848309be078419494510e4649e493e84c91de60d8c80784468653120c091847b09be049c1ff83fd062e17cc2908091016a0ff4667843f1796026c29e41e1827a1b8437f8211024e048c05a840107fa26444ca8405131a514465482c10bd23cac4b7413d8dc21bfc10881e1027a1cfc4c4421188020ffca3441e18e7e26fa09ec127016a04f4a28873f222904f605a8123024e10041fe83150d3e1cf439f91cd136e26f488a89b9114e2284264849311163e4c2f480f90ba60bac31d85930cdd049e091812703c204f439f89bc827b049c1c482db024607844d486e10dfe4eb44ca813d08f6120c1b1809104221cf426f41e1824604f4093838919521b8437f93ad0d9611ec20083fb09060784161873d09be0244194895328d624da194c2db04220d841b18f7d12a90846365840107f63e74779820b0e4a16da0f0c1e1016a048c09e812707120b6c37086ff275a) (ReplayFast.packedGroup 6 0xa4c6688b2f01c50bd608d840102f21b2c1fd862b0b6e08a40c48071091a11ec24183fd0e96137c02e83512412198482c92a682f3062408d80710ea205e484182290626489c1474179831201c43a8835128ae046c246801d090600ac1fe85f104d24824330905907de3c0c1848179025e3c8c17a848d091610041ff8f750e1a1acc7de85af051d0bd6245802b07c206320bcc3ef06120d44a2b848d091611ec20083ff090600ac36886b30e1a3dd415880cf031a22340bc4269891a100424183fd1f6a1f3c3308c648313046c03880b503121d443a7835b04d20e4411483eb1e060e4c1be802b091606442d381e105e90e4e1be802b09160e440c8840107f60ed42db426984b61d441b08589091a11ec241863507261ad436986d10b5e176432d896907c609a45098a1513024d941dd92a284d3258c24684830cb611ec31a836107d2278450d8999080e19047ce87c304d10fa64ad841d12a50f8e9d8824715c109a623d848307fa22341344393891a1004535820b045650821adc07103121d3c3a8811b091a100400e8f9b06b61a7c1c9901114d50e4e16c848b07224f8c1f182f587260bd435b86bb13c10f8e34f82d903c10d6e03881890ea20fac08d848d091610041ff802b06b60e44781837d03221c3435983b58d6a1b4417a8393803a00ac098890b132e277c1da810725050bd61be839105ea26344cc898711ea298c18042f587220074015813109160df40c8836107f62cac8e6832f113e22843fb8f9310a20e4c5a78d9b0fce26844f0944d05ea490a1c9c8f726aa24321adc07103121d441f683eb0236123420085f106b629ac35a8392875f256c4b4895311e2041c595439387fe11ec857848d0802120c1fe8393063e174c33082b1111a01721c9c74f064a31c411f896912660e3c4b382bf12a10e3e7d7837b8aee4e8a1adc027004600ac1bd93cc8313046c365840107f61c942db847b090622340c442bb88020ffc18b83230e450626392815f80ba11ec27980e3263a0a1413b839b2799049e1548125807a454a08dc11b0d12120c08d847b27b1046e038815f024e0d6c0af811b024a1b34246847b07f600741ff802b0a5e144c3a385e902461b8c07280e300ba18cc57f828b08ee02dc1849148824f049c092415f824a057c37185e90e8e09920afc58300fe057c08d81250d9a01c420083fb003a0ffc011802b0d661bb4382838f03121d5457f87230cfa091c28980f902da3dfc0b783372292177429e8f811e420ad41c989af149225a45b383ff07fa0aec09a8520857718e444f88a9117a3e1415d81630e62233c32388e0872726fc4ce8989186a2caa0c4c11b024a1b341ff83fb0312144a1c7c1250e8e008c092811b07f61b341ff85131efe09c419b816d0a5e10042c186b30dda057c038848d003a120c01581230c76198457f8723048e452479082b107520cae4b48639113e22f4398896c82bf046c09286cd07f60ffc0af851284cb1b8c9a88b8a82bf04940af81278e9217cc0918343024d057e05a832b01f201c408d81251406281c4dc83b1066a1bac45488ab1f0a20441c788df02be1d1c291812313ce18ec09c851b087e058a0afca0313720cd450383b107fa27cc3aa815f03de1a0c33e8443087e020c1f3805d04ca3c3c5648dfa871f14bc1adc13d0ea90cae07c807102360494501807f031226e419a83290e8e27cc37588a91f0a057c0b788de82bf07bc0af4329940626e419a807f0be61d5404d88df0a461bac4f382ff915204e47c281628313008c0b681250e92048c093d05907260fba092c12500e2046c20083fd024e1d3c3a986830cfa017409e807f0312149404d85ef16fa174c18f823f003e076419482ff28b10ca64c7855d122d0bfe17f89430aba244217fc32b0d8d076650c8a071336482c4a741b3836627f49b6892e836706cc4918557124106ce2ae856513c9062603881270e9e062403881270ea61d3c341813d07fe0ff40d9827706360f0c1f5828f0a422be44af41b380e2049c3a9874f0cfa1a0c02e93b1068617743bd8125023611ec00e802b027a13cc1f7807f036602f4781812909261a5c35a853d2112053409a81e503b20bfc50b88e51216265c3cf81eb13f10bfe373889f115221a47c282ff057507664c188cf12de076447941b380fe1d3c2ee877b07f60ffc05b81b30a261a5c35a853d2112053409a81e512d21b9c44f88a910d23e1415d82ff12f6157448a42bb93fa23a415d892e85ff213c4fa855d124d049e038848d08f6120c093874d0c5e17cc091805d1ac219820b2c37f0179049e08d852f016a01c408d87510d0619f4332812507fa062412d904b024e0594134805d07fa0d6c19441278ea21a0c09e807f04ee09e4279877b091a122c23d8401003a0ffc1fe8127017a0fa42c982ff0daa451c1c0870d0d66325c21e8c8e85ff2c9c015801d02520bfc27f8a1685ff3e744cd899911a223d41d88ab0824f1d4433286830cfa04f413b84f300ba495c0938eaf0b26281c50189b913222e841d89232824f02dc1fe812705fe10f46fe42ff9a062582093c0b7024e10f47798b7f073d049e05b819507fa412c13b84f507e2049c0d8839f069217f41068e7521fe395a093c3fd1de10496038811b016a049c3a88125031204f43418277027a01fc1fe82ff071e164c211438f9e2e0ff41adc43d1e21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7409488ff11ea23140488105188d057e013848d09061d1c0af928f15fe06ca0afc15f06422bfc0e9415f88020ff42e9874705d21d2c013815f0a5a078419993a301ca2bfc144831104f507862f5835b0e4a4e8a0afc40107fa174c01383fb013e0c7436581e10e4a057c2db41e18d960784174874b06b73df4199c2cf075d0c763a385ea85d30ba416d840107fe0d7c1ae831d0e450ba6245802b03220ba41c3916885d311ec00e80bd091600ac279872522d10b9e299812e859f30d44aa429b88020fec5d74295931224dc15e896e84d70e7496240ed81da074e01381b388de4e8a0bec17b11ea0d944c3417b86de0d8c47b40ff973a26f2076c6e1004e123423d80ed013e17942f3863315fe096c1fe8309062a02446678bcb04f60a2407d8c0481db009c076846f004e14c4a28809107fa333c37086ff042247f40be8ca908020ffc3668f83179609ac89382611702301449c89371196252c05b832d193a34ea076c6e10dfe08448fe81b303a6009c1fe809d0a561b8437f8211087610041358b810c4e17ac7958aff195202445c0804307e20ff416d82cf175a333c5e58061224e316c1308c050ede24e449b8941127e252c49a81fd016e005419784e105360ecc69d80ff02f603b2135c3890c5632a40488bcb04c224ca0e9c6e10dfe084400e802b025e074c1c4862b0122311c4ad8953020a23320e9c6e128ca074a12ad1c91401074e0e986e10dfe08445c0802b003a04bc0ea8d3b1b36311c57f41d5873a3c8a0e9c6e10dfe08448fe81b382fa2bfa0c4c46f004d05f60488c9282f3284c4e082c31299046e20083ff15fe1c8c14a4071a81e25aa013c47b003a008c08d8179004e188c2f1868900e251140be80a1216234e20bec11b02f2009c3118071288a1b2c344874708f600745e280bd2162516c29f407182f2046c01386230d96178ca2e802d003a08cc344805d0cfa17543a480710916008c01584f302be02dc8b482b51ef22ce40be818907a505f60bc811b004e188c2f1801d00461a249d180a100ba1d1c3bd8071005646b40b586e503a606ca013c47b090622340bc8683004d02d60d89402804f009c12a847b003a008c02e84f32746028405a817d077e1f3c0b2c37d02c905f612a801d0046028403887530a5e05f405b826b138226fc4d9898903aa23e2135c25504b20cc4135899713be285c55e890a84d7095412c833100e21bac450885104d6266c4cc898d11ea1bbc1b9885884d70cc437588a11f2601c43a9825504d62784486836f169d09ae35e83310dd622847c981790236122c1fd802b15560dc410582e9066617540c4818d26864bac1c783b5057a041c47942599296253449b893f11da07567a18abc82fb095400e8023014201c43a98529023605e423d840107f600b411980bd0b6e175435a817d07c60f24217417d92d205f4549895c816b01c408d80272746095400e8023014205cc7bf84f300ba05e423d840107f600b412c80b5017a08cc2db85d50cfa1ad415a896903723fac3a9893302fb4bac833838e816b01c408d8179016a122c01580b7032209ac3a9852f0a5207541f1824706b60cc437588a11f2605f447a88f714d20b9a0bec17d06ca2e7a135c3ff07fa1d341d692cc84b3009c08d825909e602dc14283930741096602e802704aa05e43bd811b08020fec016801d004608cc1cf85d50cfa16dc71182b50e9a0fac368825928764e8a013c11b00e202d4013802300560ff4135923b06f61064248437b823609aca2286d304aa11ec00e802309e64e8c05e80a107063fe2135c68302f109560bc85e3023506260bc811b091600ac21791c103a905e6038848d08f60074011818902f209ac2f882550ea21d3c31a826901420dea203c2c312ad0e5647688f90586242212ac179091a09ac08d86cb080e4f349f785f1031201c423d802309060ff444682550cc20e5420e425588f6120c446805d00460954158830b083b0be45ee93a2880f09ac2f88f9b02f20624038848d091611ec20083fb090600ac1fe8c9105ea2bfc16d83150122174c33082b1019e064c4468ef318ba0d344aa42f5863a0c4c57f426b880e09e404d8189023601c41ff83fd05ea09ac1f486d106361bf217ac11b08020bd41fd86cb0b6e11ec241888d016a0ff42c18aff083333ac21e8cd8880f0bd408d818900e202d420083fb07fa40ec1f486cb0b6e2bdc3aa8577178e2bfc184831504f50fa6841875085eb062408d80710b5e16ac13b827504d60bd41bd875485eb11ec241874b09be4e8a135c75107de072e1898a7882f301c417a8755023605e4365862b288a062414980b703c2046c0bc862b0312072c0388483091a1b2c20083fb0b6e08a41fe83192412198414980b7079a0abc31d8f9b07fe0c4c35986ed07520c6c17a820b288a02d42908247165e038c03f83e306620d6c375826b113e4d044f1435ba8e605f2135c3010d76227c13588bd05861cc450a4247936a270c2b2891a839701c417a811b02f21b2c20083fb0c5616dc11485f11f3606242c480b5091a120c1ad824703964a9c33041cb8eaa091c2b8848b08020ffc01583fd1e52174c18f83150d661c1414980b701b606440e9852107d2072c21e8edf09aa3b821f4c3e307c24d121f1c941129e159448843e1857e0b0c4b943b5927e26cc15e897686b7046c0bc862b0312) (ReplayFast.packedGroup 6 0x11ec20083fb07fe0cdc0b685b70e3642bc3ab8a79003a00ac1f78f03072204a2194c48d09061ccc2ec865a85ff1ccc82b41b588f6120c08084df026f009c1fd8f008203009c1fd85710aee04dc15c8f0108f612341fd83ff0a261b34368862f004e3c1c1fd80271c66008c1fd83ff0a261b3436881e1094a49946b4923508f61234317802707f63b6475e866d007e28044ca8a1316c2043c08080b703690ae601391ba826f009c1fd8577026e3c02158cc1f089104de01383fb0882350c01383fb0aee2e3c1ae850f207e1bb407c852308f610041ff802309063dfc09b824d22720cdc0b685d910fe18ec3998c13056221ec1d490590ea21c8c194828f06550ac6011802b0636054406782b0826f1104246848306be0bfc4f688db06761bac44f88a9117a3e140b18135026e248464386ed057225e40e289f10e6a422217fc441083e282c470833b05fe1baa1aec027091a0fec24183fd0dca1b8c65e928f036633341ae8b8b0aee3304652866b06bf48fc4f5435d87f60ffc34b851303660ff40138cbd08f6120c297816f09be0cc65e1844119810bbe11c82551d7107860f088e68367273c013848d07f6120c37186e1251e27344ea8641199903b601383fb171d009e0768026827b2834321898481db11ec246813d01da06cc17742f9894a467c90c842885eb0af44c042d3a0ce3b4a09ec13d0bc2009a09ec2d301da04f4542802685a711ec241888d01da04f46f4840107fe009c2f285d70eae1d442998527174e0bd436993ad1f061bb417c835d06be26fc4a58a1111ca27b44d58a0b066204e41698fa50756090c7a2435fa88a184c01385e5027a0d7c49d893906ce0d621afc6b7288a184c9af88a110a21c421aecba701da04f44e089e111ce253450b89ef141a26b419a86bb280a04e412182d316a50be60768027091a11ec17c433392924b0c50442f581da009c09e87510bae10041ff82f51f06169c80783cb0e16123424187390cbe0ccc06781db063e0ac2199c0ed027a0ccc1d3835f036213ca199d04126850bd601580ed004e04f43ab8533003a04bc19982f506ba0d94779435d866603b409e802706ba0d961cf87ad07410d76076813d0eae15c421d8de90b123bd41b2883b102e102c1ae8041187a2c9426a8e2c86cb129c266435d88163d840208e1885eb0ccc01580ed004e04f43ab8533003a04bc2b887510bca10ec6f4858907fe0ff48fe82f51de602447de87332096133441d8817081601040218e18866704f407690a685eb03b4246847b0c6a009c1458350827b04f40d9c0270d0606ca09ec0ed091a11ec01382ef027a009c17a8f9f01da0ccc1adc0b706a311ec241888d22610cce368848d080200b400e8a6b0bca08ca17ac13d004e14c4076847b003a120c01582f50da20eb409490910642510c8ec80bd111a11bc5e24321891a10041c582f114d50bd6076802708f61234177c62f0365072e1c892c482c30cec0f58160827b04f43a2813d078a0bbc0e5836107de0c3c17a42d785ae23fa17ac3ff07fa44b216bcd9b118a041447a41cb85ea03b40e5847b004e10ec246801d0906223423781b301ca18bc16b94030b123adc7698ef3103a34f218ec26115f50bd609e83c505de074c07681cb08f6009c24682e905f10bbe07681cb004e04f41e2848d08f61f3c17782f505f318d40d942f5803a00ac781839102610bbe013809d027a0f143e7834503961b8423d83ff090605d444681b3062e039414590ae85d30e4479141e191c6185c46f41b388f6120c44681b283971d0c09ec13d004e13640e581b283a70074015812f03a6413a0e5c02708de00ac09e80ed004e1364299801d091a11ec3a686350c5e169c0e58f03025e120c2eb865b0bca15c41fe80e50a4e02dc1458351056607846cd8e411a2238ec554919e83c3242c47688c5121e23d4479890107761fd209ec02701da07843a7846f0279091e187905e82cb11ec00e816483c303b426d874e83a700740159020839b242c47c88f502fa3e72076c0ed08d2009a0d4c9bb06ca269a0c4c90911da0afc47940ed81da074a07fcd7902fa091a076c68301fe03b43aa817b8e4a0bd40bd945715fd05ee18483ee82bf0734981411ba0023dea07fc02b023603fc013815f07321b3c2968533003a04ac17c831105fa0b6457f802302f633446b480e282f700ac08d80ff004e057c1cc86cf0a5a14cc00e812b05f20c4416c817a823703fc0af82d9153202dc0c4831105de046a0c4c0ff02be02dc1cc87471eba0b648ec93bf02f72bfc279415f804e03fc0af802b0a660074296812b08f602f4367848b02f60be418882110e0a06440d488f082f7057c00e847b1bd9057e07f839b0e8e074c16c848d08f62bfc31983110b564f1207fc0270a66007401580ff0a5a04bc0ea802703121d1c246847b02f617940af417b87f6009c21d8401279a05ec2c486cb0b6e1c6c2c1903f1936010c6408ff119d505ee246847b02bf18cc9d140ff804e14cc3a5815f01fe1c1429688ff11ea23e446286c902f63f047c988a1239a242a07fc027003a00ac094852d1b36389c013802b003a04a42968d9b1c82009c015801d025214b46cd815f0e0a1d2c076874701fe19b438d8e4681ff366c50a8995137a03fc47189dd0d9207a45bc415f804e0074015815f0a6604a429681e11b36024462341e18056)) (q (ReplayFast.packedGroup 6 0x59c1ff83fd020e007c290807102f20cec37588a110a204041af80ed0dca14a409a80830246078c47c89891532255a091c31b0e961d141238361024623d4486890f1e06507c377871282470ba41c689528107009c1fd83fd1d1a3a3c0b4844113ba238c79b935c80e305e41ff83fd004e059c083801f0a420c7c5b385290dca0d7c076810108020fec00e8023014217c42f992091e56048c31d813501ca01c4463891f1222020c7d38913020602dc475407180e2059447188d911d2232c18083bd0586227c46a88bd0e96497c473416580e2039419d81dd03c61bac44f88a1117a3e4c0b28247072a26f449d80b7080d0596072848d091610041ff83610e461d440b2870d207e4eb435a8189016e23d47e088fe831325b44b583bd24bd05e61ff83fd004e059c083801f0a422d9c29486e506be03b408083fb003a008c49588e502f202844a580831a3607740f181c301ca242c4df8d130362091a0bcc8e514220c6c0b481dd03c6242c4df81d305d225a20b4c027091a11ec1fd83ff1d1e39fc336866b1d263a5457f862f06523ef2091ce8d26a63a3a00fc02706be041c00f91ba80e3009c1fd83fd1a5e3b5c2208ed4803f059c00f8745020214ec20083fd013617c4795807120ce06ca038c1010a76026c9dc816f02e601c4369822f05f501c61fe8401003e040429d809b0be23cac0b387450e7a0d7c03881b3090603fc3d180b704b101c6038836107fa100400f81010a76026c2f88f2b02ce009c3a2873d0dc20d7c07683fb07a246b4a1b87390dda06cc0bc829501fe25244a5922921dd03fe1f082f5137901c61fe8401003e040429d809b0be23cac01393b902de05ac03f81670e8a1cf424583fb0056383c0388f2304b203fc240936901aa06440c683cb03b503fe0c4890d12164b0452b407180e20b4a00fc1010a7603fc04d8f9b020214ec07f816f02e6026c00f835f01da059c20083ff15fe1c8c2f98a91004e1d2c24583fb00561b2c14d8d7904164f340ea819126d2073207fc01f020214ec1af80ed02ce041c20083ff01fe05c40b48123038a1c8c36581c5004e2bfc0b883fd07f61d2c245802b0b4a35e4134922d032247649b488f084d304741678233816e03920e2c02707f60ff41988cbc824712342418123251e0d7c076848d0906048c33091a101c503fe1af801f020214ec076848b04d203fc187831b02860714417938c838b009c24583fb005606349b481c481ff041c1fe83fb06be009c0b380ed020214ec00f82690b4a1d2c246802d003a120c0ba92d506220c341a085f315fe482414d86cb0cc208cc27381d501fd09a620083ff0e460aec114c31102e9007e1af8107003e0ae20e2c8eb12021594487401f8ea2040429d835f01da0074011809b1f3617c49dc8589003e172c82c8bfc803f009c1fd8f09004e1d440b5801f02ce0d7c2b883fb04d20d840d98f010cd628444ca8a1514261bbc26a90ee8367009c1fd8ed882cf04045a24107820227144e886bb139e041c0d9835f0dce03b444f903f117a1bb40b391eb0e0a27544cf81c5076e25d4657873082cf273c013848d08f60fec4e981670c5e272c30b8f0682cf274c083840107f6059c2db8959041604044e289d10d7608a4117893d13160ce460c8abd24c626c447e80f905d1059e08381b306be03b481f86ed020227144e886bb0dce228442886130e21041e4e886b50dce228442488a710ba1ad40d98101138a009c08380f90a021a4c195816713a50cae34c86b50d3e009c200801d07fe00ac3658aff0e4608444e581310b36082c7908958820f0d7c4e7869f036604044e2802707f60cac57f81071c6a38c43368e20865722844248101138a009c4e9832b02cd041e34c869f08020ffc3918211020d0cae453885d02022714195836106ba041e4c5810711fa3c8c4ac435d93a61ad44e780270da6272c30b859d04164c042f9432b804e04044e988a10d6a1a344e24101804e123423d83fb0202273c19586b50d9a1b4436a850f13a6274431789cb13160cbc3748617114e228471a885d10a216742cb82e30d1e1c4a195c35f01da0d74195903e86bf11ec24193d8865704044e7835d004e0fec35586ed065615dc29789d11d223c0446b836513a61adca0288a110a20d7c3884365804e10041fd83ff0e961c8c4d88d5f1ddd0cae3558101139e0d74013847b07f6120c26f8f0106562bfc783835f8cda3b62195c02707f60bfc0dacf090cd63b620b0c1c72541040601383fd07f63bec23d8483020214bc26f802707f606d45c785f30da217c423d84830a5e137c1fe835d08020fec1ff903f02c24824794831f061a0c64888832b02de144a195d03f091610041ff8023090600ac0ba811f01c6034c6268bdf0322152c7c1874e836b11ec24181010a5e137c04d82b882c310041ff84830e660bfc43f87231f6a1d52080c47b0906040426f82b908f6120c08084df004e0fec00e802301424a5413c8161036a2e3c195849283cb0ba43ab41b586ba0ffc1fe8123036a148418b831b057651441f78754836b0ffc1fe82ff074a40fa0b0c01d00460284080847b036a09c413c8027252a01fc24683fb0d3e1ad436686d10daa1d5c3a7862f0bd20f1479893c3026a0794783875708f6123431781e1246a072c0b084c90c2e27ea0b0c9f7142226540b0890886570d74287903f0046) (q (ReplayFast.packedGroup 6 0x48d4309828f0cca48d400f8027091a0fec2418225020203b4914928f0cb63e5c399903f0dae420c5424101803e13643a78757078a420a04fc0270202284450086b90af2027c2cd8845271d027e08085b90bd6040404192350046184c10581b3052e02dc4848a13003e10ec01383fb04b6027c81d83e9020e1d5c1ea8eef1a86092c16641079426284400f85330e8a07844de8a85155e2772080c01f09b619f401181b3003e10ec01383fb07fa3c247778f011d220f740e58cb481fb11bc00f40838046009c1fd8eef165e04040bc870f0046184c2dc801f08760ff407e81490bce1cec3a48083020e128c65a84cf07b60f5c41d88411fbe402430d861f058e17ec431886910de227c461926b0e6228620a4c01f004e284450089670af21ae4373889f114e21a442e8863044e166c4a482450416027c7ae89811e422b8432e814881fb009c24683fb09063304782867d0cb61ccc39f900f042203f44de410182f21c3c0be8101003e10ec3f7417d82f2008c30985b9142228044b385790bd61ae40138f5d132a4734453885d0772166a0bcc02708f60fec24181790c7622349144179804e0fec5979229003e19942dc80230bd62cbc04f8189091a120c32d87330cbe1cfc108802709160fec01580e501c6033c807819326d241940bc82cf1ddd05e605b817d1f59059e23d8483038905260be83688047184c23d840107fe120c011814902ce05e40c48723038b22340764189804e12341fd8483251e33320bcc669004e10041fd83ff194a32a43914167804e0d84245802b1422259c1cc839d070e26544848191165603e49154149804e10041fd83ff0ef6332439140238b72007c0b3820b0046179c0c481790106041c0e481d3003e179c1058613066a071444f8869117a05244a2894d126a089c11f83030cae497c4a741498cca090c43185bf0bf218640a48874839316e40b3820b004605e400f85e71406252c50b89690b22218ca27886b072e0e04428890b039226aa083c1cd020e252a0e6c1cd03a726e4439893a839b091415e8335128a49ac604822682f305e40e5c02707f60a8476c41c5a7d64e6437441798b72059c10580230cca184c0e2817903960ff401383fb003e136c77c820b087635b48c680d50fa635043b88f4e8397009c1fd801f09b619946d38f6d04c211bc6a041798c7605e20e2c1c5003e136c01383fb1dad071631d866502f1062600f85b902ce082c01185e709b6199401383fb0e8619f40e2818901063b5c323817982f2072c41d418987aa009c1fd81cd1e0a05e441d884120e6402492082c9059a09840c441cd87aa191c16487db03971f448c641c586c225b41c581d88313009c1fd8dad1a8e03547b54179803e10ec01383fb07fa4dec26784a51dfd008e91a801f08020ffc011817906fa1d5c3a88f830a5a1b5a0bcd235004617ac00f809f0c261234245847b090600ac0bc81cb15c2064432f888d06c2009c1fd80e3245228444848995160a1f9a0bcc01f0eae0e8426c8232804717ac00f809f2076122c011848300560e2c19f839707021d5c13d819109b20c7c12480e303ae034a0b3c3610b72007c013848d07f6120c0b39235031217ac04f8eab02f20e2c19f875704f613641248ebb0cbe19b475f82a1130106260b3923506c216e42f5822502f3508c50b8f9d1331059e01383fb02f23aac0b3867d05423afa0bcc02d003e179c00e8237050a05a61a8801e82cf007c26d86650dba10ec01383fb07fa3ae46448ebb1d5619f42528ebf099e16ec2de883b108220e47ef9009110a207c6ab8d6f05924cb485186bf0762166c42f87ed00d214642134165804e0fec7834137891a11ec9ed41358bc218d2038c0270e4a0fec6588cb315fd007e00f868900e204da091cbfb0edd01c609184c501ca13140918027237601c42b9801f13921d1c3a0874d13a627444ea89b10dde0f941b98959016e23f2091c01f00e21a241fe80270cfa412c1fd86831e0e048c77c8ed51dfe15cc942883b107241cc3e8878514fe37cc06a8ac11b49048e00f80710d1204dc00f866525ee20e43c29171003e199497b883b20e60594091813482cb009c1fd816381aa37da09ac02707f636a2091d241200e009c1fd80231d7a0cdc7194107857a26fa081c5f70c221862080c689026d020e01383fb0cfa3b6a038c3fb004e3a4200fc02707f600741ff802307fa0404083816706be03b400f86e50a52148409a8179024601c468d8083014101c60138167003e120c5b3802300e2034c080852902f2040c44f86d907fe0ff4290813507f6330c6fb81c7118e245476c833b05460a943f64123804e469a038c107004e0d7c8d38101020e059c00f852902f2040c453882b004e01c4224410386021bac19d88d880e30404083835f02ce03b400f86e50a520ffc1fe8521026a05e4038808316ce0074015810311c6236446386bb0602227c45088bd10a2048c46a81df118a058c097816502d202dc46641699f7e23320b2c02b003a2d0c4664163918e077c46288cd016e3c8c82081b682471d2c3a2824711ce23a41b086ef077a1c4c333873082070404083835f02ce03b400f86e50a520ffc1fe8521026a05e4038808316ce0cec37588a91f0a058c07c8103123e07740f188ff13660ba44ad410381f205e400f8b670d76040c082812311d6245c54c89128247) (ReplayFast.packedGroup 6 0x406a87651b2501a60118a0b013a283435b802d003e179c4a383390db2009c1fd84db0cca10ec1fe809f07aa1d0c5078efb1e02330c25284cf108220e4804881f059210a43748241077601a48f1409f8046282c04e8a0d0d6e00b44b1801f0bce251c4dd82bd12fe027c15b89a706ce123a04fc02313762834505801f141e1d4c1d8853311c2027c0f4837324a1027e00f853311c2258c26d86650876009c1fd83fd120e02dc7c4892703c63a3c74693391af50276016802312c6282c00f85e7128e0ce42f0873b0e921d1c4ff8a0f13ea4d844558811013a09ac483409d93760ec40f6925b07ce06a415e865d12fd00b6011801f013a00b42ef8962805b0274011801f005a175c4b1402d813a00b491a8164805b02749df85eb01da00740168237003e10041ff83fd01fa0b6410886cf25ae1c8c37687051f02027c18683410a5a174c466895b12d225b44ab863b26ba26bc43840fd813a00740168237004e0fec5c08ebc81db00740168237004e10041fd83fd0dfe1cfc795821120ce2e04755409d965e008c00f843b004e0fec1fe809d01da03f40808efd1a8a4e940308821104e41cc3bb90271b5602dc07f8e3522be3a4a098d3a51d2e409a080c3fb07fa03b404e8023004e0404098866d1da904c600f802707f600b400e83fd1412177c2eb82ee82030fec00f80fd01da02740118027005a00740808839103e4e94697866d1412177c2eb823904aa349a080c0ed094a007c21d84cf0cda06ca076c023004e0fec0768da701fa0402076c09d004603f405b802707f63a3c1fe8ef9003e10ec00e802b1a82018409888270eee457c0768e3082630fec01383fd1df2007c21d85988203009c1fd81011a8102760b2809d07fa009c1fd8ef90046007c21d801d005603f46a080610202369c05b813125be209441390090eee1e3c09a809f0a6614b4747812b22be38c209ac3fd004e0fec77c848d07aa0cf41c58ed7115a1a546fa8f0511260fba098c3fd004e0fec2568ef882030ff401383fb1df2007c21d90270ef2207c2cc409d803e11bc0728165288a008c00f843b004e0fec1fe80b7013a3b543368a111402282448486b90bbe252431c846f114e34fc42e82611d72166c14285f90afa3bb425184cf10763f7c3e893e50c35027607e809d0365027e16c94670ead02762528023003e10ec01383fb0cda28445008a0916da133c36c86390bbe2efc41c889f1292207c19c842900d601a43f68d1b07520f6478189bc8047040404f801f091a11ec09a8683013e0274246847b08020ffc31786d3045e04c49d686ed0292510c19e87511f0604dc50989bd13520d9c0114137803e027c013809d0292510c19e875709b211ec246862f045e04c49d687510e660ff482585710dda10ec1fd8169027a3bcc75a8137016e2ddc6cf413d813a11ec246809f0c5e08bc09893ad004e0524a21833d0ea21ccc20086d307fe3e0c1fd848b005605dc0c991ff019e3c242dc8643027a25c41b3897282ef027c04e814928860cf4200847b091a18bc36983ff0ea23e0c0b48177016e06ea0bbc8f911ee0d9c4864169813a11ec246809f0c5e08bc0a49443067a1b4c00f875706820bf400e802b032a14b40954149813a11ec246809f0c5e08bc09893ad0dda007c36982d9004e0074015836107160e5ca0190470eae14cc09b816902561f8a011c09f004628445098359137904de04f8023121623e41ac890c826311ec246862f0da60c446f4944306423e3204fc09d05b216e4080872515fe0c449a486830b5604dc7ae85ea813b040404e809f02621c94341816715fe515c6be4131803e0074015852d05cd027e04f8131029105a6296801e8293027407c8023004e25a44a9896b0d7a05248e68b2b114e22841b0940f182a21747c982eb041605a4705896082d30fec3538ac68293007c246847b026b04d409b409d82021a0c080809f004e11ec1fd83ff013a30fc62090af026302dc0b4409d8202027c00f848d08f602741ad8634820f007c296801f0a66009c0838999132e23444c693fd26ba228442488510e221a4427d4107820e277c4f086bd239a228442887190e220dc437789b30e8a278a083c01f0a661b2408288e7003e14cc05b8f2305d206dc1b0838511aa05dca0e88d2813b027ca2981010e4a1c8438d847b090606f405b895312b6041404e88cc8203008c0b2409f813e03fe00f801d005603b609885310251027e04f802707f638ca04fc3fb0046009c783808387f60ffc3418083013e144c246847b0d9a1b44317409f9b360b5a041c47b0906020c38d8721013b223400f809d004e0fec5c7903f064608a2041c01f013a14cc341848d08f618d43ab874f078a2cbc072828b0f9d008e00f80230bc2008c309801f08020fec0418a1112ce51144ca832f239a22847c9809f053616dc50986d113ba03b47eb8b2b169e238c07c89090a660792076ca13132a0d841ba8f211211027e2dc86130046020c5088967288a027c4a48243132a473445387cb113e22f4434832f0b12082c2d78f9d0666099c03f80ed0e1e187c43e87e1020226f407f836328c504062dc83d50e7e0b2450a936527da1a3c2df40ed932a007c20083ff14260dac1ba89a912123e0c05b92f50e9d027e2f2801e81072cbc01383fb1db2009c1fd866d1e01008e2dc80230106027c33285eb0cca)))) (q (q (ReplayFast.packedGroup 6 0x3d4467f406f80de3a6208dc4c501c101be0378e85044e04dc112814b03123474232806d009619b4048829b15b209dc2d8860f04de35a419b904d0a5e11f423f930b04ca17bc87d8bfd0ca6408c0e883c910c21c34057870f02361e0214dc227026e08940a581891a3a39e4920878120124004336846509860244640829b1ffa19f495885e904b617141638b3121f50a6e33687fa83971194036804b0986029487b816f0a1a4e840b68f7f08fe09c42f185d9251e3e5c29d8325213e053a0c4c227026e062468e414b829601be26281cb01c1007600e806e852b0074310414f803a053a147c01d1ebd046600e811884d7007480a4269803a1c0a10fc01d043d087600e8494822b007408a4203803a0872017c01d005d052e0a58e8483530074233804b04ee02842d892f30232080c102928c829704dc113822502963474232806d035216c413b83370bde16e475384a507ea385401c87aa83533a9c5618e7882970894113813704d201b40d484a508ca44947438ea90296119489285b104ee0cdc70b85ef007217fa0d4c1a922423aa45618e7a84d3129468f8d191a4219ac5618d17224a10ec9fc80392206342a12cc4670b6228ea12bc25b04e209e4163908f219109562329124844f089c11282551d2106ae3e88fdf1ef62da48e99277053a06aa12ac613098a0174635866d1506374a128c66d27f1089e7528225026e3474113843d1d21057600e889300da0294023815d17ba162484485e901de46d20aec01d008e01b44498bdd04b642240ae8216844f089c748424b850e4b6a113c24b044e182433284a5012232043af92931fde2a0c2c484f50ae23764449846f277209c4a1d424b807a1d92122c2870b5618c2120c2770b5619dc9dc423f907608ee83987d1158108e613b82338b5646fa117c4c5045307940704227894a00f47538b511d0908960e58d80842309dc9dc41e580da0cda0f0cfcf2155072625581c883b710f40ebd1cb244a4dea0eac5b91ad505de21e817683a7314c8cc83550e3a39c20e5ce850396074c0eb8e991d4a313c21d88830b6207520e5c17b098a038c0e5912103ae076c74c41dd808a06b4078816f282247fc8a441db9d2210f440a843d0cee11dc2378e790086102c2c488ad0f12208c861927e839705ec26280e32242072a0ecc83b10721f443c2939683af05ec6ec41d5817239e20e9c17b1d323a446ec817f1d4907362c48102839705ec9fb8e991d22376475381c9a00a489487c41c5803a3f7488c41b3910250520d4d1211d0d06268908ea482fb4ca43eb90f882f704dc06a8d1c82f31b8c2434177902a4e520b4c4a508820fd444b8b6d277a334c981883b0af2163c43190d710d6138c2a2885482cf492c5b6883b10723f7c3e8881f0bfa3dec7a390d725c249d437986bf0af213920a4c4410ec9021e04386010f9904de74c81370292059a098d13527f204c412d86650b7231520b3ce851d4a492c41d9073204e36020a4c1371d320524742803504c24c0c3368ea482933a6409b814902ce4e1473941679d3204dc0a481690cda059a0b4c14902ce225c41d8fdf08c61fec4414167a70a39ea0a5c66d0cd63aa20a4c4a5098a3a947488e8500ba492c9c98dd8826f3a6409b81491b023a140998ab71cf1052609b86131d3201842208e911b023a148b0914d02661de48399135159a4a4a09bd11b026e3a640a486090cee052a0b2c6770c12130c636865f055a1cbc98c8538829700d410584a5088201fc7488e851ea21dbc3b68771102e207c41e840b08124e9493a919f0b1213d489585b90a2a15c46ec84c3054e14e432f82492631052623b8e78826f446c09b8e98827b08dc9f785850bd504de25284411d223a9c74290f90cd620ec420883919da221440f860305422c7209ac66b0219044e29f80fd0a790436150826105a9041e32c8cde82031b5419f82fa81ff28840f381e303be288a07ec6d11f6d03b617194492511027e00e80f1009a35dc0c68ccb03b647fc0a1814b229e0bdc094409d8bee19a461c40838226000c0864071a44a29fa034d02f01c100b600e825104ae00ba015c4411e9d009e5b187568047113c95f401f88a24afa00ec01f091a11ec016802b003a008c2eb862e80471a0c016401d80560074016823b005a1a0c0118a0b003a26ec19a802b141a1adc0168613091a11ec3178de90ea21ba44508851004e4eb4376870b26621c4a013c023141600744dd8335004e00ac50686b7003e14cc470852713d21ba4450884913262a8c29689da80570074016802300e200ac4dd806905b20b6c4c98363134d01a6011802b00d227d4016872115fe47ac3728a0f0aae27a2034c02d004e007c1fd84d9171e332457f402b805a1b8c015401d803a05ec016402b82ce2bfa00ec01d08f6123401687430c5e00ac01686130046007c20083ff0b4e175c7c18a0b141a264c4d386f506d643ba00ec02d003e00742999382803b00b4309848d08f6007407c86830c6a1d3c015810701050076016801d0d0600ae19e848d08f618d41c59442803b00b400f801d0d0614b43a7401d805a123423d801d005604bc7f283fb004e388400f846f005a008c00f802707f6343c2d585e50bae386c1308946805b007c01685db004e0fec016801f09b61994011843b07fa01a476a8ed7094a2db42678d2f1072207c93f84291bce) (ReplayFast.packedGroup 6 0x6460c88ed882af15cc04381571ddd0b9e02e8f0685b3064473142d7841601bc2b980d51aaa021c9c28f088353029403681a885ab02343e8815f000a2bd2169cca32742358a15bc66b1b210a0e55b8da884af0a445c141d789ea020a0c8c573010d063e60b92f682ff15cc0ab408780c211042528037233e0be461b883b1072056440b881f25c6102c21684268057021c015818f20c605fa0c7c17f010e00ac252806f098a356c0c88cff00ba36a40c78c1108ce012c04884c31b3219b4036806f098a314c0e58573250a2104804825703ae407c0b5817323421dcc8478ff50cfa1f5212bc5731ac635c46cc883f2509063e6de8d8d031e36620ebc06d04ad063e33684a526522b441508f650b72063c43a825b1e9216246b541919b1a11049178061088220f43b88c5b1b3105fe043802b1b7505de23a8bec805700ac03781d7032205dc0bf849f209a011404880b905a6199c77585fd03fa162424f806707ea32b48b891f70f0e397c8cc8c531fbe1f447ee87330c3a0a0c38783490e1905fe24f904d0b123ac403384a50cda088a0bbc19102fe0adc0bb8ed885a7019c7ad42b7a3de3af20bfc0b902fe3af20c8c0911d9a0a8c24f8467209a064477440ed807e03b20c8c58919e2019c25283f503fa227414f87870f761f4413e83492882391c01f9221287e00547368ef501ce3f740d881908547019c783829d887a3e1a0eac58903a9075e015806f03ae0a7415b82a28577003c94442b7856e03546f542b7893e41342c484a528350a8e0eb8163087a2f820ebc0d51c0d071660b8bb8805701bc01581d7038903b60d280ec84e7056487841d78546393c69a41c580ce0adc69540b38882075a015c0b300de0aec037802b1a6a34146a18d530cda4bdc41d87a700a2127c051806f0122305c6aa84c317ae118c8c184151a2207148d18d148057110413980610882457c0158e2723ce3b62167c441245d0aee6958ebd1d9a127c758866d1946460c70f415f8542474a09bc6070fe102ce037843d026e18ec05984c500ba10f46958eb11bc63b3401b866d02bd04de262805d026e10f4059d033098a017470380b31bd50ae600c9200856f11047c342a7806e3fc2151c44100c23e1a132cd052702371a0c4c299255105562e2860a826f3b3c75881c91bc5021e043813700de055489081891b51089615f8b3e835f41b4017418981aa448476c8df70ae606247198bbb1dde069406041899bee3b647ed818901823bba0c4cebd1fb637dc9b481dd23ea0d240fe81c721b9055633b81551b5233fc6c68d9908c616a4015876d103e430c9d241558cee446c0aa417d8bd246cc01741558c12350c76c8ebd088200ac3ba876d2012207c9d285b902aa2eec7774155806a09841ee82c50532197c2618f271bed04de0438137224236a48908f091db23af406a87df1bed052e5fd8786826f021c26280e522363b6475e8f09026a350a043c06f010e04dc0a58d8d087a05548198d5a82ab10f49178c11008611bc33b8609087a024441d88390f4e205c419840b081216242ca858d02aa358c8d18d7102fa0594392862f08fa224c18280f3039e45aca17417d9ac611bc60d81bd1b460b8c5529301277105962c4863082ab13d40528c0b181e12941fa80f902fa35c42a488310fe1052e0a580d5087a05548198dea82ab035421e8155245e010c25086770c1210f4252883b1072200440b878508161624a0390fd0e1e0a2c8bc8dc704ca37c20aac0d502de47bc7ed8043087a37c41ee93af1fb637c433b86091002205c20584090b1213d4a03931f0e1e1e546e7414b887a03548198de2826f021c037814b087a09cc09b414b80de05540a581af008610f42528d351c4e01840c481590ede1db461b92b7102e1e1440f85710b12102485093a524ea13d46f585b90a2a05920d7c43d245e010c33b84a10c1210f441d883d1002205c3b8840b1ea2162468890fd280e0a2c38782650449052e21e8273029505560aa8037008634aa0aac06f035e055469a41af835e10f491786771fb603e42508609087a12941fa883b108220e441e881720121e1440f8771081610241128f510b1216542c683dd17aa2f444568d0509860a3c2a087f10c0e1f3421285b90cbe0a6483d85ea835f34ac0aac67725f5021e043815500860a8a0bec06d17ba09c4237816d02de011c078812f025600bc0d792f91f01055604382a3094a0a9c0aa817d1b31055621e806f056e0554865846f1c4e32b4250843d00de024415c8665277217a413c82710ba61ab434d90af05f60a2c76981a505c602dc55242b9a7ba20e43c280d5239637aa15bc43d245e05bc21e883b10721f4440b8785081213d498f93291cbe03545da8dea854f01bc0438dbd087a03548198e08854736347678eb103920a7606a8de2810f12940378087006e010c0208d231a5a343467d866b21f23f6c4208d25053740246c8408780de021c9b8822684cb0f740d29430844f35543358d34841f36643358dbc810f10f49ee883b107a1f443b88137010e3f6c0a5820f031301847a8915f1c4d021e9ee883b0fa20624043820f9aaa4ca469a4087887a12949de858d27ba20f43b88839103e334c36283f500c23d4498192751956329c775820f010d08967698f511a7906269ee884120123b3c7588d911d6d052e6958e1f02b24b2a09bcd991b1a)) (q (ReplayFast.packedGroup 6 0x21c54184c5032208e40154241848200aa0e4c245005507062bc9386826f151409b416384b629520a8c69d259901ae39591f88057106c015806b029310f420d916120e620ec099d22f00dd01ae20d802b026601ac77581331d6204cc0b18151038200ec77484630b5234d42208061029219948ca913483832f342208d3482c704cc75881510266106c037912102c63ba20b4c3d50ead058e920866727a1054676c813383920544561813300d63c220adc71b0ea104ce0e48151158607240a8806b0266448478e841b00de4904839883b17b104ce0998d5482a33af40e4806b1d9e054433580f502d234aa0a8c5f70cd6129420d806f0ae64b945b0858900724e8470f41318aa62ee2035c1311db207040e4813104ca01ac6fb41118b120c12035c46f03021294262841b00de02442b98ebd1992331c661803b24822d843c087790efa41cc7f682e70f821d8479c881f10661e5c41d86090cee4bdc449829b00d613d40ae8e332346398c088847517da439c2c48299060a073c3b9411183fa11bc33b94370c12224c8d68833103e00ec03684c30c760fd43cd86070c0a056c63686610b72171414c827d0692033c0a8856708560edc004873102220fdc45f82e510a905461fa851508420544073911c82a3054466d85a70609056e2379437235a01b41fa872b0ad6159c0df851508421dcc88e865901ce49bc0a8908880d733242378677286e182444991ad0f2e330c6638ebd098618ec29d8515284a057471981fd01d2058c63686610b720a64215827d21ce002403586fb08ea0a0c1db8731117e23043fc879124c2056c5ab41638e5609e42b68475037e058c873429b88de3af401d8cc902ba1faa141c06d08de15ac2b381bf0a2a1dcc811943d0a7509e6237867d286e1cac39b8567235a300a132ced91d7a04cc6a1422784b60b0c98980a083971abc7f941318392070409880910396118c6568deb044e3ba20e5c1c1039204c4048846308360994890804b02d249043bc90731e7220ec0378e0719e2072c6298e4700da33c404892f7234619947368893286e2ff4844906d003909960e081c90262024423182650266354c5eb82271a0909962318ecd1936378c113c6090cee04ec24e85a910360294261820e8263089c098804b1952118c0c084a5098a106c6f5806d039601bc2b98cad1d62389c629803b2482068c9e787810ef219943b08f392346224c72f943717fa09e4844908f003a1dac3b94131894a3ac469a803b088201840984227894a106c113826500762d84136c57300dd0996252841b00de02446f181cb1c3e08c601c857316c1089e336841b044e4904839883b25ee01ba113cd2b094a11040188250841f09a420a90fb00360552102cc130d65072620d802a838308140e08067017e12940e48ebd24821de43c291f5018507260e48eb124821de43c2841b22e201ba0e4c1c9224212945ed8ecc840b06046cc81c1030236a46c69121017236ea0f0d0890571076e0a3802e839322bc92041c1898a060405f80de837312945ed41a990061e320c8c2e71c0d060605480878836021a0b4d1211d99059e03381e082af07041a6819b030102ce143934c810f00ac04380b3023600ac04380b3098a055c13b824100ba36a42d8903c82c70a643b941578056021c059806f0122055c3098cff098a3664336805d194636a49d38d6282af33fc0ab82cf19fd055e6dd86770c12018426180a50c1e304441c883d103e1dc49d28b0b0b72358c32d8aa91b52444c89f85090a22438a059c06f0166055c9c29033087610f42208d431db209dc03384a50cda15841114157a70a055c21e8441037237da0abc0b302ae058c13b80d51bd619b49ee883b1fbe2f9c7a341578c7612941fa8157198e330c6a18ed90cda059a0abc613098a01746188c2d1a0a37ac01b866d02d102ce03780b3270a11dc15140b3816611dc70340b3a70a11dc6688f06810f00ac0438157023601bc9c28191035202cc0ed8ed904ee199c03384a5200a0aa43c6888509ee16e41188d6a8167076c0598d428353019c14e8f08832337dc704819104ee37ac21e937b1082402441d87d11fbe199c02782b702be3d1c6f881fb0b122fd20c8c43d26f620f43b888391076205c2fb83f51a0a099403092e3256a13d40a9931f0eba373a0abc0870056055c0c88ab71b750646015808702ae36f46ad8da9039236620abd38500de055c1518e0682af013c03784c50512456407185ab032a09dc136823710ee08142e98157032237dc033857318c6198a0c8c43d206612941fa8deb21f2180c42088390eba40246e782b7036237c20abce091e123bac456878510724f74332926e810f00ac043806f098a36f42b98d99041e055c309907100ba20ec6d480570b620b4c67f846700da06a413b92f30142358c27a815305a9055e6dd82831b7616ac2b9919f108240246c88da3050e18c2043d385010e184c03784c502ae199c02e92f71076210441c8885103e06440dcc0d51a85064676c8667094a0fd42209275054218f486b4157898a0174784408785ae01bc0439385098a12941fa82e722b203546a182271a6a180c21e90f90ae64c3c4208547201234546c881b11a79021e9c284c504160b9c14491590b5606440ab81b9036215cc3358441010e134c777829b108106e631881b882af3f6c0d6815705b1) (q (ReplayFast.packedGroup 6 0x130c947846f17ba05b412d8f330b1204fc32f91f901a646cc1e881da827f01b40b68047014a09ac8d080ef02f903a6074802b1dc604fc6da84771d8e057470081571a9e019c0158b291e7a3d44780415780563a7c0ae8e0100ce12c423b8ec71fb63bcc44e829f03fa1e1c3d387d102ae09f4734834903b905760158fdb1de6130c74f80d51a9e057488d8f0082bb00ac23b8ec704c201841ee86770c1210fc7a887750eda402440f82c50532445c32f413f80563b8c074813f1c0200ac8aa91031e0104fe0158ee301d20294261813f1a9e00ac6758ce70cee1824309863b02ba3b1c30781671e0210fc8b080fb229a4a4c3bc825d0d8a067a0b3c49d1036444c13485b482bb00c4030802b224e3c0424e80550b52105421d8fe6827f00ac074813f03ca3b1a09fc0e900564484780803d24821e043e08ceb19ce19dc304820b08de0572082c25f07be0b12074c02b01d23c0433b860910362adc519816701521aba074c02b1dc6059c07491551c0103a60b3802b1c8200e477186130c7603a46a78061087e449c05680fb229a4a4c3bc825d09f2207c56540e982ce00ac72080e91cd2067493887791e72468c74f40e982ce00ac77180a919ce33ac7208e9f03923b1c803877910661e043b087c108de1df403684c3014a00e46728ce90cee182430981fd045e0a6432f91f901a606ac2e583d1211e16248d6822b064e2a1ca1f821901d20a3c14a813f09f204143168a3f10a21c62117cce719d6072476381fd08de01b426186770c12439c13e847308ea0d2411581930cbe47e406985cb0e560f440df806b235a15bc2b89314832711bc15782ad235a033c0c9422b99d6339c23e854f0a9a3ef440241e1a1122ff20e4c6770c1216ac13b804904de01b42378bff0355064ea1781e1032506ae261928f0ee6073c0e88304835309dc9f7419f903e2fc42cc4167805606a47718e411b6a11dc76381671a9e067c5948f00833f00ac23b8ec702ce06ac6a74167805601140e48e6901d6059c0ca819f28063bca0e4c045005611dc7638ceb19ce019c33b8609016a3a7c7799167038e0f740d282e30f0e1e2c06088010f6a15c41bc81f10e1e054c237940720ae4a5429f859f0e6603f20d5c43f26d506a633b860900563b8c7208db51c0211dc763911b007e3c0406a8d4f087e3d44130876f0f76205c8a0803f094218cc14581fd218a3bca035c4c3037e033c035856a830306a444e4149815221843e241318d521a6428940f5814e03c401740c99856197a043c0372252102a015c087019200c407a80ad0cca00ac0a485b1010e03240308441094a04c207ac08701ea0322098c7790efa207c3b88c4325bd03260158149274e06ac04380c91a2200e40e48d550cce17dc69a80ad20261e043b08087039212941fa8131030106ae0158149274e08ac3c09001094a00ac04380c9039208bc41d81ab087605242d8860f06ae2f4c69a8bd70cda4a1487d8f7b0ae21c3c17f422b819208ac043422fa0e608ae9098d10835703240d5907310764a440e4866d1a69072601580c902922adc6a941ab8192021c20d81ab015e3c7c03741ab8456021c0e480ad242600141178239019234d41b08087094a19b494881ab107508e60a480c9010e00ac0cc93e91a2908be064808708363c94037422b8192354c01580870192052490985b31a2107260578086826304c40dcc36d24cd060633380870056082c25283f5047604c415087db1076220485184f7058e4cb416490710b7a099c0f68f9124b505260a48087030200c422084c5094a485c7f64181829203246a141498292021a064c02b0192060411741b3832a05bc0d98eef02de312438041b388ca143480d82651ffa08ac15c40c9810e106c12282a31c4e0914043841b054606e40158239039219b412280870302129412a85b90b6209dc2339299197613144308dc700da35a40b581730192392411d81b284ab16c46b94245847200ac2d88277010e106c03780af20e620ec9dc866525ed00b601685d2847308e412241b9839206e4043423984722a0c04342398472091612a824481934684064877284ab060424042398392184c04384a5098a10f411c4245810e09148158254848b091421e82558392021c20d806f1db219b49e880ae848b0724252808704a2091476c42518cda1eba122c613094a131411cc03d00ba09446f541d9a1320cda0e4c02b047216c49d081c9010e106c12281d9053601ba122c1c91dd108e60e48f0703923ba412a823883b30adc11c41c9848a072411c829d087a3b64301802b0cd60a840f2816f1ad237dc02c900503b24c343c38bb90aa633b215bc087094a0fd4098c66b0c060a8405787810ef241cc442879b107604c4327429d856e00ac2d582770166021c20d829d1da6069c03742b7810e129415b8b411db10ade01585ab04ee021c5f9909c853b021c2528b4084ab433c04341c9805609540e4808708360a74151c1a300dd0a7611c80871c4e433c71941c98056095411c841b00de00ac13b8087053a401c3c090090c760a8c0e48ed9036a364477742a3810e10f484e919d22c50a767198087213a19ac713429b8346391a141c06722e909e60d18e4884b309dc985423984b208e41228f1c84b308e412c802a84cb14340b7812c848b09540154241834e3bda11cc2391e0e08e41208f088473) (ReplayFast.packedGroup 6 0x119c41688a9048a020c3ad80230486173428f81e0848b3bcc14b8bf926b62e1a041c82d115236d474f82451c82068c0418291170d020e37591cd06020cec04143078e6a1d52181c30317550c16224829116e10916052804b08ce14340b7853b00522d0c5c3830116e500a60148244860718e437591cd17520c9c7c68ba283030f742fe829f030241240058d870fb5081e1f683eb040d0bfe29292f2852b115c2e48b230bd2096c2c4829485fb016c11142fb89fa11342e88b2304f60c2417742f98b263d1a15dc2bb16ad0bde15484f685eb01cc291852f086e1764574425390822214423875a81fb028c24f84c1089a4a944418079086a171c95f80fd0a4a16b413485230e9e1c1c129821c841f115c2189093260a14742e685c70e461d5c1f583ed041d0bbe231881321ca172425f80170dca14742f482eb98a6321c85442438a3a2d6c2e393ff0e462f3c1f585230ea2105c39a90a880c719a42fb82a9096e1e0c3528f5919ba4014611932d0c9a090c9788063077a0c1a174c40f085613d45b242e78cd20432172c78f106d0b66150823b20690b5e01b844327790b4e9ff8ce2859f1c2410e42bf847e4bda15bc23b11010abe01e939e855b110c7f742118c06084499442a784c24c8a151c05b15c90846984864e835712dc0fe86030556434a09ec5ab0279062622b81890355080e052823d00ea080a035c06b0cee16ac108806b08ee039214ed3ff11310a6e22182a6848309047534245803209120b0c6e102c103f637280fc852b110c569428f8b3e2afa136c6df0f990996196879c84ab12dc85c42538dc21c2435984ef09d614ea122c4f1029f053c290422f8e4e1b5a107c073031211640d54207897e17440e5c431035507262b98e84835745dc8ee8324828f05fc0a340c98ba203220cfc19f156a29dc15e8a9c833f067c16082bf14e5067e53782c3152d062637293f482b7056c891875082ff0f441e6866082c31b347c741338ae63472064d3c322ee42ca035c06b039204cc5dd81330cee12fc30485c91f2e032418a8b0681d302dc538406b82662eec03580e902c23b0a064c17f035603220bfc0a30942455c03c819f039505ee39386b280d704cc5dd816100d603a46a4817b02c204cc0748edd1bfa05fc77d915b08764daa0bfc44326d505ee0bd911b026505ee0bd80e902c23b747788e6502fe01ba0bdc0e902c201ac6a48161026605ec250828f0a9a153c07480910986182433b928f1f7a501c7788edd04c20f7477d8443245e21048048721058a06249e940c9814612848ab84bf0c1242dc33b80c88357028c25091570a9a153c25f86090cee4a3c7de81aa833f028c25091570a9a153c9ff86090cee3ef491b9407014612848ab80b70cf218240cf41618cee081c0b08133014612848ab84bf0c1242dc064c5c90396094c06442078266028c250915702c201e40e5c4bf0b9231b421c87090aa1058633b816082ef01340d6936682c312fc304928f0266028c25091570a9a153c04881611f7a18ca0b0c133014602440b08177026612fc304928f014612848ab80910357501c0d5872127a506ae25f85cf0b0e081c06441778266028c25091570122182405b8177033f18ac39084bf251e4f4c44985cf0b0e20bc32f8029019e062a0bbc133014618240488161280d04ce0bb81330391064e2c48ff682ef01ac9c580de82c312fc3048677251e169c2cf862d27a6455a099c06b026634ac09980e91d8636340b081931bc5058609980e927163b0a099c06b026605dc0b084bf216e172414c84a7033e10ec97e84351a0a016464c80c2833f30ec6a185c90cee312c3af416182ee04cc0b08193a16e0a640cf4161826606ac0bb8133088605846f58193226d06ae9c58c3b1bed067e8998b34832701648e24177826601ac67f803502c2356c02d90b70cee30ec14c8da92566110c3c38789102e1dc42058c83251505869c5813282ab14747de413380d603a40cf8d49248241cc41d81551df6110c0994155833e03a40aa8c45098602949209073107600ec13684a7093a02443048fed09a210ec332881b0b52083c09d4155812201ac0748609045e36bc92087790efa1e1479c87711a9237f466c84ab18ae42d421d8443037e19dc77d881b230a055471d91451cc901ae8d781c9235e03a4761816101aa01aa09fd1211da901ae8d7816100de067c03580e924821de479c8e65234604fc71d406ba35e05841228255045e067c920907310761de441987810ec203a402180910c12311433b81fd094e15cc91792f70876072c0c981ab00d616240bb41938532470c0c941cb88fa153c2a6913d1f7a072a035c06b0ee509568d780e922423bea122d1af00dd05868d78160847312ac0e385730ad1077602380f483b7011c8d980f482c305840e4c0e91e1505860748dfd01d23b0c0ed8bbb045e03a40ed806f02c23bc481881c882c33bc403781c9034a058471d81fd053e1e1c0ee87d1238507262b981c720a607243d8422f81d23b72115c785053e4a820edc1db01d23b0a0edc0e91bfa03a40cf806f007602b43bc81c98f0a058676e829f02c1067e0748dae833b00ec60e821909ea41820bec0450169059e2c4840c82bb3a7c1398e4082ab16a424e813b08c6105400c801b02aa1b3487d870519b5055e01d80391c3904fe0fe820b008e029403686770c12))))) (q (q (q (ReplayFast.packedGroup 6 0x2dea0c8d1af1dd505760158edc80c74024442878500c5053e10093868207012403441018aaa156c85d406984ee2ba200ec5f70419002e111887500163592001c01d000601a478340cd97d62ee2038d0d1244a2ee2034c003003a064478b802b1e2201a46a98b11052a3c72034c02b1e2201a47528071235e3c72038c0711771020e0008f588007007400184a70cda020c6638cc31d22485c97b883b10823f7c804888525ce3dec35f80cd002650546c885450a860702066d21723a237dc0158efb27163c2204ec0d5235e37e2041c00300ba020c9d183f30cda129c015809d1bb230b46188dfd0ae64bdc8d7883b108238247ef900925ce435c09b8f7b1b22162c2c79388813b09dc33691d10ae601bc59193b9039a3a9a041c05d000619b4041802b013a03346008d051a9210ec68e86a31eb6355402c915c813b34ac6288de281070174001866d0056020c7618de31cf24bdc41c878514fe46bc767408380fe19b42538593010646bc081928509aa20ec41c8e091d4e33cc7ef87bb102e1e144198f5b038e4b9430f91e12542002c23a85fb0bf21b0415282390ad64a8c944826c8107164c021802b0cda3a646fe857325ee3d6c0e392e5107620e4421800b08ea3f7c3dd881710661edc10b82190472187c8f0825f04ca2af40f94003803a000c780403b8a7e00ec29e40038106000c02e8d4f1c0200dc02d84b51d3e44ec3c4877121b63d542a083a3069235dc720815d02b210ec21f80851e16096c59185f11e3216e404e40ed87e60b948684083803a3c0402e80030106380425a8e9f038e04040a780ed1de60a1414f8b0116923eec1e691da82e7065c8a840ed820203b474f414f80ba380474f91af1e3232847f08a7e81830fcc1728a7e810701741f9800319d233947008f0b096a019c74f913b038e1e1c3c687890f163f7c3e8881710461ed40418ec7018209dc9dc926f0b1216e421585170bfa0a7c09b83f90c3a43ac9c380050d82103a060ce0104ee11bc9dc80c10b1213d4207800523a903060e383dd029e39040d280c1232207c20a7c16f263e14fc7348571282d048686c829f0f0e0312040c757078a1d3a01dc4e9029d001e0158efa800713cc00e8da90076007433684a71d22485c97b8b611076000c003803920e61e9c1a98e33015e42fc731400d8102003201dc121003a0174780401d82e600ec00e802b1e21064e0c993a082e700ec00e8173038a318424f805100d246bc8288110838b05cc07e80e282e700ec00e817318d246bc03481db1b1e07146df41db803a00ec0b991af20a201a42538c6903b505fe23c93a1208a176480e4173803a00ec0b98cb702fe19ac0f0417f803a00ec25384d1107641cc0bf41e185de3c720edcb751d9905fe6dd90271aa505ce00e803b00d315cc752403b82e601a401d801d093e41342c484a7283601ba0b9c03b093e01a47ff858901aa014400e866d18c246bc0818111a6de3ffc227841b00fe100c8db82f5174a111441688a90605040e33685731d4e040c6ec4069803a00ec0349385005619b46a48ec308c600d4130817f1105020666e8563184501a608880690076007422688830b12127c33684a705f63d1c43a90010f0a21042678173010234149068d5481030204130889d1bc505ce7a3887d0fc20b1c11082a11c11044607e803a80d343d401dc01d0076074c07080e503c200ec00e84a7004614540c08d81250a20e441994251ae2210480484c127fe113c048866d0a3e05cc03481bf03a215a423a811125c905ce0118299058e096c7ab852904ad00ee00e866d094e00ac121803b00de15cc5ba8ec280770384072844f16b616e4260801d048601cc01d9073248202bc0b98e790332076c72d403b812219b4253883b25ee4a1473c8571007646bc1078ea7052e259444a4243803a00ac072866d094e0784037857325ee2d8441d803920e602bc8148403036638ea0f0cc6901c9074e0158dae835f129c5ed8dfc830315cc6c0417f8b123f320b9d2412426387a0b5c757020e1d5200ec01d1e2d048670084b50241055e76382e31c8105265a482bd16d504860908db481db0604700401d803a05240768d4f093e0bec0ab40fd80a20b7c07e4157893e13f47638ce71e32098407e8ac91c0103b60a49385003a05246a7846328824a9427a888302ae127c02885891d8e3c2c6758ce71d3e390478c826100c21e4c0ac8e6904363f743b781d301d9055e334810d1d8d03b60768ef282930074072412197b6380200ec01d024246bc06a943908ce4a9444185a100960bd474f8ceb1c023c640e390fb096a19a4154920f07aa0c1c888412182420072076c08d0f7603b2090cc611d8e3c2c06a80838172380200ec25901060074080c669235e3c62050c2430b9a078200ecdb501060074070816b02e619a40258467014a0484036809b1f363c648d087730142130c6298661059e4662050c47908fe197c0bf85cb03c100760708467009601b4050827104b60484041866900fe100c0d7853b0a0a14340ab8101015a1e048048f19098633ac629889303c20bac2f485c521f61ccc43f8299019e0a448d982c51606007452486eb05620522175c5d905d506be138806d014a012c2338029035d091625a8bda8107119c04185b1180d020e070846700fe100c182806d1b6a3a7c76392410efa1e5c6758ce70096) (ReplayFast.packedGroup 6 0x6a011c01b2242008a038c839038e08aa011c4c50046131403880e08047008c05040718142006c22792a5110601cc0f985d5203e14946d940238036113c5ad802300e617742ea82ff203d006e08480711a860a9400d80710521006e03880c3003633fa04cc84110722214006c7850019006e253801b0212026433680df0896220c2c4800a81bf01c4682400b853e002c7a340c380e203f467f40719192006c30984c5040201c407b80df022e016c06f84a7041603dc0848f6b01861e1c3c68fdf0fa22214015801b0212026433681351e11045e0848df680e3006c30984c50402037c07b81170036042404c866d00b6129c7b582050bee01c4986855d0aa6048208bc0df01ee042404c801b0cda37740868df881ef037c0848099003619b407b84a708c64e144418589022e042404c802b003619b417e8dde81ef127c111844d1106162487a80df0212026400d866d094e03dc08681090132006c33682fd1bc503de06f844d094e220c2c481090132006c33682fd1c11037e084802b01be3bec3ad85b92716037c08484a71d22042404c801b0cda4bdc4208885282a3c2206fd38501fa037c07b42058212026400d866d1bf2081475f41359e8e3dec35f815f282a07fc09a40f782120264015801b0cda03dc789420589560a9a06fc0df003504d62d192ee81bf184c108401b8036037c14a802b01be006c0848d3f2236131403580df003635340848d3f27f6026467e81351a52449421d8b40826b037c00d8cfd021213140358d4d1586026206fc02b00363c4406f81090056006c88d8efa81ef043476140df81be2adc262806b0056006c789801b0212026401581351d85037e00d8109013200ac2628da501be3ae4018806b1dfe19ac25485ab01ee08ec15085f508761f6c26540df898a01ac01581351dfd006e00d80df1aa506d615b823e81bf06d406f849f09fa06d406f849f0446042404c801b03563c740868ecc81bf131412580de803706d4225849d01222acc2d49373002e006c2858505038a40b4102424b836a232407ec44d11062d6c2ea80fc836b0b440848f07021213140358f090212026425481b504a6042404c84c5242e2ee211fc4a90cd6092c5a041b5898a01ac0da4211898a08020d5c4c5000719940014197838e41d2084c109098a4e8a084c109098a01ac11f4133854206aa084c109032e19ac09984a104223f6c6888d1d25ee20ec3d387d1234634545db93291a55084608481970cd634f468e83dd1b124bda0d5d17d0356158c108424b8876319a099c4c500d604246aa810919fe065c33584a9021204cc157423f821235520c3c23f1771042612581090056131403581871e25092e16882a50212131403582b3053636f414584a70496059416b424b8886131403586650e4a18c41258589063a3b3a14dc2b3054a0424262806b1b7a3bdc753829b094e0f7422184c500d6133c4209009059a096c1308ecf009e0a2409e429b856613140358665054a36f42508ea727fe02443ad84570b8e4afc14d851d0b1244f460985f3051240ec57b873902b50ace0848187806e110c30983f3095219ac95d82d719a620ec42088850fa24ca43628603030e138c3f841878fa20a849dd8186856301ac78942ad84923932152c0a91191061e15281870fe2193c32686f70af24432152c6db0dba1942151d1b9214509b60e3907525ed065e69a810981321314084805d032e3a12084c2a3013200dc22183f3098a01ac7428eeb0952072495e8197053620ec41c883d0b12023440b8771081209b4713815922be022c004825b02123b4c11ac28b0c6104260d28b5702123ac41708289046909b627a802b1dba01e426084c500d63bac653804d04da397c0bb931f01ea0a248d9886716b509b6362883309521d74300857b04d90a8e6cc81c90132129c156426da73609b4a12426983fa44148b040999a6a3b64464809900563b74262844d18b2220c5ad82218baa028204cc221054600ac76e84bf195a014424f80a319523fec226809923324a94856852304d21c2482b42a380563b74110849f054613f475842a39dd60a8c6f54221844236646f5909b1dd50a560158d4a852300ac6a442859726030a132c0350066386a12fc1a3279d071637281c484b30acc1e08257879e090e341815a844719f417d4221898a08660358200842f131433280a082ab055495f420fa3623f84611420d967e02dc54b413d8d0604f2100c67d014106be01581af1e2107ce2ee85e3203a11e47ff4063815a1e04031877883c300ac6fe41db8e1e4b6a0e6cd7d25b107060158f1281070aa425b8603047622cc3c3808282233da416240a180063ba408880a1039a000c0e0802b01fa3b72088c1c101c6000c0158edd039202840e68051093e4e140c88667022107360018ed900063b8c742805d039a065e2b98deb032e34d20e6c05d000607347718e850ae637ac0e3907d032107360ae8ee2814302840724197838e3212050c003032e070465480e102ba07340258459257e147c5ad93ff00da02820e6c05d1db107060018ee2832f000c0cb81c0838b1b8c21b41c19dc607246cc84a71da632a40e0802b1db23b7469a8e850062069c9e7866705de3baa0e0ced300563b74742902920e620ec8388190832f01740018ee30392065c6cc84a7055a34d20cbc15d1b3200f46f581910cce)) (q (ReplayFast.packedGroup 6 0x86a0f4ca2b162607a4530424ba32e3bea121c0b7146d015602a849708be296c6458412847f1a140d442399a6a036c09b42338cd20aa425b83dd126108c6236924484573c1c5de8eee800312dc1558d31000a000414242298346044a111c5f72755027e0d6809e834306848c54029806e0992012c0250051085e8b9806a842319ec035409f814e027a107c28f1ea5018e63d8c7f1d4a018c7424209a1363472102cd37023507de25d806a83eb0f7416241f3811a1eec15d41e184c201a200ec669003907560fe825482af43443c6888501da157c66e4007800e055a0e9c00728c1072600394008383001c84241b5800e3c6a0d7c0071de506ae0038db8832f001c6db4191800e33a20c7c00719c9061e0038ea28303001c639417d800e31da0aec0071afd056e0038ec8829f001c721413f800e3b9a09bc0071dc504d60038db48267001c78b4121800e3c0208dc0071d1d045e0038e448227001c7204109800e384a082c0071c4903f60038f1881ef001c74140e7800e3a7a06fc0071cd503360038e68813b001c72e4099800e3c3a048c0071c7101c60038f0a80df001c6a74069800e39da032c0071d8d01160038e1c8057001c6c5401b800e3b2a00ac0071b2d004e0038e0480233804003c013098a001c035801500560b4c00d846f01223c4c2608b5b257e171c2e6851d0a3e00448228b150bba019482e805f04ad004600984c5000e01ac022806900563c4c00a801b08de4afc28e8b5b0b9a171c169809104f200440df825920b9004600984c5000e01ac00d8015008a01a40158f13094e00442b992710efe1ed43bc883308de4afc28e851516b6171c169809103ea15b41ea872b04850046009801080d31314009800700d63a9a022c013098a001c035801b002a03546de401580260054262800700d63822009c04500de19ac15f804500de01a4009406f803611bc009806d008a12a40038117007a3a142b9815d16b64afc2e385cd0a2a1a0c03880990412077404e86031d6209a48b0885700dd026600381a9003501c67428045022e07dc72f406f853219149f9905c80d306d403740138026011600a80070036011406a80690cd602640668fdb02fa4bdc41d87a700e1033603480990036011406a80150cd64bdc4209009018b36446f840998036011406a80151bb101c66e391a31b9d01a600d804501aa00546f54045803611bc2548d990cd6074c0c0804516b616e40664065800e02441e883c302b501166ad80158036005413b8233000d005605f8013002900be3dc8bee802b1314003809907e601ac0388cf300d200ac255801b01be03dc03984591b7a15cc7678cf70146011402181c7053e07f406287870f1a1e2c3e881372012214c873827d08ea08e42b58515076e10dc39891b3118200bc0738015020a019207bc4c50562001a06fc4c5000e01c406f409980e2004600384c500d60042038c0710cd601a49028eb080e301c404c84c5000e037e0358eea80230044784407180e201a204ec1c904be389a04cc26d00d31314003806b1d4e01a43358e8480d31314003806b01be3a9c1f98e79095604cc7424007800e1314034805d1c0e026404e81ab013a01c603892f6813b001c7744099800e3a92034c00700223c1a003c00700d2131405484f280d3001c05480110036131408b801300da037c0348229013a471404c81b51c6d027600d84c5015208a4008802b0cda4a74717406981be045c33693d100d10266253823080d3001c00892411d79008e05480e0802702a408d400d9a6e3a9a003c01b001a085c0118069000e46bc06a84a70bfa376497b92e510763f7c7bd86bf1c1217f441d87d1276e3f7c7bd8841110a4024009815f1b22192c2a28543029d001e01184c5000e01740f040698242008e04e8217001a03dc0118e61003601bc8d78ea6804712ac00d827700d2008c00540698956006c13b8045002201bc039806902a6026495d8e91066e38540058589080a0b546b588810b720bda07bc21700363a1407b819102b903de25581c90211027610b84c50036003407b8135027e00ac04e805d25ee20ec7ef8113098a01748d88de2813b04fc07e818f013904fe00d80d51bb104d607b8121898a045c02e8dea822f004476c411385f23d2c6f2409d8056004400d809d01aa37ca07ec011003603546ee40f7842e03dc2b991d101ee4bdc41d8fdf107200ac008801b01fa045c76c40f78036004403791af1d0a03dc0898e9481ef12ac008809920e203dc748411785f22f8c75641138eb239f207bc0f71cf104260cb84d081fb1e140e3906881ef083c2aa90d481bf0044748400d898a13cc00640c3a35a044a006c0110036129c6bd82171b264bdc01588411072369444291af08b636b40068c671ab1008e0ea8022800f004400340238cce12a415482f7110e22143f0878f10820b2461181e725090046262821900460704061802b01ee004406a801a8023008c00d80f727ce01b476e8f111b5e01bc20180df00223bc41ee82d88023006c23385f70096100c03f8361030e15c48de8e3b200e068c01c90030f021de43be8251202616248048797088a1afc979900d105213d4428810b0e2a0044379928681bf19ac33380df1dbd03de01181e10382030c011802b1e223b7407b81af1b5d03de24f801b0c22511c6ab40df803619ac09f40c3a242) (q (ReplayFast.packedGroup 6 0x2f7c02a4097a4de026c8b6408388d2097a039c3770501008e21f840a801b12dc15180c680030004050400582fe43da000c005007a008c0069143080600840008d371c5100360028d3700e6008c00680050806008400091891c7d01ce0418023815202fc0708005004601cc201802122aa45843bc878523be472c0e38e8880e7100c01091610ef21e1469b8ee104da3a72011c00d093211ac0b78023015201cc0e2930704122d548d9851d03ba1a145af85c702da148c04b80b1051a06ec918812c816302c48a586b30e3e18ba058c2f3045d008e0118073066e008c006823f010700142018021000234dc08b40638b5609dc9f04023800a008c69b91550162049a011c0050806008401180b11d11003600680239a6e0012006c00d000a100c010802301063a2473e816f007a040c0314083800a020c058d1610ef21e1420180211502480c14f8ee0810700140118403004200340b781031d9d008e00284030042008c2c98f1c804700340b78047000a100c0108023010645845438f330f021de427a81830f820854170812f01e245b406f4083804600142018021007a3a2412c8ea88047096c0114063a286049a011c00d02de011c0029161150e1e043be84f50f822064990843b057204ac0ca81fd033900360028d37080600840064005817e008c1028283000a02c45fb808300c502c60008e112242385a002c0a1050600140008e47224238ca002c0e317ee3c245fb81c701520aa453f878720e61f44301917d04fe001405881a703663af2141c4b517b60812104d0450bb24c1a102c20517ee3b62102c0011c4d00e65fb8d42801b3924000c039001a038c1048d530002355201cc205231200e2006c0e300b645d40064209807246bc00690070ef21e140068209050a480a11fc455047d082631d828f0019005e53f8eb0801b3a9c14d82050072003422884b916be3a445599373002e4de2093c0e31d3900e6071828300723a9a031c0211d2900e6141803900fe082201cc2831a3a0a0c102803908c200840938e9d040a11840108062824f081401c846105060a541028461024d0a5669b8e8c80730a5414180e30072018c01c81279d22049c74240639d12455474a403981c600e42d480631d4d0a6e0008ea4852b3a64141c283052a068c01c8edd1e7629fa14ac0e303463bac88f8f1284e33b1434480dd0bd209c404a809b0ba6140c8b64291a66e3b12136c29f2405081607180fd051e09b4102428fa00e1de43c2827c84db09b455b824b81ce092c9028064850b0a7c775427d8556480a136c0e30266000407e425f8932491434285ab221109560a9916c8497038c07e42459e820192057c0af039a1e02103d32900d107361508669200240243b08f49058e3d342c48b88811b02343e891cf021504a6162863f0599038e0108ac50431029e03f80bf01c500860538021014302fc05480dc804346bc010408f840e0732010c67d02f2029c05480bf01ba029c05480a1048a09540dd80bf011e05bc02384690aee092c8b68fb9007600940108129066e05b48a34255814e02a405f80dd011e029c0508245097602a405f816f0aee2234125916d08fa141c2878521048e0534a178d790ead091605080a70152023c05f8245062e1ac4290824b8aee03740b79096848b0284053808f048a092c7834245815202fc06e84690976011c0b78577111a4a548b68fb908fa00ec27a85070042148419b814d204a095452e92710ef209147e28e6684ab3f0c8b08779048a395c81c8e74848b207c3c284bb111a11fc94785770962019c79f82990cbe19842dc85cb0e6e10ac8bf8515212d0426761843f1a55029e1228109014e36a2122c121014f029c0848218814f029c03f8090817302e42f640a782f20864084821919fe36046dd84b5014e071c1f98d71048a3662053cdbb011e029c0b780471b3211ac14f92030f0e1f448d7857723aa07ec01d42458a8e085e2fe829f21b2434c3c388b482f301ac092c46914f601aa047c08f00d604942348216824b023c2bb806a817316e4545408f811e02e4100411b84b63b4205cc07f08d2097c048c0bf01b9023e0478d430122023c1368d4900ce12c401e80b91a16071c792916e8173019c8ba8d1c8123024405c81098936309205cc08f19fd0246037808f811e3c1c136808f0172024412a40b984da023c048811b1af502460488efb00ce465c8ba8e208123086406d8da8811f09b405c808f1c764554713408f812202e41368109011e3a6c1228e80811f45843bc881f024a0a642358067096212ec33f81790aee327c23f94370cc2197c39b85b90856145494a808f0126405c8d6410984da02e404881091e2212ec33f846b193e11fc9479437200e1de43c281a319aa45d490180590532198439b91ad22da35a427a917b1d85042614180b8812302e4136827d01222a04084427d817209b4073828300e102e6136820101b6358c6dd846b193e36bc26b867f0082019c258846b1b3202e44568d8d0f0e1e2413b881710463b1493785890b720ba213cd1a3019909b613691af1aa6091469a426d843246bc67f826588a2097e24d8c9e83174f4c16d818a8497092c76c425983fa486c9c891d484af46bc06e411b8236036c68d42559cfe3a4c8cb8e8c84a703fc50e825314b109466aa82511d9d094e0a981ef03d1094602d82611e7a) (ReplayFast.packedGroup 6 0x48407380d5026a45843c090090ec2058c1508f4d1b2207240fd81af009216ac1438236805b03640064017805a005c06a866501b211bc0d48065158604d2016c001008e0084332863b0022381c6fb8499151e11b41188dd90912036c6ad80391b8e09c40d185890b3e307427a916d0a6a025c0498025005900e60008d5b002211b431d80b10071011e000804701aa036c00840478042010402385770265011e2b880d9026a048407380550092011c03282291e810156073846f026a01b43328055022608a480387810efe1f043da822700b617cc9f7858917de019202dc13501ce08a413b824480ab01b419b8ac300c901060008577002100e65618de280430004025802100224dd47034021a242005e06c8132801b0004682806f097a035c67f800d0cd202ec6a9400d801a2b0c695400d801a354c00b8781200230a47a486bf0ec2402410582a105b2057c93382c7265a07fc37a836704ce22943e3401780de484c8b080391a210036000806f1a0a003415082c90fb641cc3e893291a56035c67f91611ec6350a006c01700de003469e828715a9005e000800d1a7a01bc5e98bd71a0a34ac30182a11a3a035c67f8f4104d23c940c280551a8500361ee8d1c801711a408540018042002c00684b5002e038c5fb80011e1204b41f981c7042e000401080eb0016126c07180bf0a82151c04f8e6e80030084075800b09360004006805b002e02fc2fb90d10f12208c02083f301da055c8fb854124f6027c8c38e648083003400090d10f1a402400b8ae7055200840058bf701d6126c3098e911d7a2cdc115400d818e008409b8bf70936000402d84b5002e038c05f8eeb1db23a142fb83f323021e1c8fb87f11cbe150404f4003a3ce0482000c003000208e2001c0c700030084000800317ee04d42868bf721c201ba001c041001a000a020c0410007048400180e68083010403380db01c634740318d5480cf036c6a14063802e03042a380db1a290106010849b002e038c05f809f01b6150468e8d550182350a010c02101d6002c24d8577008204b40318e8508d243447b186891d223b040508e9880c7010400b8e8515ce39e2020c0db1a390086020802101d6002c24d80630aee1a24760812b04710106033800b00c612d400b866914fe0aa43c68789201222143b89049044616e409780410296016c0198159024e09ca020c0670042071c075800b0936018c25a8eef021215dc02090431de1019e00580eb00c6038c7758091011a019a048c0e31dd6002c07580631dee06941ee816d038e05643d29180804303ac9c280e300423bac03180eb0016059c0468ef726fe1624767809102db036c6aa408d89362edc046416780c6038c033ce6f053e019a046c0e301b635540ac8250804303ac00580db004203ac005937f0b12071c03184b502124e1404641099a6a042469e408da3021e34804808d1d620244769408d802e19a41548ae720923ada010c0eb0016117495284f502964e14031803302b246043c381c70016018c25a87d1002e0aac92680bf01c60ad42fb8eb10aee1a24010808d0cd207b45cc414b825e03ac005849b00c634d453f82a90f0e019c3e88d15176e4332097c00b01b603aa005c00b024203ac9c2824a82130f74010400b81ce04dc001c017031e064407180fd096a184c0018a7f018204243c385430a8a3f7c0058f7b0b1650d2084c233002d03ae000800d026902460ac918103e61e1a033c0eb02e50036000800d1b5e005c0718dbd1b320aa425a80bf1b0229fc3c68885044616e498380dc801b005c07180011b7a366433482a9096a019c6c081c714fe00343c6872b0aee1a240539009110a02441ea8223059616e412d926e814f1a243aa40638002358c089806301b63442031ce15002e038c7248e2721a21e1c3e88ae71c3e00046b181130936018c1ee8e2b263a2edc0ca8e0d15b6003c0af40639c4e038c72484b51c2a071c010c01705522f0200bc10900c6036c00b80211a39005e0718021002e04bc6aa80a71a6904be08480db00c50086071802082573b640208edc804300840e3812b00b6075400b412b802e042477582610042016c09591810f1a1e248048771043605647248fdb1dee0a7c0704021804204b60718ea680433a1401080168257038c78e8017240a3a92084c01701c600046de92051b01031e0008d98814f052c53f4063802e039c07180fd04fa04dc071814b01f900860a590d0802f008400b813300c6000409a406381c603f4053806f0472039c0318f4d0ec21e3413e406383f60a2402785ab2129008600b8063018e0084031849b230e3c42010c06301b6354c3448f6300423c747838ee921a211a42bb80a18f12208c03384b1087e10a493d85b90a2a00dc3c38789102e1dc48b2808902a604aa031c0011b76000456b8da901c636f46cc85ab00c633fc02d803721a21e243b891891d8a36bc12d80a0802f01940008d8d1d9a4ddc25a80211d9e3af406d8e791a56005c01b8789104611a434291891d86042454592c91e4d04ae29b825b09ea059c2f64041808210fc139409f809a06b404f80bc824f021421d825b02171a242f8410382b2042a070c26103e9037e34284690aee309c762910b20760a2c8419110818f0a24041c577010502c613b81d880f70c3c18d807b031101f603e85cd1ca1028621f808880ab)))) (q (q (ReplayFast.packedGroup 6 0x32039c0930022126c61280728127035c037408d807a00c46a14083855a0c92039c073025604ba039c001026501b624b91e880cb01e423840598cfe224c399804fa2fe41fc8b6404da3ae0422021c05500862b146628c7d00864e2c06b80d9158a11a42bb86b1062e148429a84f5193e11f434f85130a7a047c9f18c0d007a029416e811900b2054c54480ab183a1df42c487711d8a096c0428bd2808732a42bb83130d561ce43bd8055097a035c234924509be125c67a8cef181a331433485f70ef600f498d9012805f16c402b9100805b0084009c0f7000f004c010911b02420fcc003806b038204fc04e81d30c0605ba010c0e7000e0334009803900fe0f74003836103360d34010802f15ee2244021826101d200b2021c06b02c6004a017c013069a0f7401780b71b6100be0108013033600e403f83dd000e01ac1b08fe91eea0f1c81d820d0542006c13081c315d900b658f889116410086009828900d603f41a6819b07ba180c150903700e619940ed4007800201ac0098007035a03548ac806f01ce03f4032814b026d001e035911b002600841448007005900a60f080f68043446c000812101aa01bc01b806b01fa004c010804f0052039c089813702b20f741508603058a1f6c3ee87d10ee2422c13f402984b601ac09e402180020354037911b0026001e003800980ca098409b4007824200dc073811300ca001c004401980320412009d11b0026000401080d7035d008630686ab0d521a84145820f09421c7c306828b0c6e18d4108800114be008200cc045021a045a009c00101ae004c0d780190c12008600080d500de12847ed80fd024200845db80e7022601c40328061087e04dc091915e803308d4000858327fe115c0aa40138002128400981af051600649ff8457257e2d6c28e85c7005218cc31b877b02f500a62ea93328033000406a806f1fb60064010c12101ce044c038827902b21ea43b892ca8033000406a8fdb0516128405180b50362006401480210c62178499940218c6215342d3859f21d2008437283230622121429d4029843a03440c640218a9a4f4c0c590e9062e0c2472c86fc8027035c000400d801e3552000c00d0002027a006c001001a07dc250888c801b01ac00940018106019c00681270002010c0148261006e4ca43e987bd02ca486a000c043024e00340618083000218ec15a8021012602bc075826102b20a8458d9207146d008631d82b505420084076806d04c20b8c58d9301167900861ee8b3f15ee41ac58d8a3704c2056405640018942004409380290086003402680bd02ee3f6c0ca808d0b12020c150802100023954036908d04c200ba010c097024e0a842508043001a030c0268fdb02ee02f40ca80830c760ad41ee802104c2031a04bcfdb01890236342918e810f10fc043400d801a049a014c0c3002200a49bb808c8053049c02180291fb605dc05880a1012e509c07140b197ee0042014c083024e010c008849b26ee1a1401480b1265209843e987bd111a4a0490d40838086020c00840c7815e509c06340438022036c093800d02e64ca43e987bd01c2010c31d82890022098490d858901bd03860b9828b002218ec9bb808d1ed6025c05080e1231905ce144806682df12cc87f400980124cd201fc261006a19a48fd8f48802f00fc130815923da005a095c09102de019c0958f6300c504ae093866902de019c24d80c30c7604ac5db80c50306040c0d682b5054205fc0b94183818a0694007815901f2049c1ee863b056a0a840b9820d20d6090a095c3f30bee04ac0c192730205060e09581270cd205bc033849b166e40dc062417f9b221f6c7ef87d103722eca0b9c689153905be00782e7024d021e03080868187036c0084081a86e415c0408733018505b635692dc82cf4b4406e4163a84e006a0abd3850241052e99482a101c33d943ec80e0801305643df87c10f321dd45ab8009043502de05b8b5c800300046e441338002341a097c0011a1104b60008e06825700046e74127800237aa084c0011ab5040e0008dc681db00046e040eb80023712071c0011b99031e0008dca818b00046f840c1800237f205fc0011a0902c60008ddc815f00046ed40ad8002370a050c0011bad027e0008e08802700040094097800237ba049c0011ba902460008dd8811b0004680406d80023742033c0011bc5018e0008df680b700046194055800230ba024cc7923360682023c07f00730864016401180020042016c00f01f9008658d8af70419005e0198102801f003400780011bd6036409b400f9a6a003600680170c2600b4007802100ba04849c2813505420084309800f00ba048423280e700da00b402486690bee08ec3ed82c704b63dfc3fe81130452054c8019213015e16243be82e1082e1e5c0eb402181b2003e00082a10c760ad4008802d009219a42368f631bee036c6ad8dd9007a02b416c87810efa00848008761039a1e5c6f88f491e9a0b841788689001e371c5cb81a315d500b600080390022036c016403981b20194150924d0ec21e0492080d5026900b600086690bee00446f18d5b24821e048008f49281616242308df6804300041ee8dd8802f00040068017004200b40088e071bee1a1400080110c760ad430182a11692036c6ad8dd9047609a43ed8de3050e0312016c00d0042005c31d802d0266) (q (ReplayFast.packedGroup 6 0x18a009c02d002501160018292806b065497f402d805a000a019c5c7014900be5258a4d058628d200dc00d22c21df43b8929309ea3a9c00a8e9904aa4b2a004cbe517d20fcc742801508a6361405284b30c060a842dc91891b0619a4637872d0ec6220444385450a863f7c3e887e11ef63d2493386950b1e162c3ff80708007013c073804f00ba04dc01c812100a2127c0018055006601e40ad826108c610542c48b8d043206d2001c04f0432013c02e8121093e00e409b800902b2011c334802f00050026041804f007201740908009003600d424f8051026e0b9c022876f0f76486c2c49100808b0174090849f00a200e4042808b00c210ec04c84150442029200dc039026e006c0228669054200cc16387db0fba1f443b8908b02bd002600480388107013c03cc05d02ad003e1cd82ed05e201fc007405380a602441e7808301de01e2049c3cf049201cc02b8347098e024c02980910106050403cd05b00f219642f44093868e01fc0a0810700f217a2047ca3d14720b0c518407f80fe05d2031c07f04f50036031800c8003010c00040198126023a001c0030031027604e80c8809b01340e5407b809a01ea04ac577014d01c61b390c680cf019c32f406b80ce1982034c09d19c10156001814e808f000c08b404580060112015c137009e366476981a71d09008e2c48022805300a476e8137004210fc015858914d900ae3af8020805304dc0278d9880433b6401d8136802b114c04a4005809602ea001c005000601c2002c0050242017401c802d0025001600291e701c9004e03f80e4800f0f74088857e800700a40038015002601740014007800e479c00393a7007200a401580072206065c01082e70355008600391030401001e090805d0042001c09a8029807201fc45d40218042048402a815d008e003403580690052064a035c021274e048202ac003004303dc02e80550042057202ac055001a10fc02e806b030e12bc0be80f70302449c8a6902701f64a4c03485890d8a1e043bc877d04b6098c12e8761103e1dc405993f115164b2c0d792670696138409c85bb069d015602e806b030e03dc02a815d22c21e043b080ad040d0166025888c80030164000408381060002058c8ef000101260248000815f0a7400040ad83ca000200fc01f000102ae7268000814b2d6c00040a384de0002050d2bf0001027e622800080bb0174000409da7fe000204dd38b0001025e82e8000812b4bf40004093a5da0002048cfd304d5023644980008103074400040799fa6087a03bc22d000101d6069800080e7032c000406f80ee0002036c0750001019e261800080cb3f4c08a406381b2000202dc1cf0001015e067800080ab0354000404f81ae0002026c4c10001012e25e8000808301e4000403d8f024df43be403b80da0002013c1990075005e789843f1e1100467838c1d1b75003e12980ff03d207ac0f68a288003004423480010212126c64f804a800302a400b801117ee018c0008a8709ea15dc0b34001800204b40548011002e2fdc03185890b260a44033400180020374008849908d201fc64f800e802f004401e801704ca095a00bc0c1002e018c01e8055002219fc234804d001a036c084804f025a010402b825b012a09dc013806703f6317a02bc01101b60424031812d22c21e04800867f08d2016c9dc810b0b1216048d58080809f0494008404d802211a433f84ad0976013421f90270ef203ec8a6881f04b6162405c403d8096003c03f80dc802f0044562803d002e0424025c0010022027c095812c802f004422e8497002e10547b1809100ce1624081800f02b23234093401789ea012c02b800d00ce040c04881a324821df43b88797002e049a01ec011092e00f404f845d08224a9483c85890212015c033813b025a49043c090011e92049a01ecac5002100ee8c98fc6804f3f8c04d803a801f003c04f400d817e00f404b806f004e024c69a8d53001a17f40278d43011a02743c087791f6634ac03993d71a2a1fcc0328d4880e7024c013803d009e354c69a8d43013a1e0404b808d1f6634ac68e87791e7234f41098d1501e22194039809300de00f45e98bd7001a013c6a98d351a8602743c08097011a3ecc6958d1d0ef23ce469e82131a2a0f74149826f00a61d841f985fd097a423c05094131a9212b43cd8541217a4f2480783bf16de158c57940a1a11e0c9472680750532357407a409d812e013c9e3403d807a350c027c06f097a013a01ec0931aa617f4037800d0cfe2f5c5e98d351a22025c01e84bd004e3474803878120023ecc695826f08d222348b6857708fe14d44498145064a3d9c1a2858921da4062027d1f100dd009e00680bf09ea025c037809d158a350c2bb8681008612ec0498073252610ec64f847d08fe4a3c4498a8722c216243c0900927163b142f4824d0b8a0284052887b04f6013c69a80270a0e016482b87550e46091a013d38b014a17a4449928f036e028c013875502d6487472684e91bc1028e12d928f07aa0b1414c86611c9a1cfc0a382032535013e2e2824d0d02224c25d928f0aee2b14021804f0262028c84780f3285e39340c6837f02d50296187932b0c51028e7b990830ead013e340889309764a3c2bb804300b2013c3aa8bdf2105028668e8043030a3c7c7928bdf009d02760498d52812f01cc67f409382f2) (ReplayFast.packedGroup 6 0x1d471d81a30086040401d40058022016c03784f509d22a1c290858900da0534034825b0009003e01680070002027c3098015013602942e6801b008a003c334805500be4ea2007c0110002027c00d8015014a173404d8041005a014400180371b7a090477b90270f021de43bf90090ec23ce43da8013006639bc03784f5150e1624034825b04ea00e414c8076801719a403c4003800e184c0018001006200840038053204e1e0404d90090032013a000c001095a00b421f80610046009454585b9001617a412d8589010d000620d802900c2001c025805100a6409c3c087790efe402440f87b5009a0004017800f009e005e3348835006a162412d8068801f016423f802d0046004425680a3011a005c21585b90016003c03340178a2a14f40a9807500e600ec2ac8042800300b4026805908fe106c0148007204e1df43b887812012012c0308261009244dc02e821b053219a40ac8017008e019c03585cb0b8a0002028c0070c26000a007c299001d001e003805700b1012613092411ed200e2007c25b007100160028050801300240074019800a1a52006c00d001d005e00c801680030004007401f803e01ea009c0130091002e005800e80f3001416c4077803e02ba03ac01f22fd01ce00c848080e30064087406fa2da003a034cec5001d018e00f823c80bb0014993405ba12e003a02cc059001d015e24c800e80ab00145b54053803236a2027c0191e11013600c8e90809700646644047803238ca021c00503e100ee00281f8807300141624035800a0b32018c0191df500be00c8ebc805b1a24007402388d2003a00ac451001d00462bb800e800f00b4003802f001e00c407d916104b61df476288190045001e788800f002a01a400d8f1d001e0064002801f00fa3bd4016802f234a02c42288041006202a47748ea524e215dc34487810efe40243da803322da13d400885890be6096c0948007004e0a647368097015e02041a1911080670014009815303e206fc03a8fb502d5006e007801f00fa114400d83eb07da0132017c0191e0d00b60018dba804b003c01b8821104e205c3bb840b0236022200fc043001d006601d800e8027012c0074005800a003e0098038800b1a242bb8025001a03e400283d5003200a41ee800f02e21d543ab86ff005a0b04017801f067e00cc0f78b9b16562e42019ca4316562902017c025001a0064014802d058615dc1ea800f0eae1d5437f8171000a0f746be80f9006600bc0f681e7008e00d450f806f011d00d619f8b2b0069011e02b8a2e806b015c513402f806600940b8830b000a0f7407c802f149e0cfc5958a4480670c2c00283dd004a03e40f781e3005e0cfc02b8b1916562c32016c025001e05c40028577005a00cc0f781e3008d00ce0028a4d03ce015c516402d8aee0f5400787570eaa1bfc0128171000a003400c802907ba03e400f8033067e07bc5238b2b14a1003e1ea809507aa009401a805300ba0014006801900520f742bb804f01f21bfc00783d1005a016c160805517362d1c5958f5d1721015601280f9000a07bc02a8b4b146e2cac08e8b3c80b7009407c802d000a0f74027803303de015407c8b87147a2cac08e8b5880ab010c1ce8f7d0376016c234887a806700141ee8bab16562e8c7ae8b82805b00140168f5d00662a340f68b82806700141608a7d03da2d1a016c00507ba00b4160803316562e6c0f68a9e806701c4002402d800a00b45958ba303da2a9a016c0770009003e02e86ff07aa009401a8053000a003400c802907ba15dc6be80f90086012c03a80ab00da00b402c846904161264019800f00aa0e7403182c100e650b403bcadf03da2eaa039c005161e077c5534063800a018c5958071972207b454a4063800a2c240ef8a9e80ab00141ee8d9505822d2c5958b3c80a715dc6be800d0096092404a846900c601cc02b8052806b0174006801900520f542bb8d7d0eaa1bfc00f83cf005e015c00281ed03ce01540128043006a01cc032824f22fd015602b8a650586294a00fc005001a0064014857707aa007c0f6819f00aa01be1ce8f7d1d8900d600281ef03ce00d202ec57702d100d651682c3144900be01780350586011e02b8b16806b015c577402f804a010c00283d503c6077c017917f00de093c0328a7505862b3a00fc01f05860b04599401f97320af459d40198aee009402183d523121144058801f0a3a1d543ab816b0dfe025c1e8923d013a006463a8728804b0f543448577012a1d5c37f8025002a48f467c8096804b00341ea80950aee1a243ab8469008600ec012816d02c213a429e803522220c6c185807e806b15dc2348025007605b41ea80950d121d5c021816109d214f46be800d00961cdc01a92d50c52024c0a180aa806b00ec012816d07aa02542bb86890eae010c0b084ed001a013c02c84990dfe11a4019802908fa00d2012c00d009e0f5404a80590aee1a243ab84990dfe11a4019802908fa45b429a92cd028a009435692d5006b002c795805d006a0e1c02a40338e523dcc0a8401b814214742bb80430d1200cc96c40059d0a039c2bb83d500e20014344804f1b0200ec7528e9100ee3a9c00a8047003501de81387812002335c6144071801a039a02ec19f073a015602a81490586089202acb2d16360b045904051a10e01da023ce99087e3a42016c3190616))) (q (ReplayFast.packedGroup 3 0x2a1c2c4806904ea018c03b83c119f1003e0028029002a029402080511b3200b40018001013e001c7e1924109ea1dfc3da801b002200ac019806e800b0014007809b0082001c3098051005a000c000809f00360a5c0098d8d00e236f4130801d007e19a4a1484f5151a07ec03780650379004e002800f0002027c00d8015014a026c02080070006409c3c0877f20121ed400b8011005a3b3c1208fc3006613d4037400f800e0144001803700023b0c6d78fc3248209842c9803d09ea054c0374005801e001c02880011b5e409c3bf87b50f0240243bc800300323c4c05180191e2600b41f9809f00b211fc046800502a6) (q (ReplayFast.packedGroup 1 0x16002800f1d62001c014809b1dd617dc00a80a50b9a01040288d99005a000c01b8001013e006c008801f0056409c3bf80270f6a397c019806f09ea) (ReplayFast.packedGroup 0 0x340288007000600040028e851d32002404d800b1d4d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36547 : (runProg 6 (evenMask 217) (s36547,get4 s36547 0) p36547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h47 h52 h72 h80 h85 h88 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3598,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4680,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6068,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),(R (R Z7146 u46 46) u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z151,Z3820,Z151,Z151⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5090 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1893 101),(R (R (R Z6328 u46 46) u80 80) u110 110),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u128 Z2893 128),(R (R Z7425 u80 80) u88 88),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,⟨(R u27 Z1365 27),(R Z5218 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2141 u44 44),Z6738,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3136 121),(R (R Z7742 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4408,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1531,(R Z5488 u22 22),Z1531,Z1531⟩,⟨(R u121 Z2516 121),(R (R (R Z6940 u46 46) u80 80) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,Z4910,Z914,Z914⟩,⟨Z1774,(R Z6110 u80 80),Z1774,Z1774⟩,⟨Z2784,(R Z7228 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z191,Z3859,Z191,Z191⟩,⟨(R u21 Z1152 21),Z5113,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1941 101),Z6391,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2935 121),(R Z7465 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z499,Z4224,Z499,Z499⟩,⟨(R u91 Z1391 91),(R Z5316 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2222 u111 111),(R Z6791 u80 80),(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u128 Z3195 128)⟩,⟨⟨Z679,Z4480,Z679,Z679⟩,⟨Z1549,Z5602,Z1549,Z1549⟩,⟨(R u116 Z2570 116),Z6983,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z941 27),Z4966,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1825,Z6196,Z1825,Z1825⟩,⟨Z2811,(R (R Z7266 u46 46) u110 110),Z2811,Z2811⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3883,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1210,(R Z5162 u124 124),Z1210,Z1210⟩,⟨(R u101 Z1997 101),Z6540,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2952 57),Z7531,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4284,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R Z5421 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,Z6840,Z2276,Z2276⟩,(R u128 Z3298 128)⟩,⟨⟨Z726,Z4548,Z726,Z726⟩,⟨(R u91 Z1584 91),Z5990,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2618 u52 52),(R Z7038 u80 80),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1001,Z5066,Z1001,Z1001⟩,⟨Z1857,Z6282,Z1857,Z1857⟩,⟨Z2856,(R (R Z7347 u46 46) u110 110),Z2856,Z2856⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4104,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1307,Z5188,Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z6592,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7658 u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4348 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1500,(R Z5450 u22 22),Z1500,Z1500⟩,⟨(R u47 Z2395 47),Z6907,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3326⟩,⟨⟨Z781,Z4616,Z781,Z781⟩,⟨(R Z1628 u64 64),Z6037,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2685 116),Z7087,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z878 u85 85),Z4696,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1734 u38 38),Z6072,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z7161 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z164 u8 8),Z3828,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1140,(R Z5095 u22 22),Z1140,Z1140⟩,⟨(R u101 Z1897 101),Z6361,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7432 u80 80) u88 88),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z480,Z4176,Z480,Z480⟩,⟨(R u91 Z1378 91),(R Z5232 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2152,Z6746,Z2152,Z2152⟩,⟨(R u121 Z3143 121),(R (R Z7757 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,Z4428,Z647,Z647⟩,⟨Z1536,(R Z5504 u22 22),Z1536,Z1536⟩,⟨Z2541,Z6950,Z2541,Z2541⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z4926,Z922,Z922⟩,⟨Z1788,Z6134,Z1788,Z1788⟩,⟨Z2796,(R Z7236 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1158,Z5127,Z1158,Z1158⟩,⟨(R u37 Z1961 37),(R (R (R Z6470 u46 46) u88 88) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2940 121),(R Z7486 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z506,Z4240,Z506,Z506⟩,⟨(R u27 Z1395 27),(R Z5320 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),Z6797,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z688,Z4500,Z688,Z688⟩,⟨Z1553,Z5839,Z1553,Z1553⟩,⟨(R u116 Z2579 116),(R (R Z6995 u46 46) u110 110),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),(R Z4988 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6203,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2826,(R (R Z7281 u46 46) u110 110),Z2826,Z2826⟩⟩,⟨⟨(R u72 Z331 72),Z4059,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5171,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2028,(R (R Z6548 u46 46) u110 110),Z2028,Z2028⟩,⟨(R u57 Z2956 57),Z7543,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4300,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R Z5427 u22 22),Z1447,Z1447⟩,⟨(R u37 Z2294 37),(R (R Z6850 u46 46) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u47 Z737 47),Z4564,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u91 Z1591 91),Z5997,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2626 116),(R Z7053 u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1014 u52 52),Z5071,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6306 u80 80),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2863,(R (R Z7371 u46 46) u110 110),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z408 1),Z4120,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z5192,Z1330,Z1330⟩,⟨(R u121 Z2093 121),(R (R Z6607 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7675 u46 46) u88 88) u110 110),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4360 u22 22) u124 124),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1506,(R Z5454 u22 22),Z1506,Z1506⟩,⟨(R u47 Z2404 47),(R Z6917 u80 80),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3339⟩,⟨⟨Z789,Z4632,Z789,Z789⟩,⟨(R Z1632 u64 64),(R Z6043 u80 80),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z7110 u88 88),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,(R Z4712 u124 124),Z898,Z898⟩,⟨Z1759,(R (R Z6080 u46 46) u110 110),Z1759,Z1759⟩,⟨(R u101 Z2740 101),(R Z7192 u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z174 72),Z3833,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5100 u22 22),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1902 101),Z6369,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2924 57),(R (R (R Z7447 u46 46) u80 80) u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z484,Z4192,Z484,Z484⟩,⟨(R u91 Z1382 91),Z5247,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2163,(R (R Z6758 u46 46) u110 110),Z2163,Z2163⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7784 u46 46) u110 110),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z669,Z4448,Z669,Z669⟩,⟨Z1540,Z5514,Z1540,Z1540⟩,⟨Z2559,Z6957,Z2559,Z2559⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z929,(R Z4937 u22 22),Z929,Z929⟩,⟨Z1812,(R (R Z6147 u46 46) u110 110),Z1812,Z1812⟩,⟨Z2801,Z7249,Z2801,Z2801⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3873,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5137,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1971 37),Z6494,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2944 121),(R (R (R Z7506 u46 46) u88 88) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z510,(R Z4255 u22 22),Z510,Z510⟩,⟨(R u27 Z1399 27),(R Z5326 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),(R Z6820 u88 88),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z705,Z4516,Z705,Z705⟩,⟨(R u27 Z1560 27),Z5961,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2583 116),Z7006,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z977 91),(R Z5051 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1849 108),Z6224,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2831,(R Z7298 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z335 72),Z4072,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5175 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6572,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2980 121),Z7564,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z560,(R Z4316 u22 22),Z560,Z560⟩,⟨Z1470,(R Z5431 u22 22),Z1470,Z1470⟩,⟨(R (R Z2325 u110 110) u111 111),Z6860,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z764,(R Z4580 u124 124),Z764,Z764⟩,⟨(R u91 Z1598 91),(R (R Z6005 u46 46) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R Z7068 u80 80),Z2639,Z2639⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3791,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1025 116),Z5076,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1879 37),(R Z6316 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7395,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4132 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,(R Z5208 u22 22),Z1350,Z1350⟩,⟨(R u121 Z2106 121),(R (R Z6664 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3110 57),(R (R Z7699 u46 46) u110 110),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4376,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1513,(R Z5469 u22 22),Z1513,Z1513⟩,⟨Z2435,(R (R Z6926 u46 46) u110 110),Z2435,Z2435⟩,Z3353⟩,⟨⟨(R Z798 u8 8),Z4648,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1659,Z6048,Z1659,Z1659⟩,⟨(R (R u116 Z2698 116) u124 124),(R (R Z7122 u46 46) u110 110),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z908 u22 22),(R Z4728 u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1763,Z6094,Z1763,Z1763⟩,⟨(R (R Z2776 u22 22) u38 38),Z7204,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z182,Z3840,Z182,Z182⟩,⟨Z1148,Z5107,Z1148,Z1148⟩,⟨(R u101 Z1934 101),(R (R Z6378 u46 46) u110 110),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2931 121),(R (R (R Z7455 u46 46) u80 80) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z489,Z4208,Z489,Z489⟩,⟨(R u91 Z1387 91),(R Z5295 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2188 47),(R (R Z6781 u80 80) u88 88),(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7806 u46 46) u110 110),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z673,Z4464,Z673,Z673⟩,⟨Z1544,Z5568,Z1544,Z1544⟩,⟨(R Z2563 u52 52),(R (R (R Z6976 u46 46) u88 88) u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,(R Z4955 u22 22),Z933,Z933⟩,⟨Z1817,(R Z6174 u80 80),Z1817,Z1817⟩,⟨Z2805,Z7257,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z289 72),Z3879,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1199 u88 88),Z5150,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1985 101),Z6526,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2948 57),Z7522,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4268,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),Z5352,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2272 108) u124 124),(R Z6827 u88 88),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4532,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u27 Z1570 27),Z5974,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,Z7014,Z2594,Z2594⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z985,Z5062,Z985,Z985⟩,⟨(R u108 Z1853 108),Z6254,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2850,Z7312,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z386 72),Z4088,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5180 u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u72 Z2055 72),(R (R Z6580 u46 46) u110 110),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7646 u46 46) u88 88) u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z576,(R Z4332 u22 22),Z576,Z576⟩,⟨(R Z1495 u85 85),(R Z5439 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u47 Z2389 47),Z6891,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3317⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4600,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1614,Z6018,Z1614,Z1614⟩,⟨(R u116 Z2677 116),(R (R (R Z7076 u46 46) u80 80) u110 110),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1035 116),(R Z5085 u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1889 101),(R Z6320 u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u128 Z2887 128),(R (R (R Z7405 u46 46) u80 80) u110 110),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,⟨Z1356,(R Z5214 u22 22),Z1356,Z1356⟩,⟨Z2137,Z6702,Z2137,Z2137⟩,⟨(R u57 Z3118 57),Z7733,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,Z4392,Z621,Z621⟩,⟨(R Z1526 u22 22),(R Z5481 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u57 Z2490 57),(R Z6935 u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩,⟨⟨(R Z803 u8 8),(R Z4664 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6064,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2706 37),Z7135,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z859 65),(R Z4684 u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,Z6069,Z1712,Z1712⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7149,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z161,Z3823,Z161,Z161⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5091 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1894 101),(R Z6338 u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u128 (R u116 Z2896 116) 128),(R (R Z7426 u80 80) u88 88),(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z472,Z4164,Z472,Z472⟩,⟨(R u27 Z1371 27),(R (R Z5219 u22 22) u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6740,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z3137 121),Z7745,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4412 u124 124),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1532,(R Z5490 u22 22),Z1532,Z1532⟩,⟨(R u121 Z2523 121),(R Z6943 u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z918,Z4914,Z918,Z918⟩,⟨Z1784,Z6114,Z1784,Z1784⟩,⟨Z2790,(R Z7229 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3860,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1154,Z5114,Z1154,Z1154⟩,⟨Z1958,Z6394,Z1958,Z1958⟩,⟨(R u121 Z2936 121),(R Z7466 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z500,Z4228,Z500,Z500⟩,⟨(R u91 Z1392 91),(R Z5317 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2250 108),(R Z6794 u88 88),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 Z3197 128)⟩,⟨⟨Z682,Z4488,Z682,Z682⟩,⟨Z1550,Z5634,Z1550,Z1550⟩,⟨(R u116 Z2571 116),(R (R Z6986 u46 46) u110 110),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z945 27),(R Z4976 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1831,Z6198,Z1831,Z1831⟩,⟨Z2813,Z7269,Z2813,Z2813⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3884,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1219,Z5163,Z1219,Z1219⟩,⟨(R u101 Z2000 101),(R (R Z6545 u46 46) u110 110),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2953 57),(R (R Z7533 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4288,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),(R Z5422 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R Z6842 u46 46) u110 110),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u47 Z728 47),Z4552,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1585 91),Z5992,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2619 u52 52),Z7039,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3780,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1006,Z5067,Z1006,Z1006⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6286,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2857,(R (R Z7356 u46 46) u110 110),Z2857,Z2857⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4108,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1324,Z5189,Z1324,Z1324⟩,⟨(R u57 Z2070 57),Z6596,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7661 u46 46) u88 88) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4352 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1501,(R (R Z5451 u22 22) u124 124),Z1501,Z1501⟩,⟨(R u47 Z2398 47),(R (R Z6911 u46 46) u110 110),(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3327⟩,⟨⟨Z783,Z4620,Z783,Z783⟩,⟨(R Z1629 u64 64),Z6039,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2686 116),(R (R Z7089 u46 46) u110 110),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z883,(R Z4700 u124 124),Z883,Z883⟩,⟨(R Z1735 u38 38),(R (R Z6077 u46 46) u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2732 101),Z7178,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z166 u8 8),Z3829,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1141,(R Z5096 u22 22),Z1141,Z1141⟩,⟨(R u101 Z1898 101),Z6362,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2915 57),(R (R (R Z7438 u46 46) u80 80) u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z481,(R Z4180 u124 124),Z481,Z481⟩,⟨(R u91 Z1379 91),Z5236,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2157 108),(R Z6749 u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3144 121),(R (R Z7770 u46 46) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z665,Z4432,Z665,Z665⟩,⟨Z1537,(R Z5505 u22 22),Z1537,Z1537⟩,⟨Z2547,Z6951,Z2547,Z2547⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4930,Z924,Z924⟩,⟨Z1791,Z6136,Z1791,Z1791⟩,⟨Z2797,(R (R Z7242 u46 46) u110 110),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3864,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z5131,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1962 37),(R (R (R Z6471 u46 46) u88 88) u110 110),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2941 121),(R Z7502 u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z507,(R Z4244 u124 124),Z507,Z507⟩,⟨(R u27 Z1396 27),(R Z5321 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2258 108),(R (R Z6800 u46 46) u110 110),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3211⟩,⟨⟨(R Z694 u46 46),(R Z4504 u124 124),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u27 Z1554 27),(R Z5847 u124 124),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2580 116),Z6998,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z970 91),Z5005,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1846 108),(R (R Z6210 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2827,Z7290,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z332 72),Z4060,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1226 u8 8),Z5172,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2032 u38 38),Z6558,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2977 121),Z7544,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4304 u124 124),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1449 21),(R (R Z5428 u22 22) u124 124),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z2296 37),Z6853,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u47 Z739 47),Z4568,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u91 Z1592 91),Z5998,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2627 116),Z7054,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3786,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1015 u52 52),Z5072,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u108 Z1862 108),(R Z6310 u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2869,Z7375,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z411 1),Z4124,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1331,(R Z5193 u22 22),Z1331,Z1331⟩,⟨(R u121 Z2096 121),(R (R Z6608 u46 46) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z7676 u46 46) u88 88) u110 110),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4364 u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1507,(R Z5460 u22 22),Z1507,Z1507⟩,⟨(R u47 Z2406 47),(R Z6920 u88 88),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3341⟩,⟨⟨Z790,Z4636,Z790,Z790⟩,⟨(R u128 Z1636 128),Z6045,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R (R Z7112 u46 46) u88 88) u110 110),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z904 u22 22),Z4716,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1760,Z6090,Z1760,Z1760⟩,⟨Z2753,(R Z7194 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z178 72),Z3835,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5101 u22 22),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1903 101),Z6370,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2926 57),(R Z7450 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z485,(R Z4196 u22 22),Z485,Z485⟩,⟨(R u91 Z1383 91),Z5261,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2168 u110 110),Z6769,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R Z3180 u64 64),(R (R Z7785 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z670,Z4452,Z670,Z670⟩,⟨Z1541,Z5521,Z1541,Z1541⟩,⟨Z2560,(R Z6972 u88 88),Z2560,Z2560⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,Z4939,Z930,Z930⟩,⟨Z1813,(R (R Z6148 u46 46) u110 110),Z1813,Z1813⟩,⟨Z2802,(R (R Z7251 u46 46) u110 110),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z284 72),Z3874,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5141,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6496,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u121 Z2945 121),(R Z7510 u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z511,(R Z4256 u22 22),Z511,Z511⟩,⟨(R u27 Z1400 27),Z5333,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2267 108),(R Z6821 u88 88),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 Z3239 128)⟩,⟨⟨Z714,Z4520,Z714,Z714⟩,⟨(R u27 Z1564 27),Z5963,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,Z7007,Z2586,Z2586⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z979 91),Z5057,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1850 116),(R Z6234 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2837,(R Z7299 u80 80),Z2837,Z2837⟩⟩,⟨⟨Z352,Z4076,Z352,Z352⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5176,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6577 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2981 121),(R (R (R Z7637 u46 46) u88 88) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z565,(R Z4320 u22 22),Z565,Z565⟩,⟨Z1476,(R Z5432 u22 22),Z1476,Z1476⟩,⟨(R u47 Z2385 47),(R (R Z6871 u46 46) u110 110),(R u47 Z2385 47),(R u47 Z2385 47)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z771 u80 80),Z4584,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1603,(R (R Z6006 u46 46) u110 110),Z1603,Z1603⟩,⟨Z2646,(R (R Z7070 u80 80) u88 88),Z2646,Z2646⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3792,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,Z5077,Z1029,Z1029⟩,⟨(R u37 Z1880 37),(R Z6317 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z7399 u80 80) u88 88),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1352,(R Z5211 u22 22),Z1352,Z1352⟩,⟨Z2112,(R (R Z6665 u46 46) u110 110),Z2112,Z2112⟩,⟨(R u57 Z3111 57),(R (R Z7706 u46 46) u110 110),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4380,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1516,(R Z5477 u22 22),Z1516,Z1516⟩,⟨(R u47 Z2444 47),Z6929,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3355⟩,⟨⟨(R Z799 u8 8),Z4652,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6054 u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7128,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z909 u22 22),Z4732,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1765,Z6095,Z1765,Z1765⟩,⟨(R (R Z2777 u22 22) u38 38),Z7205,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z184 72),Z3841,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 Z1149 21),Z5108,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1935 101),(R (R Z6380 u46 46) u110 110),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2932 121),(R Z7458 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z496,Z4212,Z496,Z496⟩,⟨(R u91 Z1388 91),(R Z5313 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2194 u44 44),(R Z6783 u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u128 Z3186 128),Z7815,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z674,Z4468,Z674,Z674⟩,⟨Z1545,(R Z5569 u124 124),Z1545,Z1545⟩,⟨(R Z2565 u52 52),(R Z6979 u88 88),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R Z4956 u22 22),Z934,Z934⟩,⟨Z1818,Z6178,Z1818,Z1818⟩,⟨Z2806,(R (R Z7259 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R Z1200 u85 85),Z5156,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1987 101),Z6534,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2949 57),Z7523,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4272,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1404 27),Z5399,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6829,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R u128 Z3292 128)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4536,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u27 Z1571 27),(R Z5982 u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2606,(R (R Z7024 u46 46) u110 110),Z2606,Z2606⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z5063,Z989,Z989⟩,⟨(R u116 Z1854 116),Z6258,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2853,(R (R Z7314 u46 46) u110 110),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z392 72),Z4092,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5181,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u72 Z2056 72),Z6589,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7650 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z577,(R Z4336 u22 22),Z577,Z577⟩,⟨Z1496,(R Z5441 u22 22),Z1496,Z1496⟩,⟨(R u47 Z2391 47),(R (R Z6895 u46 46) u110 110),(R u47 Z2391 47),(R u47 Z2391 47)⟩,Z3319⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4604,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1617,Z6022,Z1617,Z1617⟩,⟨(R u116 Z2679 116),Z7084,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1036 u88 88),Z5087,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1890 101),(R (R (R Z6325 u46 46) u80 80) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2888,(R Z7408 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z463,Z4150,Z463,Z463⟩,⟨Z1357,(R Z5215 u22 22),Z1357,Z1357⟩,⟨(R (R Z2138 u44 44) u46 46),Z6717,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z3123 57),(R (R Z7735 u46 46) u110 110),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z624,Z4396,Z624,Z624⟩,⟨Z1527,(R Z5484 u22 22),Z1527,Z1527⟩,⟨(R u57 Z2493 57),(R Z6936 u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3373⟩,⟨⟨Z830,Z4668,Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6065,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2708 37),Z7137,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z866 65),Z4688,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,Z6070,Z1726,Z1726⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7150,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z162 u8 8),Z3824,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1138,(R Z5092 u22 22),Z1138,Z1138⟩,⟨(R u101 Z1895 101),(R Z6342 u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2897 116),(R (R (R (R Z7428 u46 46) u80 80) u88 88) u110 110),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z475,Z4168,Z475,Z475⟩,⟨(R u27 Z1372 27),(R Z5221 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2145 108),(R (R Z6742 u46 46) u110 110),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3138 121),Z7746,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4416,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1534,(R Z5493 u22 22),Z1534,Z1534⟩,⟨(R u121 Z2529 121),(R Z6944 u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z920,Z4921,Z920,Z920⟩,⟨Z1786,Z6126,Z1786,Z1786⟩,⟨Z2792,(R Z7230 u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3861,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1156,Z5117,Z1156,Z1156⟩,⟨(R u37 Z1959 37),(R Z6456 u88 88),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2937 121),(R (R (R Z7476 u46 46) u80 80) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z501,Z4232,Z501,Z501⟩,⟨(R u91 Z1393 91),(R Z5318 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2253 108),Z6795,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3199 128)⟩,⟨⟨Z683,Z4492,Z683,Z683⟩,⟨Z1551,Z5770,Z1551,Z1551⟩,⟨Z2577,Z6992,Z2577,Z2577⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z954 27),Z4984,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6201,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2815,Z7270,Z2815,Z2815⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4052,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5164,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2011,(R (R Z6546 u46 46) u110 110),Z2011,Z2011⟩,⟨(R u57 Z2954 57),Z7536,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4292,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),(R Z5423 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6845,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u47 Z731 47),Z4556,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u91 Z1586 91),Z5994,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2621 116),Z7042,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3782,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1011 u52 52),Z5069,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z1859 108),Z6288,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2859,(R (R Z7364 u46 46) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4112 u124 124),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1327,(R Z5190 u124 124),Z1327,Z1327⟩,⟨(R u57 Z2076 57),(R (R Z6605 u46 46) u110 110),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7664 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4355 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,(R Z5452 u22 22),Z1503,Z1503⟩,⟨(R u47 Z2401 47),Z6914,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3331⟩,⟨⟨Z784,Z4624,Z784,Z784⟩,⟨(R Z1630 u64 64),(R Z6041 u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2689 116),Z7093,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z885,Z4704,Z885,Z885⟩,⟨Z1736,(R (R Z6078 u46 46) u110 110),Z1736,Z1736⟩,⟨(R u101 Z2734 101),(R (R Z7182 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z167 u8 8),Z3830,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5098 u22 22),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1899 101),Z6366,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2917 57),(R Z7444 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z482,Z4184,Z482,Z482⟩,⟨(R u91 Z1380 91),Z5240,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2158 108),Z6750,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3155,Z7773,Z3155,Z3155⟩⟩,⟨⟨Z666,Z4436,Z666,Z666⟩,⟨Z1538,(R (R Z5507 u22 22) u124 124),Z1538,Z1538⟩,⟨Z2551,(R (R Z6953 u46 46) u110 110),Z2551,Z2551⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4933,Z925,Z925⟩,⟨Z1799,(R (R Z6145 u46 46) u110 110),Z1799,Z1799⟩,⟨Z2798,Z7246,Z2798,Z2798⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3866,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1193,Z5134,Z1193,Z1193⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R (R Z6472 u46 46) u88 88) u110 110),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u121 Z2942 121),(R Z7503 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z508,Z4248,Z508,Z508⟩,⟨(R u27 Z1397 27),(R Z5323 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2260 108),Z6804,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u47 Z3225 47)⟩,⟨⟨Z702,Z4508,Z702,Z702⟩,⟨(R u27 Z1558 27),Z5923,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2581 116),Z6999,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z971 91),Z5038,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 Z1847 116),(R (R Z6212 u46 46) u110 110),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2829,(R (R Z7295 u80 80) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u72 Z333 72),(R Z4064 u22 22),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5173,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6564,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z7554 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4308,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),(R Z5429 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2320 101),Z6854,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u47 Z742 47),Z4572,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u91 Z1596 91),Z5999,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2630 116),Z7058,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3787,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R Z5073 u22 22),Z1018,Z1018⟩,⟨(R u116 Z1863 116),(R Z6312 u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2875,(R (R Z7385 u46 46) u110 110),Z2875,Z2875⟩⟩,⟨⟨Z429,Z4128,Z429,Z429⟩,⟨Z1344,Z5197,Z1344,Z1344⟩,⟨(R u121 Z2100 121),Z6618,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3105,Z7688,Z3105,Z3105⟩⟩,⟨⟨Z605,(R Z4368 u22 22),Z605,Z605⟩,⟨Z1510,(R Z5462 u22 22),Z1510,Z1510⟩,⟨(R u47 Z2407 47),Z6922,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3351⟩,⟨⟨Z793,(R Z4640 u124 124),Z793,Z793⟩,⟨(R u128 Z1645 128),Z6046,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2696 116),(R Z7116 u88 88),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z905 u22 22),Z4720,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1761,Z6092,Z1761,Z1761⟩,⟨Z2755,(R (R (R Z7196 u46 46) u80 80) u110 110),Z2755,Z2755⟩⟩,⟨⟨(R u72 Z179 72),Z3837,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1146 u85 85),Z5102,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1904 101),Z6371,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2929 57),(R Z7451 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z486,Z4200,Z486,Z486⟩,⟨(R u91 Z1384 91),Z5270,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2170,(R (R Z6773 u46 46) u110 110),Z2170,Z2170⟩,⟨(R (R Z3181 u46 46) u64 64),Z7794,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z671,Z4456,Z671,Z671⟩,⟨Z1542,Z5536,Z1542,Z1542⟩,⟨Z2561,(R Z6973 u88 88),Z2561,Z2561⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,Z4945,Z931,Z931⟩,⟨Z1814,Z6158,Z1814,Z1814⟩,⟨Z2803,Z7254,Z2803,Z2803⟩⟩,⟨⟨(R u72 Z285 72),Z3875,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5144,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6498,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨Z2946,Z7512,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4260,Z512,Z512⟩,⟨(R u27 Z1401 27),Z5340,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R (R Z6823 u46 46) u88 88) u110 110),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z718 u80 80),Z4524,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1565 27),Z5966,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2587,(R (R Z7010 u46 46) u110 110),Z2587,Z2587⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z980 91),(R Z5058 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1851,Z6238,Z1851,Z1851⟩,⟨Z2839,(R (R (R Z7301 u46 46) u80 80) u110 110),Z2839,Z2839⟩⟩,⟨⟨(R u72 Z380 72),Z4080,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5177,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u72 Z2050 72),(R (R Z6578 u46 46) u110 110),(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u121 Z2982 121),(R Z7643 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z566,(R Z4324 u22 22),Z566,Z566⟩,⟨Z1483,(R Z5433 u22 22),Z1483,Z1483⟩,⟨(R u47 Z2386 47),(R (R Z6872 u46 46) u110 110),(R u47 Z2386 47),(R u47 Z2386 47)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4588,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1606,(R (R Z6007 u46 46) u110 110),Z1606,Z1606⟩,⟨(R u116 Z2674 116),(R Z7071 u80 80),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1030 116),Z5081,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1885 37),(R Z6318 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7402 u80 80),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1354,(R Z5212 u22 22),Z1354,Z1354⟩,⟨Z2117,(R (R Z6666 u46 46) u110 110),Z2117,Z2117⟩,⟨(R u57 Z3112 57),(R (R Z7720 u46 46) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4384,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1519,(R (R Z5478 u22 22) u124 124),Z1519,Z1519⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R Z6932 u80 80),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3357⟩,⟨⟨(R Z801 u8 8),Z4656,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6056 u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,Z7129,Z2700,Z2700⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,Z4904,Z910,Z910⟩,⟨Z1771,Z6102,Z1771,Z1771⟩,⟨(R (R Z2778 u22 22) u38 38),Z7207,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z185 72),Z3854,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 Z1150 21),Z5111,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1937 101),Z6389,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2933 121),(R Z7459 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z497,Z4216,Z497,Z497⟩,⟨(R u91 Z1389 91),(R Z5314 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2198 108),(R (R (R Z6787 u46 46) u80 80) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u128 Z3188 128),(R (R Z7840 u46 46) u110 110),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z676,Z4472,Z676,Z676⟩,⟨Z1546,Z5594,Z1546,Z1546⟩,⟨(R Z2567 u52 52),(R Z6980 u88 88),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R Z4962 u22 22),Z935,Z935⟩,⟨Z1819,Z6190,Z1819,Z1819⟩,⟨Z2808,Z7262,Z2808,Z2808⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨Z1206,Z5158,Z1206,Z1206⟩,⟨(R u101 Z1988 101),Z6536,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2950 57),(R (R Z7525 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4276,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),(R Z5418 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2274 108) u124 124),(R (R Z6833 u46 46) u110 110),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,(R u128 Z3293 128)⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4540,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u27 Z1572 27),Z5986,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2613,(R (R Z7025 u46 46) u110 110),Z2613,Z2613⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z995,Z5064,Z995,Z995⟩,⟨(R u108 Z1855 108),Z6262,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2854,(R Z7335 u88 88),Z2854,Z2854⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4096,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5182,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u72 Z2057 72),Z6590,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7654 u46 46) u88 88) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z582,(R Z4340 u22 22),Z582,Z582⟩,⟨(R Z1498 u85 85),(R Z5443 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u47 Z2392 47),(R Z6902 u80 80),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3321⟩,⟨⟨Z778,Z4608,Z778,Z778⟩,⟨Z1620,Z6033,Z1620,Z1620⟩,⟨(R u116 Z2680 116),Z7085,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5088 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1891 101),(R (R (R Z6326 u46 46) u80 80) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R Z7409 u80 80),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,⟨Z1358,(R Z5216 u22 22),Z1358,Z1358⟩,⟨(R (R Z2139 u44 44) u46 46),Z6722,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z3124 57),Z7738,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z628,Z4400,Z628,Z628⟩,⟨Z1528,(R (R Z5485 u22 22) u124 124),Z1528,Z1528⟩,⟨(R u57 Z2497 57),(R Z6937 u80 80),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3375⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4672,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6066,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7139 u46 46) u110 110),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z872 65),Z4692,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1727,Z6071,Z1727,Z1727⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7160 u46 46) u110 110),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z163 u8 8),Z3825,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1139,(R Z5093 u22 22),Z1139,Z1139⟩,⟨(R u101 Z1896 101),Z6358,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u128 Z2899 128),(R (R Z7431 u80 80) u88 88),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z478,Z4172,Z478,Z478⟩,⟨(R u27 Z1377 27),Z5223,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2147 108),Z6745,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3142 121),(R (R Z7756 u46 46) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4424,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1535,(R (R Z5503 u22 22) u124 124),Z1535,Z1535⟩,⟨Z2537,(R Z6947 u88 88),Z2537,Z2537⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z921,Z4924,Z921,Z921⟩,⟨Z1787,Z6130,Z1787,Z1787⟩,⟨Z2794,(R (R (R Z7232 u46 46) u88 88) u110 110),Z2794,Z2794⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3862,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1157,Z5123,Z1157,Z1157⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R (R Z6469 u46 46) u88 88) u110 110),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z2939 121),(R (R (R Z7477 u46 46) u80 80) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z504,Z4236,Z504,Z504⟩,⟨Z1394,(R Z5319 u22 22),Z1394,Z1394⟩,⟨(R u108 Z2254 108),Z6796,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3202⟩,⟨⟨Z685,Z4496,Z685,Z685⟩,⟨Z1552,(R Z5829 u124 124),Z1552,Z1552⟩,⟨(R u116 Z2578 116),Z6993,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z964 91),Z4987,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6202,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2824,(R (R Z7280 u46 46) u110 110),Z2824,Z2824⟩⟩,⟨⟨(R Z326 u5 5),Z4056,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5165,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2016,(R (R Z6547 u46 46) u110 110),Z2016,Z2016⟩,⟨(R u57 Z2955 57),(R (R Z7540 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4296,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1428 91),(R Z5424 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6846,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u47 Z733 47),Z4560,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u91 Z1590 91),Z5996,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2623 116),(R (R Z7047 u46 46) u110 110),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3783,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1013 u52 52),(R Z5070 u124 124),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1860 116),(R Z6294 u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2862,Z7367,Z2862,Z2862⟩⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,⟨Z1329,(R Z5191 u124 124),Z1329,Z1329⟩,⟨Z2086,(R (R Z6606 u46 46) u110 110),Z2086,Z2086⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z7665 u88 88),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4356 u22 22),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1504,(R Z5453 u22 22),Z1504,Z1504⟩,⟨(R u47 Z2403 47),Z6915,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3337⟩,⟨⟨Z787,Z4628,Z787,Z787⟩,⟨(R Z1631 u64 64),(R Z6042 u80 80),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2692 116),(R Z7108 u88 88),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z4708,Z887,Z887⟩,⟨(R Z1737 u38 38),(R (R Z6079 u46 46) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7190 u80 80) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z172 72),Z3832,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z5099 u22 22) u124 124),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1901 101),Z6368,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2923 57),(R Z7445 u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z483,Z4188,Z483,Z483⟩,⟨(R u91 Z1381 91),Z5243,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2159 108),Z6754,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3158,Z7774,Z3158,Z3158⟩⟩,⟨⟨Z668,Z4444,Z668,Z668⟩,⟨Z1539,Z5510,Z1539,Z1539⟩,⟨Z2558,Z6956,Z2558,Z2558⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(R Z4934 u124 124),Z927,Z927⟩,⟨Z1811,(R (R Z6146 u46 46) u110 110),Z1811,Z1811⟩,⟨Z2800,Z7248,Z2800,Z2800⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3868,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1194,Z5136,Z1194,Z1194⟩,⟨(R u37 Z1970 37),(R Z6488 u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2943 121),(R Z7504 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z509,Z4252,Z509,Z509⟩,⟨(R u27 Z1398 27),(R Z5325 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2262 108),(R Z6819 u88 88),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u47 Z3231 47)⟩,⟨⟨Z703,Z4512,Z703,Z703⟩,⟨(R u27 Z1559 27),Z5954,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2582 116),(R (R Z7003 u46 46) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z973 91),(R Z5039 u124 124),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1848,Z6222,Z1848,Z1848⟩,⟨Z2830,(R Z7297 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z334 72),Z4068,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1254,Z5174,Z1254,Z1254⟩,⟨(R (R Z2034 u8 8) u38 38),Z6570,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z7555 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4312,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1456 21),(R Z5430 u22 22),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z2322 101),(R (R Z6857 u46 46) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z761,Z4576,Z761,Z761⟩,⟨(R u91 Z1597 91),Z6000,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,(R (R Z7062 u46 46) u110 110),Z2632,Z2632⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3789,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1019 116),Z5074,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6314 u80 80),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z7386 u46 46) u110 110),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4130 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5201,Z1347,Z1347⟩,⟨(R u121 Z2102 121),(R (R Z6662 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z3106 57),(R (R Z7691 u46 46) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4372,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1512,(R Z5463 u22 22),Z1512,Z1512⟩,⟨(R u47 Z2408 47),Z6923,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3352⟩,⟨⟨Z796,Z4644,Z796,Z796⟩,⟨(R (R Z1653 u80 80) u88 88),Z6047,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7118,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z906 u22 22),(R Z4724 u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1762,Z6093,Z1762,Z1762⟩,⟨Z2764,(R Z7199 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z180 72),Z3839,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1147 u88 88),Z5104,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1932 101),Z6372,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2930 121),(R Z7453 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z488,Z4204,Z488,Z488⟩,⟨(R u91 Z1385 91),Z5294,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 Z2181 47),(R Z6779 u80 80),(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7805 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z672,(R Z4460 u124 124),Z672,Z672⟩,⟨Z1543,Z5547,Z1543,Z1543⟩,⟨(R Z2562 u52 52),(R Z6974 u88 88),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z4952 u22 22),Z932,Z932⟩,⟨Z1815,Z6170,Z1815,Z1815⟩,⟨Z2804,Z7255,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z287 72),Z3876,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5146,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),(R (R Z6510 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2947 57),(R (R Z7516 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4264,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z5341,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2271 108),(R Z6826 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 Z3246 128)⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4528,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u27 Z1566 27),(R Z5970 u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2592,Z7013,Z2592,Z2592⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z982 91),Z5059,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6250,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2841,Z7311,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z383 72),Z4084,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5179,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u72 Z2052 72),(R (R Z6579 u46 46) u110 110),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R Z2998 u124 124),(R Z7644 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z570,(R Z4328 u22 22),Z570,Z570⟩,⟨(R Z1494 u85 85),(R Z5436 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u47 Z2388 47),Z6881,(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4596,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1608,(R (R Z6008 u46 46) u110 110),Z1608,Z1608⟩,⟨(R u116 Z2676 116),(R Z7072 u80 80),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1031 116),Z5084,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6319 u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u116 Z2886 116),(R Z7403 u80 80),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,⟨Z1355,(R Z5213 u22 22),Z1355,Z1355⟩,⟨Z2126,(R (R Z6667 u46 46) u110 110),Z2126,Z2126⟩,⟨(R u57 Z3117 57),(R (R Z7721 u46 46) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z618,Z4388,Z618,Z618⟩,⟨(R Z1524 u22 22),(R Z5480 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z6934 u80 80) u88 88),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3359⟩,⟨⟨(R Z802 u8 8),Z4660,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6058,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2703 37),(R (R Z7131 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4905,Z913,Z913⟩,⟨Z1773,Z6106,Z1773,Z1773⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7209 u46 46) u110 110),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z186 72),Z3858,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 Z1151 21),(R Z5112 u124 124),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1938 101),Z6390,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2934 121),(R (R (R Z7462 u46 46) u80 80) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z498,Z4220,Z498,Z498⟩,⟨(R u91 Z1390 91),(R Z5315 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2205 108),(R Z6790 u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3193⟩,⟨⟨Z677,Z4476,Z677,Z677⟩,⟨Z1548,Z5596,Z1548,Z1548⟩,⟨(R u116 Z2568 116),Z6982,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z4964 u22 22),Z936,Z936⟩,⟨Z1822,Z6194,Z1822,Z1822⟩,⟨Z2810,Z7263,Z2810,Z2810⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1208,Z5159,Z1208,Z1208⟩,⟨(R u101 Z1996 101),Z6538,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2951 57),Z7529,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z534,Z4280,Z534,Z534⟩,⟨(R u91 Z1422 91),(R Z5420 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6839,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,(R u128 Z3294 128)⟩,⟨⟨Z724,(R Z4544 u124 124),Z724,Z724⟩,⟨(R u91 Z1580 91),Z5989,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2616 u52 52),Z7034,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3775,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1000,Z5065,Z1000,Z1000⟩,⟨(R u116 Z1856 116),(R (R Z6270 u46 46) u110 110),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2855,(R (R (R Z7337 u46 46) u88 88) u110 110),Z2855,Z2855⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4100,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5187 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2058,Z6591,Z2058,Z2058⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7657 u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4344 u22 22),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1499 u85 85),(R Z5445 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u47 Z2394 47),(R Z6905 u88 88),(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3322⟩,⟨⟨Z780,(R Z4612 u124 124),Z780,Z780⟩,⟨Z1623,Z6035,Z1623,Z1623⟩,⟨(R u116 Z2683 116),Z7086,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5089 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1892 101),(R (R (R Z6327 u46 46) u80 80) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2891 116),(R (R Z7424 u80 80) u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z469,Z4156,Z469,Z469⟩,⟨(R u27 Z1363 27),(R Z5217 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z6725 u46 46) u110 110),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z3132 121),Z7739,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z630,Z4404,Z630,Z630⟩,⟨Z1529,(R Z5487 u22 22),Z1529,Z1529⟩,⟨Z2511,(R Z6938 u80 80),Z2511,Z2511⟩,Z3376⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4676,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6067,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),Z7142,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36547 ok36547)
