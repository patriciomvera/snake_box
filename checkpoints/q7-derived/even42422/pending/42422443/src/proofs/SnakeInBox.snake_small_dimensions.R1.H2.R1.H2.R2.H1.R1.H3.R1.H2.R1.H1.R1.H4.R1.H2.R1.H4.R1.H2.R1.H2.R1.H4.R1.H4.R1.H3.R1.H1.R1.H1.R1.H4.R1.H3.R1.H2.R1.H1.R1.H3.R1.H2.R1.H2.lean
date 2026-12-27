import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s38836 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293515) (lf 90119) (lf 90119)) (node (lf 10773348927599370608674) (lf 864783497096069160) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 21744091208) (lf 1062927585371848718) (lf 21744091208) (lf 21744091208)) (node (lf 1639378441399517284) (lf 8117306067439661121562) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13758734493) (lf 3539325) (lf 13758734493) (lf 13758734493)) (node (lf 1450157) (lf 9371900836136794882072) (lf 1450157) (lf 1450157)) (node (lf 6107603027) (lf 990888683031461936) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 7305703376888051138596) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 6862999537914772619308) (lf 483379) (lf 483379)) (node (lf 12839492374438441861204) (lf 7305550239107557474312) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1139548161054703836) (lf 1062958370958999622) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228112399) (lf 1035937878545055816) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504365) (lf 1080987069293789256) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497681061) (lf 693632411967373326) (lf 130307497681061) (lf 130307497681061)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3244381) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 864793392700719162) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453641) (lf 1112479278651703328) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007367613317292) (lf 891797393983979546) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113811198713999) (lf 107214867136570) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585039) (lf 7379472334386467536924) (lf 61027123585039) (lf 61027123585039)) (node (lf 134155184283858) (lf 135804450734140) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443416757) (lf 891802894763343908) (lf 16443416757) (lf 16443416757))) (node (node (lf 828750302635278472) (lf 900827139401121836) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515699) (lf 1080973873275011116) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811278492) (lf 6051252706886319079432) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023841401) (lf 1071977666184069212) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 35736342732825) (lf 1117010368419266646) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899919687724) (lf 806229004821676040) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16040911047) (lf 738668408241160206) (lf 16040911047) (lf 16040911047)) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3424615) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145800) (lf 131956428898400) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925325) (lf 1071955128343183392) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 8707601881097975398432) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1204243) (lf 900827138058944536) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 9298023790048298139676) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101239497) (lf 120958292295760) (lf 15101239497) (lf 15101239497)) (node (lf 8389615675) (lf 96765613670448) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983952629915) (lf 878307492533633076) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 7822284277342989189172) (lf 4362543157) (lf 4362543157)) (node (lf 12913288354633530064926) (lf 738665114269679624) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3326211)) (node (node (lf 123705863938201) (lf 1117019164512288870) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 891811141637423112) (lf 17114341567) (lf 17114341567)) (node (lf 16711983305) (lf 990869989521588238) (lf 16711983305) (lf 16711983305)) (lf 3424567))) (node (node (node (lf 110510650499207) (lf 3359091) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550791341) (lf 9371648634557661675544) (lf 12550791341) (lf 12550791341)) (node (lf 647239) (lf 990882085961695268) (lf 647239) (lf 647239)) (node (lf 2056437) (lf 891800692518862880) (lf 2056437) (lf 2056437))) (node (node (lf 1243039680132513810) (lf 1026906483658555403) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 106114751783057) (lf 7379562407478526738462) (lf 106114751783057) (lf 106114751783057)) (node (lf 761947) (lf 1071977664975962163) (lf 761947) (lf 761947)) (node (lf 68727732019261) (lf 108857020432444) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506840682651) (lf 1135014320964337722) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 9298023806540972556346) (lf 16711688377) (lf 16711688377)) (node (lf 6778806307) (lf 8707754990291166740488) (lf 6778806307) (lf 6778806307)) (lf 3195157)) (node (node (lf 10699552943005363372067) (lf 810733704497758236) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 96716463925156082222497824) (lf 74775381598216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449960547) (lf 8781713106670514438158) (lf 7449960547) (lf 7449960547)) (lf 3408193)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 900814493138354220) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 806234503587856410) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639378441399468076) (lf 7305703371390492999706) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 112161730035856) (lf 3539327) (lf 112161730035856) (lf 112161730035856)) (node (lf 1941677) (lf 6420178592157042720796) (lf 1941677) (lf 1941677)) (node (lf 14698602707) (lf 1071955129416925232) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 8781442902787499622436) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797321) (lf 900827139132686376) (lf 2214797321) (lf 2214797321)) (node (lf 1532083) (lf 8412526040109193527340) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441811996) (lf 8781289765007005958152) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658083963) (lf 8781641079862801956934) (lf 8658083963) (lf 8658083963))) (node (node (lf 105014166282383) (lf 1144024269602144328) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 1080987070099095636) (lf 68723570860077) (lf 68723570860077)) (node (lf 134706081079461) (lf 8707556835206096961550) (lf 134706081079461) (lf 134706081079461)) (lf 3391779))) (node (node (node (lf 1351813) (lf 3162463) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 1026926277821235264) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 1112485875721568288) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 990876586591518746) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837191354318991) (lf 123158389719136) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11142328850567594819598) (lf 7084333436405832597532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839052823) (lf 135805524607036) (lf 5839052823) (lf 5839052823)) (node (lf 974935) (lf 90168544067620) (lf 974935) (lf 974935))) (node (node (lf 85232590831888008332066826) (lf 131954482970668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023609) (lf 9298185928430976794668) (lf 2023609) (lf 2023609)) (node (lf 8523620439) (lf 720650712538939400) (lf 8523620439) (lf 8523620439)) (lf 70927023808577)) (node (node (lf 10625756967207516225564) (lf 1035951072684589152) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592315) (lf 738665109102297096) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 8707601871202370748430) (lf 131407143297191) (lf 131407143297191)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 11879653543) (lf 1135032460087623780) (lf 11879653543) (lf 11879653543)) (node (lf 1794243) (lf 1112485875990003748) (lf 1794243) (lf 1794243)) (node (lf 9372026984762097385646) (lf 7305703374689027883040) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570224147) (lf 131954482806808) (lf 5570224147) (lf 5570224147)) (node (lf 26941189365801) (lf 1144046257217454108) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295834777) (lf 130849266335795) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 8781541988576371720240) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830107) (lf 1026927929504596020) (lf 2214830107) (lf 2214830107)) (node (lf 4362543145) (lf 9298023803242437673012) (lf 4362543145) (lf 4362543145)) (node (lf 6510321697) (lf 8117360100739585015816) (lf 6510321697) (lf 6510321697)) (lf 3211529)) (node (node (lf 106113677861009) (lf 138554572824700) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819226783) (lf 990890333439754248) (lf 12819226783) (lf 12819226783)) (node (lf 16712081577) (lf 891790796914212878) (lf 16712081577) (lf 16712081577)) (lf 3359035))) (node (node (node (lf 110512261177481) (lf 3539315) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772115119) (lf 1080950782188306456) (lf 15772115119) (lf 15772115119)) (node (lf 647183) (lf 1071955128611618852) (lf 647183) (lf 647183)) (node (lf 2023651) (lf 891800695740088352) (lf 2023651) (lf 2023651))) (node (node (lf 5838675991) (lf 1116999920441557020) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766673) (lf 1080987066475216926) (lf 106114751766673) (lf 106114751766673)) (node (lf 1007707) (lf 120958292590684) (lf 1007707) (lf 1007707)) (node (lf 70926889361469) (lf 108860241657916) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 8265042170506912530496) (lf 34638710399003) (lf 34638710399003)) (node (lf 15772475619) (lf 1062924286098538504) (lf 15772475619) (lf 15772475619)) (lf 3227927)) (node (node (lf 1859747) (lf 810734804009386014) (lf 1859747) (lf 1859747)) (node (lf 869299194036617376) (lf 806241099852414990) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16846266603) (lf 6493974574551758274586) (lf 16846266603) (lf 16846266603)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 864786795630952494) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093634) (lf 135800021450778) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507057823917) (lf 8781442897289941483546) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593097067773902854) (lf 109964249595915) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906218149) (lf 1080950782456741916) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 135801498239024) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 990882084149493796) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428900450345598984) (lf 1026927928699289640) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639461) (lf 7084387488397454164012) (lf 3825639461) (lf 3825639461)) (node (lf 139103322218709) (lf 6493947543058389352456) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833455) (lf 1062970465587003472) (lf 8523833455) (lf 8523833455))) (node (node (lf 855771900802187414) (lf 1035944475614822484) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723839311925) (lf 1135039062526099552) (lf 68723839311925) (lf 68723839311925)) (node (lf 61029808136231) (lf 720654009731645454) (lf 61029808136231) (lf 61029808136231)) (lf 3195173))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 1144019868133081152) (lf 22542605918217) (lf 22542605918217)) (node (lf 647179) (lf 891800695136108576) (lf 647179) (lf 647179)) (node (lf 13503584176538181550126) (lf 8707854079378573721626) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456911) (lf 136352529252472) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155279) (lf 1080962877084827676) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108003719927611542) (lf 16576938044) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023639) (lf 8781713118765142343716) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 900827139535339566) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 9372080991117006307372) (lf 1564839) (lf 1564839)) (node (lf 8523571287) (lf 720650715760164872) (lf 8523571287) (lf 8523571287)) (lf 70926889394241)) (node (node (lf 123705863954589) (lf 1135030264486920288) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341807) (lf 792708304630841352) (lf 4228341807) (lf 4228341807)) (node (lf 15504023721) (lf 7305703364793423233038) (lf 15504023721) (lf 15504023721)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 11879653541) (lf 1135043455203901560) (lf 11879653541) (lf 11879653541)) (node (lf 15906611405) (lf 891811143516471332) (lf 15906611405) (lf 15906611405)) (node (lf 16175194289) (lf 8781442900588476366880) (lf 16175194289) (lf 16175194289))) (node (node (lf 5704458259) (lf 878288799225069596) (lf 5704458259) (lf 5704458259)) (node (lf 11215908654132681343016) (lf 6641602572536254922782) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711950489) (lf 8590590003) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 1071953475720052784) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241361947) (lf 1144021519816441908) (lf 6241361947) (lf 6241361947)) (node (lf 8120639529) (lf 1080987067951611956) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313297) (lf 891787497708158984) (lf 70925010313297) (lf 70925010313297)) (lf 3326217)) (node (node (lf 8264866511433774596240) (lf 1144052856904466556) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738356162593) (lf 1062924286836965384) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117024664420122792) (lf 891790800135438350) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3506491))) (node (node (node (lf 7379454317793767399558) (lf 3424633) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128655344107682) (lf 7084360455804573614104) (lf 128655344107682) (lf 128655344107682)) (node (lf 16040714383) (lf 98418102337584) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 87969520812064) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607913) (lf 7084324435803647606824) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853147) (lf 1112519965682810988) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658288700) (lf 8590590012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214846487) (lf 1116999922857476160) (lf 2214846487) (lf 2214846487)) (node (lf 11585104751532957909018) (lf 9298167925027583557696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693667) (lf 8781641045777941495816) (lf 7315693667) (lf 7315693667)) (lf 3162395)) (node (node (lf 29140078338083) (lf 1008893187614048286) (lf 29140078338083) (lf 29140078338083)) (node (lf 869299194036617376) (lf 78070694699022) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1958123) (lf 8117288053041151606810) (lf 1958123) (lf 1958123)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 864790094165835828) (lf 2751782947) (lf 2751782947)) (node (lf 8486466157489704943750) (lf 1071941381091909658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368016167084) (lf 990876586591354906) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87420906365063) (lf 107213659177000) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637904994319) (lf 8486258964412544385052) (lf 34637904994319) (lf 34637904994319)) (node (lf 761941) (lf 12013142076) (lf 761941) (lf 761941)) (node (lf 16980549845) (lf 891802891542118436) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715631349897) (lf 1144021519011135528) (lf 101715631349897) (lf 101715631349897)) (node (lf 134152768102578) (lf 1080969475228434476) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053717661) (lf 8117261021547782684680) (lf 139103053717661) (lf 139103053717661)) (node (lf 140204511772910) (lf 129750962896976) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 18144022470681) (lf 1144030866671910996) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810925) (lf 1144050660901109880) (lf 68723570810925) (lf 68723570810925)) (node (lf 13208400242012120989734) (lf 8707583856803861233678) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3391845) (lf 4764852231) (lf 4764852231)) (node (lf 31338833158153) (lf 131954818285640) (lf 31338833158153) (lf 31338833158153)) (node (lf 1486246157188972554) (lf 990890335050367008) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203907735727) (lf 738678303845810208) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456905) (lf 878294296514854936) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 7822284264148849655836) (lf 16040452263) (lf 16040452263)) (node (lf 15101255881) (lf 1112510067527876678) (lf 15101255881) (lf 15101255881)) (node (lf 2040053) (lf 96762392444976) (lf 2040053) (lf 2040053))) (node (node (lf 102815008776339) (lf 131954482987054) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023591) (lf 1144046258425413678) (lf 2023591) (lf 2023591)) (node (lf 12913288357932333449294) (lf 738665111048454152) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 14167680482238152835136)) (node (node (lf 106113677910161) (lf 1117018065000661092) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341871) (lf 74770817638408) (lf 8523341871) (lf 8523341871)) (node (lf 16711999657) (lf 8781442890692871716878) (lf 16711999657) (lf 16711999657)) (lf 3473717))) (node (node (node (lf 1188989885655097350) (lf 3260783) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12416589993) (lf 6641530511643681980440) (lf 12416589993) (lf 12416589993)) (node (lf 5436465223) (lf 90167940087844) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 990879885126238240) (lf 958563) (lf 958563))) (node (node (lf 5704687641) (lf 878307490923020316) (lf 5704687641) (lf 5704687641)) (node (lf 1369129474381414440) (lf 1080958479172468766) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117010369560772760) (lf 1062970465587003443) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9372081034554964132026) (lf 990888683635441712) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384602653) (lf 1008913531397734458) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 1144046258828066868) (lf 12416622745) (lf 12416622745)) (node (lf 15101304993) (lf 1071931485487333384) (lf 15101304993) (lf 15101304993)) (lf 3260687)) (node (node (lf 8265006124671490523280) (lf 1134990678645768216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 70922862567473) (lf 1071931486091722760) (lf 70922862567473) (lf 70922862567473)) (node (lf 1117024664285675688) (lf 78073916162062) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3309885))) (node (node (node (lf 11611119761) (lf 3187075) (lf 11611119761) (lf 11611119761)) (node (lf 59926672416805) (lf 7822284261949826400280) (lf 59926672416805) (lf 59926672416805)) (node (lf 184723389923400) (lf 98418102501424) (lf 184723389923400) (lf 184723389923400)) (node (lf 9224480056518695862450) (lf 8781713116566119088160) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 1026927928028200990) (lf 14429642899) (lf 14429642899)) (node (lf 8855234388183685070992) (lf 9298023796645367906344) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1810525) (lf 5903597689503081414664) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 1071986461069115452) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 17044242358287) (lf 963880284506996808) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738222026805) (lf 1144046259633373248) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564517) (lf 1071931486695702536) (lf 7852564517) (lf 7852564517)) (lf 3293467)) (node (node (lf 55528894308389) (lf 1144001176435408926) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 990869989521514510) (lf 1859779) (lf 1859779)) (node (lf 68726792478821) (lf 6493992588950267789338) (lf 68726792478821) (lf 68726792478821)) (lf 3162443))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 155655) (lf 155655)) (node (lf 10773348927599370633253) (lf 131952670801960) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 178127595274312) (lf 98415821193230) (lf 178127595274312) (lf 178127595274312)) (node (lf 1639370194860933164) (lf 8707601877799440515098) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 94568470151300) (lf 3383707) (lf 94568470151300) (lf 94568470151300)) (node (lf 15906250925) (lf 1080987066072563736) (lf 15906250925) (lf 15906250925)) (node (lf 12470404365078758055954) (lf 1062947930162167856) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8121131061) (lf 792723699739787300) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797335) (lf 878296496611885096) (lf 2214797335) (lf 2214797335)) (node (lf 417827) (lf 7084360466799689891884) (lf 417827) (lf 417827)) (node (lf 12839366271999406669852) (lf 639585919246123016) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104597410012) (lf 1071965570347958342) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 88521357615255) (lf 131954818703432) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504349) (lf 9371954905720602493000) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443613413) (lf 7305604285601620901902) (lf 16443613413) (lf 16443613413)) (lf 3211553))) (node (node (node (lf 873787397950718084) (lf 3277149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 1135009370343440442) (lf 11745435815) (lf 11745435815)) (node (lf 5436416009) (lf 792721498770374688) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 8707755000186771390490) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908614) (lf 107215269789760) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11142112670088899641358) (lf 7822194192156302082076) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1761367) (lf 129749620326451) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 990882084149657636) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 954870334929666092) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 9298113870836938735660) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 6493974564656153624584) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841377) (lf 1071986462277091436) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 53330676293657) (lf 1135024766928781398) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919622172) (lf 693629117391912968) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040911015) (lf 7305649321597894688782) (lf 16040911015) (lf 16040911015)) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3457383) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 1117015862554853472) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695939) (lf 1071944680231256096) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017710) (lf 8781388857392947822624) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 188435) (lf 954870333587488792) (lf 188435) (lf 188435)) (node (lf 131404458745999) (lf 9371810766343270563868) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950549) (lf 135804450734160) (lf 16711950549) (lf 16711950549)) (node (lf 8523833451) (lf 891809488611885104) (lf 8523833451) (lf 8523833451))) (node (node (lf 981886983818403986) (lf 900827139937992756) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 8265006135112823734324) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 792708305234821128) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 106113677893777) (lf 1135033563021803622) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325103) (lf 1112497968739041288) (lf 12819325103) (lf 12819325103)) (node (lf 16711983273) (lf 1062927584633257998) (lf 16711983273) (lf 16711983273)) (lf 3473719))) (node (node (node (lf 110510650499205) (lf 3391859) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772016813) (lf 6346391613663047041048) (lf 15772016813) (lf 15772016813)) (node (lf 7449731143) (lf 1112510065246175268) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 8117459193125526880288) (lf 2007251) (lf 2007251))) (node (node (lf 1243039680132513816) (lf 1026927927893983260) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 132504104607919) (lf 8265006123018195828766) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241869907) (lf 1071977669606621276) (lf 6241869907) (lf 6241869907)) (node (lf 68727731888189) (lf 990900775847247932) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14832345243) (lf 900827140743299136) (lf 14832345243) (lf 14832345243)) (node (lf 12416524441) (lf 1080987068354265146) (lf 12416524441) (lf 12416524441)) (node (lf 7181492323) (lf 8781541966586139164680) (lf 7181492323) (lf 7181492323)) (lf 3227925)) (node (node (lf 11208532131) (lf 954848892573876252) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241696) (lf 806232303759261710) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255299691) (lf 1062927585975828494) (lf 8255299691) (lf 8255299691)) (lf 3440961)))) (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 1026915282704957484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664488512367419398) (lf 806241100657721370) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139104396091627) (lf 792718202181648410) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112161730035844) (lf 3277185) (lf 112161730035844) (lf 112161730035844)) (node (lf 11879686309) (lf 6641539521041959993372) (lf 11879686309) (lf 11879686309)) (node (lf 14430134419) (lf 96765613596720) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 792723702961012772) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825475609) (lf 954870334661230632) (lf 3825475609) (lf 3825475609)) (node (lf 1466531) (lf 1080962878158569516) (lf 1466531) (lf 1466531)) (node (lf 139103322218715) (lf 639585922467348488) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658083951) (lf 990900778263347270) (lf 8658083951) (lf 8658083951))) (node (node (lf 105014032031887) (lf 963886881576763476) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860061) (lf 1080987070233313366) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008066820260004) (lf 8781343811501069385742) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457315))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 131954281414720) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646729) (lf 98417028595744) (lf 1646729) (lf 1646729)) (node (lf 13503584176538450182222) (lf 1062934181703188506) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 927837191354310790) (lf 125357412974692) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819243183) (lf 6862999529118679597084) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 130849266171955) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 8707854084876131860516) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897477251082) (lf 1116999921515298860) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564851) (lf 1117024660526923820) (lf 1564851) (lf 1564851)) (node (lf 6510272543) (lf 8117288043145546956808) (lf 6510272543) (lf 6510272543)) (lf 70927023611969)) (node (node (lf 10625756967207516225560) (lf 131956428505099) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592303) (lf 806234502379896840) (lf 4362592303) (lf 4362592303)) (node (lf 9076870067985174806694) (lf 8781388847497343172622) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 11342766217) (lf 1144039659342381156) (lf 11342766217) (lf 11342766217)) (node (lf 1925315) (lf 98417297031204) (lf 1925315) (lf 1925315)) (node (lf 9372022478413690945710) (lf 792721500716531744) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 1116999920173121560) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 9372080982320913285148) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711852185) (lf 130853897093200) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 891809491833110576) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537319477275) (lf 131954483036212) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543129) (lf 9371810779537410097204) (lf 4362543129) (lf 4362543129)) (node (lf 8657838161) (lf 8707655911099364409352) (lf 8657838161) (lf 8657838161)) (lf 3227913)) (node (node (lf 123705863905425) (lf 139654084452478) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325167) (lf 1112510063367127048) (lf 17114325167) (lf 17114325167)) (node (lf 16174882985) (lf 8117459183229922230286) (lf 16174882985) (lf 16174882985)) (lf 3391803))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102266259734690) (lf 8412471985918548705304) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731087) (lf 1112519960850972708) (lf 7449731087) (lf 7449731087)) (node (lf 2023635) (lf 990879885126402080) (lf 2023635) (lf 2023635))) (node (node (lf 5838725143) (lf 1135014318951071772) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607917) (lf 9371954882630858309662) (lf 132504104607917) (lf 132504104607917)) (node (lf 745499) (lf 135804451029084) (lf 745499) (lf 745499)) (node (lf 68727329366109) (lf 120952453726268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022454287) (lf 1026927930309902400) (lf 18144022454287) (lf 18144022454287)) (node (lf 67624059232283) (lf 1080973874617188416) (lf 67624059232283) (lf 67624059232283)) (node (lf 15504007331) (lf 1071931485487497224) (lf 15504007331) (lf 15504007331)) (lf 3375385)) (node (node (lf 1351717) (lf 864777999537930270) (lf 1351717) (lf 1351717)) (node (lf 106115624272048) (lf 98415820636174) (lf 106115624272048) (lf 106115624272048)) (node (lf 1941739) (lf 720660606801412122) (lf 1941739) (lf 1941739)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 963865987433283630) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 990890334647713818) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091565) (lf 792718205402873882) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105863866925062) (lf 107212585435160) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 108863664209980) (lf 6241820755) (lf 6241820755)) (node (lf 16712114389) (lf 1062939679261163556) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 131954482937896) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094074917) (lf 9297996777246626889772) (lf 4094074917) (lf 4094074917)) (node (lf 123709890928797) (lf 693629113432489992) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833407) (lf 1071977664975962192) (lf 8523833407) (lf 8523833407))) (node (node (lf 855771900802187406) (lf 131955624009812) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738221912093) (lf 1144046261780856928) (lf 35738221912093) (lf 35738221912093)) (node (lf 13208400242012121219142) (lf 7305631307199385174030) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3342687) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 954873081829687368) (lf 26940786663433) (lf 26940786663433)) (node (lf 876635) (lf 1112497970349654048) (lf 876635) (lf 876635)) (node (lf 140203907735783) (lf 8781641055673546145818) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520417992841) (lf 138551552508028) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458762415) (lf 9371756723147742019612) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101255893) (lf 108863664291910) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 1062939680603734052) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 954870335063883822) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564823) (lf 9150422825756193669166) (lf 1564823) (lf 1564823)) (node (lf 6107619359) (lf 6493992579054663139336) (lf 6107619359) (lf 6107619359)) (lf 70926620958785)) (node (node (lf 88521357598865) (lf 1144037463741677664) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228341791) (lf 806241099449761800) (lf 4228341791) (lf 4228341791)) (node (lf 16712081639) (lf 792711605111881742) (lf 16712081639) (lf 16712081639)) (lf 3326257))) (node (node (node (lf 22541666164743) (lf 3342701) (lf 22541666164743) (lf 22541666164743)) (node (lf 101716168319113) (lf 1144050654458658936) (lf 101716168319113) (lf 101716168319113)) (node (lf 1810637) (lf 891802894159364132) (lf 1810637) (lf 1810637)) (node (lf 16175177905) (lf 792721503937757216) (lf 16175177905) (lf 16175177905))) (node (node (lf 3557007379) (lf 878294296783290396) (lf 3557007379) (lf 3557007379)) (node (lf 1369121227842879528) (lf 7084324430306089467934) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711753881) (lf 12013535312) (lf 16711753881) (lf 16711753881)) (node (lf 17114816699) (lf 96765613834288) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569883) (lf 878307492936286266) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 9298167918430513791028) (lf 8120639513) (lf 8120639513)) (node (lf 53332555735073) (lf 74772159889416) (lf 53332555735073) (lf 53332555735073)) (lf 3162383)) (node (node (lf 8265006124671624773784) (lf 711652313672171544) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862583857) (lf 1112518859460280328) (lf 70922862583857) (lf 70922862583857)) (node (lf 1080990369708572840) (lf 990869989521752078) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3178813))) (node (node (node (lf 7379454317793767399556) (lf 3449251) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128655344124066) (lf 7379508360984463310872) (lf 128655344124066) (lf 128655344124066)) (node (lf 130855776862350) (lf 96765009690672) (lf 130855776862350) (lf 130855776862350)) (node (lf 1859795) (lf 8707854082677108604960) (lf 1859795) (lf 1859795))) (node (node (lf 10268893319) (lf 954870333990141982) (lf 10268893319) (lf 10268893319)) (node (lf 132503030800529) (lf 7822194198753371848744) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569883) (lf 129754385612908) (lf 14698569883) (lf 14698569883)) (node (lf 114852565098911132447113276) (lf 1062970465587003452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636831121423) (lf 1135014321366990912) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325083) (lf 9371954901322555981888) (lf 12819325083) (lf 12819325083)) (node (lf 6778806309) (lf 990866693402886152) (lf 6778806309) (lf 6778806309)) (lf 3195163)) (node (node (lf 55528894275619) (lf 1026907586123563038) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115221553312) (lf 98415820800014) (lf 106115221553312) (lf 106115221553312)) (node (lf 1925347) (lf 8707583863400931000346) (lf 1925347) (lf 1925347)) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 900818891184865332) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 738678303241830432) (lf 1646665) (lf 1646665)) (node (lf 8855504637150434525356) (lf 1062934181703024666) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96216999387271) (lf 107213927612460) (lf 96216999387271) (lf 96216999387271)) (node (lf 61027123601455) (lf 6641602571436743295004) (lf 61027123601455) (lf 61027123601455)) (node (lf 958549) (lf 7986610236) (lf 958549) (lf 958549)) (node (lf 16980549813) (lf 8117459195324550135844) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780617) (lf 878300894926897196) (lf 10805780617) (lf 10805780617)) (node (lf 1098979476296319140) (lf 9298023798844391161900) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344076) (lf 8707556831907562078216) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1148555360443678910) (lf 130850474541136) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 35736342749213) (lf 1008923977362178134) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810909) (lf 1144052859924365436) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563297027211302) (lf 8781370833098833657870) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375401))) (node (node (node (lf 4764917767) (lf 3457381) (lf 4764917767) (lf 4764917767)) (node (lf 31339370061833) (lf 1135017066924834888) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695949) (lf 1062947929088426016) (lf 1695949) (lf 1695949)) (node (lf 132507191861423) (lf 7305649331493499338784) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 11879587985) (lf 878296495538143256) (lf 11879587985) (lf 11879587985)) (node (lf 12819226767) (lf 8265006121918684200988) (lf 12819226767) (lf 12819226767)) (node (lf 16711950551) (lf 1062958375723958342) (lf 16711950551) (lf 16711950551)) (node (lf 2039993) (lf 990888681219260464) (lf 2039993) (lf 2039993))) (node (node (lf 120409073901723) (lf 1116999921649516590) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 7084387492795500675124) (lf 2023575) (lf 2023575)) (node (lf 12913153246644708950046) (lf 8117306057544056471560) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3162371)) (node (node (lf 123705863954577) (lf 1135032463510175844) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575611) (lf 98415417982984) (lf 12953575611) (lf 12953575611)) (node (lf 16712081637) (lf 792711608333107214) (lf 16712081637) (lf 16712081637)) (lf 3506485))) (node (node (node (lf 1188989886728839174) (lf 3285391) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11879653513) (lf 7084252369413516525592) (lf 11879653513) (lf 11879653513)) (node (lf 663631) (lf 135800692539428) (lf 663631) (lf 663631)) (node (lf 679987) (lf 1062937480237908000) (lf 679987) (lf 679987))) (node (node (lf 5704687645) (lf 900827138327379996) (lf 5704687645) (lf 5704687645)) (node (lf 106114751783085) (lf 1080959578684112926) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867253129368) (lf 1062970470351863900) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2072701) (lf 8781713125362212110384) (lf 2072701) (lf 2072701))) (node (node (lf 6241624093) (lf 1026927929907249210) (lf 6241624093) (lf 6241624093)) (node (lf 16711622837) (lf 8265006138411358617658) (lf 16711622837) (lf 16711622837)) (node (lf 15101296800) (lf 74775381114888) (lf 15101296800) (lf 15101296800)) (lf 3293455)) (node (node (lf 1335331) (lf 711654512695427100) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 1112519958971924488) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925227) (lf 8707854072781503954958) (lf 1925227) (lf 1925227)) (lf 3326269))) (node (node (node (lf 13758603409) (lf 3219847) (lf 13758603409) (lf 13758603409)) (node (lf 59927477755949) (lf 1080969473886257176) (lf 59927477755949) (lf 59927477755949)) (node (lf 184724396580942) (lf 135801497845808) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007157) (lf 1062937481580478496) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 131954482855966) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497320592) (lf 8412616109902717845544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 68725987057755) (lf 6051171642093026263048) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105000128748) (lf 129750962896956) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 34636696870927) (lf 1008916274136809483) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738222026797) (lf 9371900862525073948744) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604257418382426148) (lf 5903651735997144842254) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3326235)) (node (node (lf 55528894341157) (lf 774711504548495400) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778691657) (lf 990869991333789710) (lf 6778691657) (lf 6778691657)) (node (lf 59930565189677) (lf 738675005310926874) (lf 59930565189677) (lf 59930565189677)) (lf 3195211))))) (node (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 810742500590780460) (lf 99517413531813) (lf 99517413531813)) (node (lf 21744091220) (lf 720660606197432346) (lf 21744091220) (lf 21744091220)) (node (lf 1639378441399517228) (lf 8781388854094412939290) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 112160656195716) (lf 3408255) (lf 112160656195716) (lf 112160656195716)) (node (lf 1417381) (lf 1144046256949018648) (lf 1417381) (lf 1417381)) (node (lf 14430150867) (lf 1112518862144634928) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 8117360116132747804708) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910025) (lf 878300894658461736) (lf 1677910025) (lf 1677910025)) (node (lf 417811) (lf 7379508371979579588652) (lf 417811) (lf 417811)) (node (lf 12839492374438441861148) (lf 8117206978352254140424) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 108860241739846) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615247) (lf 1117002671837872200) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 1135039060915486792) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676901) (lf 693632413309550606) (lf 15906676901) (lf 15906676901)) (lf 3277089))) (node (node (node (lf 1122437) (lf 3293533) (lf 1122437) (lf 1122437)) (node (lf 15503532199) (lf 900825488254632000) (lf 15503532199) (lf 15503532199)) (node (lf 1646791) (lf 806241101060374560) (lf 1646791) (lf 1646791)) (node (lf 61030076833839) (lf 8781541976481743814682) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 927828394321764486) (lf 109964250185800) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142328850567662002214) (lf 8412490002516081475612) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839151175) (lf 129754385449020) (lf 5839151175) (lf 5839151175)) (node (lf 1040503) (lf 1062939679261327396) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 1008913530458210348) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 1080987067414741036) (lf 1515687) (lf 1515687)) (node (lf 9298167940976408625308) (lf 720650711196762120) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023841345)) (node (node (lf 10625612834976808796184) (lf 1144031966183538774) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899516968988) (lf 806232303356608520) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15503777959) (lf 738668409583337486) (lf 15503777959) (lf 15503777959)) (lf 3408175))) (node (node (node (lf 10134610055) (lf 3506535) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 1135030261064368224) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 1112519960582537248) (lf 1794255) (lf 1794255)) (node (lf 8855513644349823500462) (lf 738678308409212960) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 221203) (lf 1008913529116033048) (lf 221203) (lf 221203)) (node (lf 8781505959783715618958) (lf 9150485866255372320796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101239449) (lf 129754385449040) (lf 15101239449) (lf 15101239449)) (node (lf 8523833435) (lf 8117459201921619902512) (lf 8523833435) (lf 8523833435))) (node (node (lf 981886983952621714) (lf 954870335466537012) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639449) (lf 8412580087702768582708) (lf 3825639449) (lf 3825639449)) (node (lf 6510321745) (lf 7305703361494888349704) (lf 6510321745) (lf 6510321745)) (lf 3383707)) (node (node (lf 123705863938193) (lf 1144040762276560998) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325087) (lf 98415418146824) (lf 12819325087) (lf 12819325087)) (node (lf 15369576617) (lf 1071934784022216718) (lf 15369576617) (lf 15369576617)) (lf 3506487))) (node (node (node (lf 92919001391241) (lf 3424627) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550774947) (lf 6641539518842936737816) (lf 12550774947) (lf 12550774947)) (node (lf 5302181903) (lf 1062947929356861476) (lf 5302181903) (lf 5302181903)) (node (lf 2007219) (lf 8707755003485306273824) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 131951864545291) (lf 1237015) (lf 1237015)) (node (lf 132503030849681) (lf 1080969474288910366) (lf 132503030849681) (lf 132503030849681)) (node (lf 6241869851) (lf 1071977665580089436) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492573) (lf 1062958370958917692) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14832378013) (lf 954870336271843392) (lf 14832378013) (lf 14832378013)) (node (lf 16711622825) (lf 1080989267377553466) (lf 16711622825) (lf 16711622825)) (node (lf 6913024035) (lf 891787501600555016) (lf 6913024035) (lf 6913024035)) (lf 3277077)) (node (node (lf 1351843) (lf 1026906486611935260) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 1112477078420455438) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040960235) (lf 1071934785230585870) (lf 16040960235) (lf 16040960235)) (lf 3522881)))) (node (node (node (node (lf 1161947396767301638) (lf 3293521) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 8412526040113757855906) (lf 131952939237420) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736546106405347334) (lf 891811142845382682) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 139104127639725) (lf 8117360110635189665818) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 3309953) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 7084261378811794538524) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 98418102894640) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 891802890870947876) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410057) (lf 963877533915988008) (lf 3825410057) (lf 3825410057)) (node (lf 1466515) (lf 9297969755648862617644) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 5903651732698609958920) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023726655) (lf 1062958372301406278) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 7010483411371519295630) (lf 1008922877850550356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 9150621006130030886998) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 6051252710184853962766) (lf 1892455) (lf 1892455)) (lf 3522851))) (node (node (node (lf 1006706695) (lf 3277151) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 1116998270368809024) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 891800691847618592) (lf 745551) (lf 745551)) (node (lf 13503516619794991923246) (lf 1071941381092147226) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731956873) (lf 126456924602470) (lf 9731956873) (lf 9731956873)) (node (lf 11879702671) (lf 7084360458003596869660) (lf 11879702671) (lf 11879702671)) (node (lf 14430134471) (lf 130853897093180) (lf 14430134471) (lf 14430134471)) (node (lf 2089207) (lf 8781641061171104284708) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957988797898440714) (lf 1135014320024813612) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466535) (lf 1135039059036438572) (lf 1466535) (lf 1466535)) (node (lf 6510207007) (lf 8707583853505326350344) (lf 6510207007) (lf 6510207007)) (lf 70926889590881)) (node (node (lf 10625756967207516209176) (lf 131956429316192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592287) (lf 738665113665699848) (lf 4362592287) (lf 4362592287)) (node (lf 16175128805) (lf 738668412804562958) (lf 16175128805) (lf 16175128805)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222821) (lf 1135033559599251558) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 135800692375588) (lf 1925339) (lf 1925339)) (node (lf 16175194349) (lf 8117360113933724549152) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 1135014318682636312) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 1080956280149180446) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950537) (lf 130849870561360) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 990888681219424304) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129505521691) (lf 1116999922052169780) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120705081) (lf 9298059832039456702516) (lf 8120705081) (lf 8120705081)) (node (lf 6510223393) (lf 8781442887394336833544) (lf 6510223393) (lf 6510223393)) (lf 3260681)) (node (node (lf 123708011454617) (lf 1135043458626453624) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 1062924286098300936) (lf 17114325151) (lf 17114325151)) (node (lf 16711753897) (lf 8707754993589701623822) (lf 16711753897) (lf 16711753897)) (lf 3440955))) (node (node (node (lf 7379454313395251101828) (lf 3375481) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128654538801314) (lf 6641602569237720039448) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040714439) (lf 98417297588260) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 1062937480238071840) (lf 2056419) (lf 2056419))) (node (node (lf 84023517438318590189256710) (lf 1144021518205829148) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833297) (lf 1144046257351671838) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853203) (lf 1071986461069115443) (lf 14832853203) (lf 14832853203)) (node (lf 68726792364093) (lf 129749620490300) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214846491) (lf 1035935129564659776) (lf 2214846491) (lf 2214846491)) (node (lf 11585104751533025091634) (lf 8486511185782886891584) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8634112179769926238370) (lf 74775381278728) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473689)) (node (node (lf 29139809902627) (lf 900806796556959774) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115624272032) (lf 891811142040076302) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040943843) (lf 7305631313796454940698) (lf 16040943843) (lf 16040943843)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 131953073455150) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 1112510064575086618) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127590573) (lf 891797393312808986) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598986) (lf 107212853870620) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189316623) (lf 6346436651858344083484) (lf 26941189316623) (lf 26941189316623)) (node (lf 696403) (lf 135802974158908) (lf 696403) (lf 696403)) (node (lf 16712114357) (lf 1071946878650122276) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780631) (lf 1116999921246863400) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593337380) (lf 7379562415175108132908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218701) (lf 7305604282303086018568) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523735103) (lf 120954869743696) (lf 8523735103) (lf 8523735103))) (node (node (lf 855771900802154638) (lf 1117009268907638868) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723839311917) (lf 1135039062794535012) (lf 68723839311917) (lf 68723839311917)) (node (lf 13208400242012121219110) (lf 720654011073822734) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260709))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 31339370061861) (lf 1008916277358231624) (lf 31339370061861) (lf 31339370061861)) (node (lf 745483) (lf 98417028759584) (lf 745483) (lf 745483)) (node (lf 132507192058031) (lf 1071941382300352538) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97317584773263) (lf 139651064135806) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221903) (lf 7084387479601361141788) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150857) (lf 135802974240838) (lf 14430150857) (lf 14430150857)) (node (lf 13872528070710259515448) (lf 1071946879858491428) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102814874558611) (lf 1008913530592428078) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023615) (lf 1080969475362652206) (lf 2023615) (lf 2023615)) (node (lf 8523571231) (lf 738665109706276872) (lf 8523571231) (lf 8523571231)) (lf 14167680482238421467232)) (node (node (lf 106113677910169) (lf 1035953271707844708) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341883) (lf 792708309194244104) (lf 8523341883) (lf 8523341883)) (node (lf 16175128777) (lf 8117360104038119899150) (lf 16175128777) (lf 16175128777)) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524453) (lf 1144052853481914492) (lf 12416524453) (lf 12416524453)) (node (lf 1941709) (lf 1112497970618089508) (lf 1941709) (lf 1941709)) (node (lf 132507124990128) (lf 891800691847692320) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3557007385) (lf 774704900767711243) (lf 3557007385) (lf 3557007385)) (node (lf 1369129474381430828) (lf 7379472335485979164702) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1008923978503880856) (lf 8590909520) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846250171) (lf 8707854091473201627184) (lf 16846250171) (lf 16846250171))) (node (node (lf 4093911069) (lf 900827140340645946) (lf 4093911069) (lf 4093911069)) (node (lf 12953526453) (lf 1080989266974900276) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 990866690986704904) (lf 70925010313249) (lf 70925010313249)) (lf 3211535)) (node (node (lf 8265006124671624773776) (lf 783709907710230552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738222010401) (lf 1071931485487259656) (lf 35738222010401) (lf 35738222010401)) (node (lf 1117019166727536808) (lf 1062927584633421838) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3195197))) (node (node (node (lf 122891) (lf 3473785) (lf 122891) (lf 122891)) (node (lf 1417261) (lf 8412526029114077249560) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076936) (lf 135801497681968) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859763) (lf 8781641058972081029152) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 963877533244899358) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607889) (lf 7084360464600666636328) (lf 132504104607889) (lf 132504104607889)) (node (lf 16846119067) (lf 130853897240686) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180253) (lf 1071977664975962172) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214846479) (lf 1144021520621748288) (lf 2214846479) (lf 2214846479)) (node (lf 16845856923) (lf 1117024661869101120) (lf 16845856923) (lf 16845856923)) (node (lf 7852630117) (lf 8781713103371979554824) (lf 7852630117) (lf 7852630117)) (lf 3244315)) (node (node (lf 29140078370853) (lf 131951999713310) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 78073312182286) (lf 1630403) (lf 1630403)) (node (lf 2056427) (lf 8781370839695903424538) (lf 2056427) (lf 2056427)) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 1026919680751468596) (lf 6912548903) (lf 6912548903)) (node (lf 5436416071) (lf 806234503990509600) (lf 5436416071) (lf 5436416071)) (node (lf 9298240007368015970476) (lf 1071941381091983386) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96217938927759) (lf 107214061830190) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060943) (lf 6862963500321660567580) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804051) (lf 16576544828) (lf 14832804051) (lf 14832804051)) (node (lf 16443547861) (lf 8707755005684329529380) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416458905) (lf 878304193461829676) (lf 12416458905) (lf 12416458905)) (node (lf 134152566751396) (lf 9371810775139363586092) (lf 134152566751396) (lf 134152566751396)) (node (lf 8265136760400524181660) (lf 8781343808202534502408) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140204511772862) (lf 8781713149551467921500) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 35736342749209) (lf 1026938375871692886) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570745373) (lf 806222407751811080) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911075) (lf 720654014295048206) (lf 16040911075) (lf 16040911075)) (lf 3408169))) (node (node (node (lf 9597689991) (lf 3359079) (lf 9597689991) (lf 9597689991)) (node (lf 10920724719606218145828) (lf 1144024266179592264) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679555) (lf 1112518861070893088) (lf 1679555) (lf 1679555)) (node (lf 140203773452463) (lf 738678305187987488) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97317584773257) (lf 878300893584719896) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040583343) (lf 8412580074508629049372) (lf 16040583343) (lf 16040583343)) (node (lf 15101255833) (lf 1112518863621029958) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 1062946276330930224) (lf 2056315) (lf 2056315))) (node (node (lf 837756402579759250) (lf 1135014320159031342) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 9297996781644673400884) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913288357932333383710) (lf 8707601867903835865096) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3195139)) (node (node (lf 123708011454623) (lf 1144039662764933220) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 74774777135112) (lf 12953575599) (lf 12953575599)) (node (lf 16175112393) (lf 891790796243042318) (lf 16175112393) (lf 16175112393)) (lf 3359031))) (node (node (node (lf 1188989886728962057) (lf 3309935) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416524425) (lf 7379400274593406222360) (lf 12416524425) (lf 12416524425)) (node (lf 7449747535) (lf 990882084149420068) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 1071944679626866720) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243022086335823890) (lf 954870333855924252) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 106114751783081) (lf 7084360459103108497438) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867118911640) (lf 1062970466325332060) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889607277) (lf 1062946277673500720) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10478164998020239958042) (lf 131954483085370) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953526441) (lf 8412580091001303466042) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 891787498379329544) (lf 6913040483) (lf 6913040483)) (lf 3326223)) (node (node (lf 2617548835) (lf 774704907478728732) (lf 2617548835) (lf 2617548835)) (node (lf 70922862534689) (lf 74775381041160) (lf 70922862534689) (lf 70922862534689)) (node (lf 7449976939) (lf 8781641049076476379150) (lf 7449976939) (lf 7449976939)) (lf 3350935))) (node (node (node (lf 13758734481) (lf 3391869) (lf 13758734481) (lf 13758734481)) (node (lf 59927477723173) (lf 1080973871932833816) (lf 59927477723173) (lf 59927477723173)) (node (lf 184724396580936) (lf 990888681219186736) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389599349) (lf 1071944680835235872) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708439) (lf 1116999920575774750) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497287824) (lf 6641611587432091074604) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68725987057693) (lf 6493893499862860808200) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105000128732) (lf 130850474541116) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2080595983) (lf 1008916280780783688) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026781) (lf 9371909869724328706120) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676963) (lf 6051225688587089690638) (lf 15906676963) (lf 15906676963)) (lf 3440925)) (node (node (lf 10773132750418941878306) (lf 810740301567524904) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 178127595274312) (lf 1062927584633184270) (lf 178127595274312) (lf 178127595274312)) (node (lf 68726792478765) (lf 7305649328194964455450) (lf 68726792478765) (lf 68726792478765)) (lf 3244363))))) (node (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 125906229469349) (lf 864785696119324716) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 720660610760835098) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 792718200839471130) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112161729937540) (lf 3441023) (lf 112161729937540) (lf 112161729937540)) (node (lf 15906218149) (lf 6346391615862070296604) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 1071953475719815216) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 8707655926492527198244) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619768329) (lf 878307491728326696) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 8264952087519248678956) (lf 1482931) (lf 1482931)) (node (lf 12839492372788973043740) (lf 8707502788712033533960) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023825007) (lf 8707854103567829532742) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 88521357582479) (lf 1135017070347386952) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 1144046260170244168) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547813) (lf 8117261024846317568014) (lf 16443547813) (lf 16443547813)) (lf 3326241))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 1008911879311720512) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 792721503333777440) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324271) (lf 891797397205205018) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 927837190414786694) (lf 116561319952468) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 91277957943850287122137102) (lf 9297933718055750565916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 47834326425623) (lf 129750358917180) (lf 47834326425623) (lf 47834326425623)) (node (lf 974951) (lf 1071946878650286116) (lf 974951) (lf 974951))) (node (node (lf 85231410240267290920763402) (lf 1026927928967725100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515671) (lf 9298167914032467279916) (lf 1515671) (lf 1515671)) (node (lf 8523620443) (lf 7305631303900850290696) (lf 8523620443) (lf 8523620443)) (lf 70927023808609)) (node (node (lf 10625756950164884652056) (lf 1026943873429831776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564735) (lf 1112477078017802248) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 8117306060842591354894) (lf 131407143526599) (lf 131407143526599)) (lf 3440943))) (node (node (node (lf 11208351879) (lf 3539303) (lf 11208351879) (lf 11208351879)) (node (lf 11342766245) (lf 1117018061578109028) (lf 11342766245) (lf 11342766245)) (node (lf 1925327) (lf 806241101328810020) (lf 1925327) (lf 1925327)) (node (lf 9372026984762365821102) (lf 792721499374354464) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 679955) (lf 1026927927625547800) (lf 679955) (lf 679955)) (node (lf 1450033) (lf 9371846795140289593372) (lf 1450033) (lf 1450033)) (node (lf 16711852233) (lf 135805524607056) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 8707755012281399296048) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 1008913530995081268) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 1080969475765305396) (lf 8120639541) (lf 8120639541)) (node (lf 8657838173) (lf 792708306576998408) (lf 8657838173) (lf 8657838173)) (lf 3178761)) (node (node (lf 123708011454621) (lf 136355549569144) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 135798813491208) (lf 17114325179) (lf 17114325179)) (node (lf 16712081609) (lf 78073915998222) (lf 16712081609) (lf 16712081609)) (lf 3522871))) (node (node (node (lf 110511187435657) (lf 3473779) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772115117) (lf 6862900447727854010392) (lf 15772115117) (lf 15772115117)) (node (lf 909391) (lf 1071946878650048548) (lf 909391) (lf 909391)) (node (lf 2056439) (lf 8781541979780278698016) (lf 2056439) (lf 2056439))) (node (node (lf 2080579607) (lf 131954482839580) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766697) (lf 9371846796239801221150) (lf 106114751766697) (lf 106114751766697)) (node (lf 745555) (lf 1112519964609069148) (lf 745555) (lf 745555)) (node (lf 70926889492541) (lf 1071965570347876412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 120957017759898) (lf 963877535526600768) (lf 120957017759898) (lf 120957017759898)) (node (lf 1531963) (lf 7896107289032050409536) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 990866690986868744) (lf 15504023779) (lf 15504023779)) (lf 3326229)) (node (node (lf 1368227) (lf 783713206245113886) (lf 1368227) (lf 1368227)) (node (lf 106115288670369) (lf 806234502782550030) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 6051252716781923729434) (lf 15906726115) (lf 15906726115)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1135001673762045996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 98416626106394) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 8707655920994969059354) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961448981879698046982) (lf 13087408139) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906250925) (lf 7379409283991684235292) (lf 15906250925) (lf 15906250925)) (node (lf 8043744303020015894674) (lf 96765614153776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 90165322678308) (lf 16980582645) (lf 16980582645))) (node (node (lf 31338296188937) (lf 1008913530189774888) (lf 31338296188937) (lf 31338296188937)) (node (lf 1482805) (lf 9371756731943835041836) (lf 1482805) (lf 1482805)) (node (lf 139103053766813) (lf 6051225685288554807304) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658083903) (lf 1071965571556163654) (lf 8658083903) (lf 8658083903))) (node (node (lf 720663361889681550) (lf 1026937276360065108) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738221977629) (lf 1117024664016584800) (lf 35738221977629) (lf 35738221977629)) (node (lf 61029808365639) (lf 6493974567954688507918) (lf 61029808365639) (lf 61029808365639)) (lf 3178789))) (node (node (node (lf 1543577607) (lf 3293535) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663461) (lf 1135012668878323776) (lf 26940786663461) (lf 26940786663461)) (node (lf 876623) (lf 891811143248035872) (lf 876623) (lf 876623)) (node (lf 13503584176538449985582) (lf 84670985928730) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805715087) (lf 16107724944) (lf 10805715087) (lf 10805715087)) (node (lf 16040468655) (lf 7379508363183486566428) (lf 16040468655) (lf 16040468655)) (node (lf 14430036119) (lf 12013535292) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 990882086565675044) (lf 2023655) (lf 2023655))) (node (node (lf 87421711769747) (lf 878307492130979886) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466519) (lf 1144046258291195948) (lf 1466519) (lf 1466519)) (node (lf 8523620383) (lf 8781370829800298774536) (lf 8523620383) (lf 8523620383)) (lf 70926889590849)) (node (node (lf 88521357631633) (lf 1117015865977405536) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523358271) (lf 1112479277041090568) (lf 8523358271) (lf 8523358271)) (node (lf 16711999717) (lf 792711603769704462) (lf 16711999717) (lf 16711999717)) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 138554572406908) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173398220994) (lf 891802890870874148) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507192107185) (lf 8707655924293503942688) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 945853788618670227) (lf 1144021517937393688) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737416605737) (lf 6420241643651337650206) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101141145) (lf 135805658841168) (lf 15101141145) (lf 15101141145)) (node (lf 17114816747) (lf 1062946276331094064) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093878299) (lf 1135014320561684532) (lf 4093878299) (lf 4093878299)) (node (lf 3825541145) (lf 9371846808334429126708) (lf 3825541145) (lf 3825541145)) (node (lf 8657838113) (lf 792708309798223880) (lf 8657838113) (lf 8657838113)) (lf 3293449)) (node (node (lf 123708011454609) (lf 1144050657881211000) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 1062947927477813256) (lf 1581121) (lf 1581121)) (node (lf 1117024664420122824) (lf 8781541969884674048014) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3473723))) (node (node (node (lf 7379454317793297612932) (lf 3408249) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124076) (lf 7379472332187444281368) (lf 128655344124076) (lf 128655344124076)) (node (lf 13893165199) (lf 96761050193968) (lf 13893165199) (lf 13893165199)) (node (lf 2056403) (lf 1071944679627030560) (lf 2056403) (lf 2056403))) (node (node (lf 10268893331) (lf 878294296917508126) (lf 10268893331) (lf 10268893331)) (node (lf 106114751733905) (lf 6641602578033813061672) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846135515) (lf 1071986465699643500) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419772) (lf 130849266335804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18144022421519) (lf 131954483134528) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 1080987068756918336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 8707854069482969071624) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 55528088969251) (lf 963857191340261406) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115624206496) (lf 1112497969141694478) (lf 106115624206496) (lf 106115624206496)) (node (lf 16846282987) (lf 720660608143589402) (lf 16846282987) (lf 16846282987)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 837768496401563700) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1062947928685772826) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368016167116) (lf 84667764539418) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81605370723245044522893318) (lf 107212988088350) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026184060967) (lf 7084306414808068325404) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852499029) (lf 5369200691) (lf 7852499029) (lf 7852499029)) (node (lf 16980549861) (lf 90168543903780) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893321) (lf 1135014319756378152) (lf 10268893321) (lf 10268893321)) (node (lf 101167217918116) (lf 8265006130714777223212) (lf 101167217918116) (lf 101167217918116)) (node (lf 139103322218653) (lf 693629114774667272) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634747966) (lf 1071986461069115472) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1318945) (lf 1135023667417153620) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 1135043461646352504) (lf 33538661785629) (lf 33538661785629)) (node (lf 13208400238163494748198) (lf 8117288046444081840142) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3375461) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 1026930675867746376) (lf 26940786647049) (lf 26940786647049)) (node (lf 876555) (lf 135800424103968) (lf 876555) (lf 876555)) (node (lf 140203907735759) (lf 6493992592248802672672) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805715081) (lf 878287699444989976) (lf 10805715081) (lf 10805715081)) (node (lf 11745419407) (lf 7379562406379015110684) (lf 11745419407) (lf 11745419407)) (node (lf 16711868629) (lf 990900781685899334) (lf 16711868629) (lf 16711868629)) (node (lf 1693419988264583224) (lf 891809487940714544) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 120409073885339) (lf 1026927929101942830) (lf 120409073885339) (lf 120409073885339)) (node (lf 1368215) (lf 1080987067548958766) (lf 1368215) (lf 1368215)) (node (lf 8523538463) (lf 7305649318299359805448) (lf 8523538463) (lf 8523538463)) (lf 14167680482238421270592)) (node (node (lf 123705863954585) (lf 131956697751652) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228243487) (lf 1112485874110955528) (lf 4228243487) (lf 4228243487)) (node (lf 16175128745) (lf 8707655914397899292686) (lf 16175128745) (lf 16175128745)) (lf 3391797))) (node (node (node (lf 1188972293469052934) (lf 3211631) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11342749833) (lf 5829873772398985314328) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 98417297195044) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 87966299422752) (lf 1007733) (lf 1007733))) (node (node (lf 5704491033) (lf 878300893853155356) (lf 5704491033) (lf 5704491033)) (node (lf 1369129474381430824) (lf 8264916051025648255006) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117015867253227672) (lf 16576938064) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846119099) (lf 8781641067768174051376) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241394717) (lf 954870335869190202) (lf 6241394717) (lf 6241394717)) (node (lf 12416622761) (lf 9298185932829023305780) (lf 12416622761) (lf 12416622761)) (node (lf 70925010214945) (lf 1062924286098374664) (lf 70925010214945) (lf 70925010214945)) (lf 3244303)) (node (node (lf 8265006124671624741008) (lf 810731505474502680) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221944865) (lf 1071955126732570632) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117024664419893416) (lf 1071934784022380558) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3277117))) (node (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 33538393350181) (lf 1080962876816392216) (lf 33538393350181) (lf 33538393350181)) (node (lf 1513262256791076936) (lf 891811144321777712) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1728691) (lf 990879887542419488) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320616) (lf 7084387486198430908456) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1126020867820241050) (lf 5682236760618164142088) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139104664527069) (lf 120954869743676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4228128799) (lf 954873085252239432) (lf 4228128799) (lf 4228128799)) (node (lf 1126004372998078618) (lf 1135039060378615872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 1062924287440945160) (lf 7315693605) (lf 7315693605)) (lf 3277083)) (node (node (lf 55528357437477) (lf 1134993977180651550) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 135799216144398) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 720660611364814874) (lf 1941613) (lf 1941613)) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (node (lf 6912532515) (lf 1135006071808557108) (lf 6912532515) (lf 6912532515)) (node (lf 4899528713) (lf 738678307805233184) (lf 4899528713) (lf 4899528713)) (node (lf 9298226494919463764140) (lf 84670985764890) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124972175) (lf 107214464483380) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049777679) (lf 7084324429206577840156) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482325) (lf 120958292295740) (lf 16443482325) (lf 16443482325)) (node (lf 16443547829) (lf 8781541981979301953572) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393353) (lf 878307491996762156) (lf 12416393353) (lf 12416393353)) (node (lf 93696104730989123072213014) (lf 8412616112101741101100) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344028) (lf 693629117995892744) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140204243271870) (lf 1062970466929311836) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 53328528793625) (lf 131955758227542) (lf 53328528793625) (lf 53328528793625)) (node (lf 95507501207548606221221916) (lf 693629112828510216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15504007367) (lf 6493992582353198022670) (lf 15504007367) (lf 15504007367)) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3408231) (lf 10134560903) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 1008922874427998292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794253) (lf 1071944679626792992) (lf 1794253) (lf 1794253)) (node (lf 140203773255855) (lf 8117306070738196004896) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 792721505079378056) (lf 878307490654584856) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16040452239) (lf 1080969474154692636) (lf 16040452239) (lf 16040452239)) (node (lf 16711868569) (lf 135802974634054) (lf 16711868569) (lf 16711868569)) (node (lf 8523849851) (lf 1071953475719888944) (lf 8523849851) (lf 8523849851))) (node (node (lf 981871590655615122) (lf 878304193998700596) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 7379562419573154644020) (lf 1515577) (lf 1515577)) (node (lf 12913288357932064948254) (lf 8781388844198808289288) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3227907)) (node (node (lf 88521223381137) (lf 131956831969382) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575583) (lf 891787497708085256) (lf 12953575583) (lf 12953575583)) (node (lf 16175112361) (lf 78070694772750) (lf 16175112361) (lf 16175112361)) (lf 3408183))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 1080949682676662296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465167) (lf 990890335318802468) (lf 5436465167) (lf 5436465167)) (node (lf 2023669) (lf 87969520648224) (lf 2023669) (lf 2023669))) (node (node (lf 1243039678521868306) (lf 1008913529384468508) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 97318524493969) (lf 9297969747952281223198) (lf 97318524493969) (lf 97318524493969)) (node (lf 1794139) (lf 1112518865097424988) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 1071953476928258096) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10805813403) (lf 1116999922454822970) (lf 10805813403) (lf 10805813403)) (node (lf 12953526425) (lf 1080969476167958586) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 8117459179931387346952) (lf 7181475939) (lf 7181475939)) (lf 3178773)) (node (node (lf 6644080675) (lf 783712106733486108) (lf 6644080675) (lf 6644080675)) (node (lf 70922862469153) (lf 98415418540040) (lf 70922862469153) (lf 70922862469153)) (node (lf 8255283307) (lf 990869991937769486) (lf 8255283307) (lf 8255283307)) (lf 3375425))) (node (node (node (lf 11611119749) (lf 3416479) (lf 11611119749) (lf 11611119749)) (node (lf 11879686309) (lf 9371846792941266337816) (lf 11879686309) (lf 11879686309)) (node (lf 5839167571) (lf 990890336124108848) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 792723698397610020) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 1135014319085289502) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 7084333445201925619756) (lf 434227) (lf 434227)) (node (lf 68725718556701) (lf 639585917903945736) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105000063196) (lf 990900775847329862) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 2080563215) (lf 1026930679290298440) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311931) (lf 8486511190180933402696) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789605) (lf 6493947546356924235790) (lf 15369789605) (lf 15369789605)) (lf 3490077)) (node (node (lf 10773348923201055662114) (lf 837761899331797032) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 21743960136) (lf 1062947927880466446) (lf 21743960136) (lf 21743960136)) (node (lf 68726792429613) (lf 738675006653104154) (lf 68726792429613) (lf 68726792429613)) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p38836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41be8188806a0db059c042506b909621ec403412b8256116c770476190f61d820ebc10103ad1d8e43587628ee31dc443c87e8902b21cc40a50518bea17cc33c412b8256116c8285069834a419e3b888790f01419601e80ad014d418e15f902ea0c300f401280ad00d9417e0d6905d901e1e1e3ee8786a0b717bc2f68678a0b30f5c0d4505784e60064055505586ce09ca829c01904e5414678086e71e09413e22d84671e05413606280dc825704ac22d84691b91412e1b38270a09307a413948d191a206e446c5035805240d2823c3f90cf1410e2f8903ca07f0c4c1d2503d850a2e6281dc1e504d540de0848056a057079410541d582be075404247d79e6621223eac87b0fa910c62a385048257116c77087d708b6115c0958431030a053c7104431828e02bc81280a51dfe005c0078153010a38840eac43f027d04ae22d903f0fae02bc0ea8169030a115c218842f085a3c04710860508ce212478188790ee240dc09541d588b61f5c22b9025207e02bc218842f085a3c0481e8eff0c0a0f3c424884d109e21e4435885b0ee21d8c41185050a8607540eb815f02023884062812d06f203723ebc45b1dc2116c3eb81551cc11f5e22d903b208e05a41eb903f085e3c04302884b109e40ac43d885b1c421e0c3eb81a503520e8c2a483671dfe114c0b184f10286004404281092085411e81d83d708b640f681f903ca08b11341395043815a3572820c0292037079480d503f84f63c0281ed03d08ae40546ae503d88ae10bc81e86051e0140f6425884f10f6216c3d687d705aa0b641d18293046e0d9c05580191d320a14135503b88b6398281cc85b0fad3f1e218842d1f8d40de1b382bf0be209cc00c80a6a06b0a14045478590b61e12819c7ad05a940ae218842d205540c643d881ea05f17c4323502d8be209cc010844ea057212443c87711f8d40a60579027857e02a2812c0af201e408e00780a4a043213c80fcf650a0940762f8844ea0370a141055019857e17c45cc50178d321bea80ac03d015a0292809c5f104e5404658d8079145d403e22980af201b0594042500b84f61812804c47d05b2401e3d8880ca00b110415b81e704d9400e0f28022a0030ad4053477790b61dda7ffc1e504e53ff6130864a9ff707941074ff98c0a3fde42888249feb10f47f9c30d0616008a7f8c23703f93fbe11682d89fdb1b6c3024feb857e029a3d8c8310f613fa6407882708ee10b42814fe780223f9622a808a9ec311447b04fe3830e062419e4f25843a3c927f0c55308f9214641888508e331ab438c4f918d5a0f1c7c84fdf8d9a1bea7eec30706b20c623a9c75310f21d1a401c80308713f6e3f588068e9721ac3a54fd98eaa3f5e43d884a9fab172426d436f860204941b74fd386020dba7e8c327064606327e7c4eb02fa04a27e6c33307e13f2e0e383ee9f93070c1f74fc7818a04a27e2c7550fd721ec3f54fc3866e06327e0c7f710d61d5a7dfc82910f220127dec6a71e491f963f287e711011f2644187c89f771f841f04fb9866604827dbc57d0cf13ed6075847f09551c76356871d066612c27d9c11b00d53ec624e86789f5f0efc1f841938d460d1c0c94fad879619127ccc6971f313e961ae83c105e20faa409cfa510253d0e11e831f1e861e6a7d5c69b06353ea635686c70e313e9e18383550d360c623dec31f0d6e1ef47d2c88310d93e7e1a886a31f3d1e7e42f879e9f47184c37f487190e621c27d0c6970df90c76183831c9f3f090435b8f9d8f3e217c43a4f9b860e0d5418c4f998c1e1bea7cbc3510d460bfc34181f503271adc18a87b710dd063e0c7833303253e5643d87829f271a6c37e486187820fc2421c85f10851d163a288610cb91ede43f87b69f231b4c38e4f8f8e8a1ef418f483d910620f23b5c31f1e861daa3b6c34f048204443cf885f0ed93e3636386789f171a7c18d47df8fbe0f827c4c42b023601ba3b7c41d17811d0e3a1876e9f0f107469c4f8586121ab4369867886370c1c18d4f8387621b041b6c30106d93e06215806c9eff10ac0374f7d83ee08f27bdc83d11061e6a7bcc6c70e353dde2f58b9983ca09b254bc7ef0ecb216c3b2470389e204fa18bc307062d1bfe38186610dfd29ee54b8af507062bda52fca7b14ee0e3c52f4b978d321c021f9c31f1e861f7a1f7c3f306460fba5bacb75172e1c945cc4f7587821c727b9c29108aa00a40434f71909a1fb643587ec9edf0cc41f54f6d854e3dae18f87a710e61f0220ac3f508293da614580868f53217c3d44f2b814a029c036806b01fa0f241b18f2a9ecf0abc3224f6590b6208a7b1c57708013d862f5844e9ebf17942274f5d8512186a7adc40104023d663f8879790621e5a7abc4990a0d3d5614e80929ea717ac144861c9ea308dc20f8f4f8066016a049c07501253d3600c80131e97096c0364f4986be0fc27a3c87f10c51fd643c87f49e8b1e4443d87489e87220c3de4f41804200642d084149e7f04240d34f3d8072024a79dc25700d93ce61e68f378d8e3cb279ac8790ea5044e089833c9e6721e43b84f318ee621ec3aa479390d61e4a797c3a906020dec1b64f2d8d5a1c72795c6af044a0cf2794c3c70da60dda31ec6ad0c7a3c9e11485aa81eb12c407a84dc84b30d0417f81fb071a0c52124c25904920cf25c6c6a70d522e32599c3a907562cca792c55d0b29) (ReplayFast.packedGroup 6 0x443614e807521fe1d544ef89dd0f86098426f814087e73bbc75c829d00ea177464b8c9b09ca1f0c3df87550f5a212430286e507e5442e7768eef0f1a057c70b80c509ca01d42ee88030ef620d2884c7c30ea921ce77790e31d721e340468eed0bba440c05b8d5321fe1d543b99109028e21ca884ceb904f23a3c0f2802904ea4404220827117320f0c1628325048e083c1058587063121ce0af8872a1c73bb42ee878d0176440c03a910921c6212442687bf0fda137c2728e17027e004404190ef051615dc74750e3a1c63bb2884ceed0bba1e3405d910300ea057c70b84e521f71efc87d510380ea09d488391031aa600948828082a20709d48838075005a440a883c1470112020c21f8011027e054470b510384ea440c3b391050112020c21f8011005204fc7478e170932031407081f10e814416776815f1c2e139424c87bf0fd2207487785ff0a0d440e40184df09ca385c0af813f0022020a3c6ceed032e3bac85a845302ca354c86f829d21fe1d543ad8fd72202177430286030d0a1e32880c27504f2022c0148e8ea1ff00b47aa50eda1da140287ec839107d43ee42490e2a1f311bc0248293015543de77886e50a0d43d630284330a0943ce009826c87e7025404982d305aa00dc01a83ad06920fcc1f150f182fe1f1a877c4990809075e1e781d700ad40462a190110a0943b62a38ef0a1d7217431650e98f16221a873c70b1de1439627280c50259438e8088604a1c317c423690af8b421912831c02d0121415e2368412a00702d415a847101513f3e08d81d09f6b00b40494f2b888e09b2792c46f00923faa3c6c85d0f620b54169862f075e0d2439286bf07c61f9437845a388de0124055422b8b4608aa0f0c1e10f19223614e8f3c911705f441a88838006024243fc5dd053a18ba43ec425082921ee2d0841490f311bc02480a490e7385c062883490d7010c1fa900290d30d9c433c47120ad219606281471069218e2348dbe90bf00f479540f58d6203d242dc459215d064e341819290ab1aa47da483580ee3f3a3fdc6a71e49165e35385968b331a9c2cc45938d4e164a2cdc6a70b351656353859486e30c041b846b58d461ad235bc6a30d6d12ae35484aa8e2f1a9438b412780ee049a096c077025904a603b8128812b01d404a431585fe0c52047c075011d025e03a8096812301d404847e788e2418a3b4c7e70ed11e863f387a08fbb21cc3fd478b90e61e2a3a0c7dd0e811f6e3ee87da8f331f743cc477b8fba1dea3b3c7dd0ecd1d763ee875c890721ec24147c390f61f0a006c87b00191e4643d8790903320d440c477f906a1dfa0f0c85f03c120ee42f883a907321fc431473d90fe1cf2418c87f10f920a643f88388f9721fc3e547a391061e8a408c83111191f6641887d89003216c44540ed90d603b239fc86b0e7d1fde43587f68f7f21e43df473b90f21cea3ffc87910a91ff643c88288cbb21a432e47fb90ca19723fcc8670cb9120e408848288731ffc21c47c58ffa10e23e1c7fb08711f0640084388f7f1fe421c431f8f8a0c7a3c6c7c3063d1e2e3e0831e8f131efc18f41e18f1607823b4c78d03c11cf63c481e081db1da4076400d8e7a00323a0c74100191cfe39f800c8e771cec0064f3d88ca01d479e4f798d5a3de27bac6ad1ee910661fa841888230fd4208471b8d5a1c6a247c3f7091d1c7e356871e819f0c340674319860e0c62793c6af1e4d16ae35785aa84b31a3412c441787ea105a209c3f5082515b61fc856c9e8311b47a044b18d6212c2023c471008d3dde1438f76971b1a8c5c650dfa1823ae286ec4910a39216642c882d90b620b2132c01d04ca050a86dc27f173143663f58748a1af09fc10750d58802434e2b790d184a2083a867c46d089d429e27790a6a19b08b42b7820ea007009c80150cb8876111428e485d90622172864c70b0c5d40062389000a17f02ec22990bea18f02f4039c42b00e543163668270a18701d43a4875500b20244080816903a1430605d845302ca42fe1408088a16b02dc85a50bd81764036229900c93cb15dc4f250bb8856354a85cc56f0c111e9e18f87c110e61e9c1524f7b9ef608f285bc4011ee2180a85ac45302ca42ce01280848ea31f743a850b182c21c0a857c42108f142b60be8e16a157152c23d40738236096c038c071001e01ca854c5f1055e09b27a3c6ed0a090b0618f865d1e8e1efa10ac2550679083610a80130419011e02382c1014d429e2768678a09f118482750a5885601aa851c25d06791f1e18f87e70f8d1dce43d8772a0330a1480c50a180520842824c35d07d13e562f99048903f3e5440f45678bb2175c2b385aaa13f1a3c37d4ca1993e328419e509d87ee113a84dc10900b142661398f2986123ca284bc96912ea1c9c4b85095885a126428383ff1047208c42d87eea1271b4479650918dda1812847c2bb067942261df908903290dde18483c506ed4086217842d0dda4082846c7ad05b1422e1848376a1130c9c1f4508787ae0b52842c5f50cf104ae230812aa1070a14840c1e504e121064398840a0ff17c413747b38fba1eca83ec35f07d541ee3738f1a890b121433c50798202037283bc3df1de140868108604a0231b94778486390c61972560d011158141d611b82d8a0e700641075057857e17c482b503387b239c2425c84b10f640ca838c2bf2059)) (q (ReplayFast.packedGroup 6 0x8a339c0c903c23bb40b48aa30ce6354c012808304ea0a14747857721de1fc45528797000a00ac01c81ff1dc208b4214806c954b03240b487e9150f3cd404846739dda2a9413a8281050a3ae47479063046e15dc5438672954b00b404480830882004c014826d1d1e0a4c2bb80971f8a43ba551c0c903c21384776807502d2051c27189e58ef617f440144e3828e057c4208e1683c303240b48eed1dd642d422981651aa600b481a8e8f0aee138c05d80911d721d543ab9101046e0782271c453206a3a3c016808904ea0a0475c823701221d543ab81e18f221fac3a58203080a036402b41d78ab21482064c0c903ae10ec0f090291b7d0c4611682d283c33bb418881e109c6441c13a82851d1e15dc87787f110a2277477849e38d3a12824eec6e50c11138e18881e102a2385c27181d7087e05041b9813f0196007400880c908823bb464c8c9d00fa09b414982b9067a1b7c05b8d528dbf00b404987550fd643bc2b785771d1e095410741e18622138c0eb8eed03c210cc36f8d53004a02dc04182851d1e15dc87787ef1eca40447e746df9dda10cc2fd8499088210fc27c867300fa278c5518e17027e0504066837509422e5c34e8aa70bf22a92339ceed13ba0a14747867313c9120e05d8281221e004c04141e189c63bb418881e11aa6009405b80832206120a0f0c3110932138c03a81d7088210fc7768c97193600b436f8eb921be385c09f80c109c21f0c40187bf0eaa1d9c3a087e90126037c8778299052a041408685770ae2078236fc4e30192443c00986de89c7075c220831109f23bb40a3815f0102385c272849909c617ec2fe90e506ce09c484181e91d1e3bc437f85770dca2ca4591869d0b1517f624c87751e661fb440e90ef0bf2141a2fdc4990bfa17ec87bc507104643ba271ceed0622051c0af8e1709ca01d427190fa95331dc487749e3805a2352470c01700d51b7e77683110176020c881828b222d19ce27c849913c61a7425086730b15075e064910d1dda0c440eb8d53004a02dc0428087028e057c14284991c2e3a3c272857721de1fbc7b290f683af01d40648eed062200b40eb80130052138474784990aee10143f887e90fde1fcc3d887970f7e3d943a88a99221e3ae411b805702021b7c13c88e08dbf404428385fd0dbd443e14090a8953300b42f8814702be01fc46a8e168b373e4432544a78b4210420ebc1d7010a02ec75c90351d1e08dc7768577011609d401680c90be20c443118c97193643bc3f887e90fde1fcc3cb8f351eca1d4410181ff012602447a88057068a07740ef829305323b8408080e701aa1f1c236884709c216842cd90110c8a192c54c8fa503a5075e0168075019217c47768311028e057c70b84e511aa09d403c8281050a3ae47478577046e43bc0eb87f30526129a886cdbf08e240a2885c1db2025441604990e38eb61ec416946df8dbe074a86fc4e500ea1f0c4018755094e41561498092a0973cc404b50238086008a7a2c0cf0045235606284e500ea1df414980930eaa1dcc00690e503b6412a3bec26d04de076c1b3873f0eea04b2168d08317320a4c1b380931e6204b20ebc02d01261d543ad875720621ec43a5901103ae0b4236fc3cf05b1129e062877b0e8243940ed9054862303247768197192e326c77590b508a605946a984a71b7e00b436f88d501763ae488090351d1e15dc11b8a87012602441db829502fa05fc0ae877d0f16043418880571e8a080a543c7550f221fac10188e581b61012470c0d50405235636f90b51aa603242538dbf005a05942298eed0112021413a801100521c0c7478e170aee05f41408eb9046e02443aa87570f221d2c10180d500ad1b7e85a8d530192129c6df816508a63bb436f80bb1d72440447088e51c2e1c0c27888d491cb00b40be8a8701221d543b987910252002c1428e8f0aee08dc0ff48e188a6137c2758e170e062356008801f011617c4142844f1d1e11b42bb8ee1083e3d44439d0d90801210606281288dbf0594229808500221c0c70b817d13b5129e2389024819303246df80af10f23b842538eeb1dda3bbc2ee86df028e441c13a82851d1e15dc85b841f1aa6009480a87e3887602123eec5770f1b0a1474746eb883e0ffa36fc0c91b7e02bc43c8ee11dda3bbc2ee86df0dd61e3446a88e5050a3a3c2bb90b711c2106c20f85bf1aa61eee08d80708f1b3bb477785dd094e3bac0648dbf015e1b7c37584e10f7e212430185771d1e1d0e014910e8dd71b7c0648dbf015e21e47708eed094e3bac77785dd032e057c70b807709ca031440187bf0ece1dec42487e90252181430186eb093215dc06f80e107fe039c1a28315083e1eec3a181108dbf129c77580c91b7e02bc7768eef0bba09d42718089010610ec81144e382be385c03b9104894f03246df8eed1dde177485a845302ca437c80790251aa64404014846f1d1e3b842bb841f216d0fce40e850281933bb4777878d0bba438c75c887301920fcc8838483850a445a064c29d1dda17740cb8c97193602dc6a990ff0eaa1d6c7eb87b110ba181430182d505a618b431786e50dbe1bac2ae83af06920f8c11987e310821f743c585970926138c06484a709050fce88588731dde438c75c8eed0f1a17740cb83f31c2e44346a99111222f3a3c2bb91158c06444e7b890eea2230094887c2850105) (q (ReplayFast.packedGroup 6 0x472e8dc8eeaa393426c8e3d0d913c947166a98dbf08d2470c8e08e16a387032472b80c502d6443483151c18192058c8d7c085235e022a8dfc2891dd946f605c91bb851e021a8dcc1750a9245e28dbd031231946d67b28438a36746347da91b18eba209a8d7c281017d3f1e016909b0e921d1c3b98f351f8d46b60b59062a3570a0404551a98172469e1408086a34b03140648e570e921dcc8c451a38aee435a8d0c4510c35467e24c918ca147092c851519d823e045c19e519b885600f4035806d023e045c125908f067a062c051519989ca46242a48f3307e5465e23387bea32b1d9c413519387f625aa8c8c0c52311463e0f2912ca11f0adc847518d8a9204628c5c5dd0c591ed608480dd00ba0d0c18a87b50f723e3c3cf8177047a0f440d2518982da461e2758128a30b119c0648e5702da13ac8738540a3073d847765181a0ce069a8bfcf8f0f3609028bec6470b5a192a899c3f5226545ee0b48090a2f33ed40d391778f0a1d628bac10b034a0d0406e5173809a0cf28b8cf351f6b11a47da4fc782d63f1c048516d8ca6186a8b2c0c91cae00e42328fb4a2bf1ae42ea50d78bba180a856c1e521ad3ed60ba809083e300b402c40c9819207c422a916503e2032422a916b22c63ed4775915f1aa60234856916d0836107c00780131dc221ec2f5828921db09b4138822307860b127dac1f1019211548b280c90512032422a916d09c2126400985eb04da0a4c7da87550fd640c4877856f0c3e1b6c876516f8a8e14028b6c0c903e2459e22a91669f6b07c4064845522d63ed46a9516b804a02dc042515f819207c422a9165216a354c06481f122c6115464c8c9d011a42b420d841f1dc21564891916b0116003c00985eb04da186c138861f0c9a0f0c37a82c521161694278841722be12dc28e516b851203228b4c5a10ba542b606481f122c63ae485a8d53005a44d4747823708aa42b289ac455052200a404550ada26a016c77087471e6a42b48b3c289011545966df80af226f0a240445135a16a354c01691350ea6016a89ac3f5019207c48b18eb9216a354c016845521fe44dc89a516388aa02ec1478088a2c31d8c3ba515f8bae183c2ea515d88da3bbc14e9154a2b71bd433c914d0b3e45660f4856ca2af128c24884d8a15b00440f884650072024489b8169027e42b28aac46902fa02528a9c6cd06ed45461de83eaa29f00f47f5c4711fd545362f485e70cf1452e34f831ca2931034149858d0c89451e85386790bd2113a8a2c2bf04e5450e2b78400a28313d41ba8142a27f1b3437e513d845a016a89dc2830c3542be2f2846d0c9a42ba89cc75300ad44de2788e17224311a48904fb588d23ed289aceef2267179486751318ca611442c28251051a18842ec820d0dee44be1ad83189f8310347e08f3ca25b0a1c107500389de13c484543e78bd60a0c13642fd89e619e205ac0b520060ad40238189030e3f8c12483e705f944ae2ae821d0b2a1a2c894c83f105215ea893c4510c2e449637b909d8dea429c84e8678a24711442c1857d214e148428e86f51f6144860be809083e303240f8911f88aa009405b911d8512021a57dc47120292bce777887b88da21ea46ac28703ca095c57d41f183e203246a9845502be059477588d5015e3dcc74785eb0512021c009849904da09c415682bb21163ae433786610d9a08dc250861f0c3a16fc57948d59aa60594775815f0192051c6df828911a90f1e1e386d30e353ede2c18fb68ff315ec41d87f8a23710ec223861aa2330294022833c85a31794327861a83e3032413a845503e2009405b808683e3057c70b80c500ee059477580c908aa09d40a38d5305a23a3c2f5849903e23b841fa88d51b7e02bc2378879010e113c009867304e1235606485eb1c2e00b423488d4a22f422c36690fb8ca618720f8c41f21f60ffc0f887ef0eca038287fc46b21fd4446062910d8eaa441e3b98834a2071ddc21c51018ade186a87dc033083e1d043f983fe85a3057c70b80c502ca3bac2728275028e03247b980af1b7e00b42f5846905a1437e2f2864d0c35414e06284eb025940a6275901190061dec094411989c2140a089c11902253f3e20d8fb296531fd43f44b2383ee100257dc0270b0a083a552c6530b0a186a271c3c32115078634c86fc819303240f084e293cb12641ff48639532239236fc0290516020a271c0c908ae138c6df84671dde0afc23080a700923b82271c46901910786057886281933bb406481e11b7e061405784e30dbe176c2ee8eef090611c415f8eb920ca029c6a9800f0032012404182731dc20a141bb8f29083e3a3c330866d0fce192c2bb82370b1616dc2da8afa8dbf1b7c77581e11b7e03240c28e1709d601dc0b484390eee2396062815102511b7e77681e11b7e02bc27180c9030a385c275807702d242d4229900f1aa6022400a802904ea3a3c062857705021b7c75c843910061f1411b87770f321fb410188e50251138e06481e11b7e061470b84eb00ee05a4776814702ca138c4f28eea8dbf176c2ee8eef08e20afc22780a720a619ce36b837683c303240b48eed03c219cc05b8d5320c61d543f586df1d1e2a8e2bb90ee8dbf3bb406481690ce602dc6a990630eaa01d40f084e10f86177477785db035e326464e8029050a40d40f29083173210f41e2829305721b7c19e80f701f6) (ReplayFast.packedGroup 6 0x4b264dc41f19354736056911ca38715bc36d861ea2eb1b348454c9784f2325a8aec4552239325e2ee8c9723453d667ac81fea0af02c482b50e787623db282bc281055a021c0538441003209b264dcf510aee21ca64bc8510f812a3e2bb8404911300e423280908fbb12bc209478d885601c2104c3370329062e104831a8183326464e818b004a1e3420d80c1007a02b4036806b022e428c134843b0182062c64e8c99007a00943c6841b015a01b40358117214609a4873919b1c2d09a680a83c920c903063c6841b0192395c6df80c10876114c775849908d205d48c6854909c246cc40e802b00721ff4770853b0946104a0f9c323211503066df878d0836062c0648e5701823b840218a8f1d7211a40ba81f31dd612648c6854909c2207479a87fd012a14ec14e84a320ae3bba0f9ca8f1d7207cc70b818b00861e3420d802502c613c4045887b1dde0a7404a87550eb21fac3c28269080a0a243ee8eec84d312448e1851c83e7032472b818b008601d43c6841b192e326c062816b08d2464427587751e661ddc3b984390ec61e043ac882b22ea45748aa8fb508260a7414a8299006a128c3e3853b0a8222242a786c30e2d03ee14e8094818336fc0648e57007247441348dbf007201d40c580250192395c64c8c9d02c613c4042808b01723ae40ba8fb50eaa1d643c291c30a3a1484248849d093e07cc0608143027e1b341e281950cf203ec1fc82650045470e06491c31cad07ce0c580250ec21fac00680e1080a076c0f9426984d236fa0f9c30f03e615bc74791a984ae08428c2c44b2105429608182c0951f3d540c5478d8316009464c878d1dc2461454780ad15c3109c42fc46f0086105442f8412951f36fc0648e57151e2b848ea8eea9eab00948d44ae18f1a3b841fa818b004a032472b816309e2021405c8eb908d205d45708095053a3bbc236901c95c3062c012808501723ae406491cd1cad2b562358f54951f36fc0c5878d1dc2032472b8e1702d6109c0c79191151e1ddc3ac89ed017201e48aa8eb915aa0b2c1f78ae08f1b062c01280c91cae1e348528dbf015a475477591d788a6058c04251d589322794411918ca14b461401c80c91cae42948e8ceeb239f12648d950a58316429405c8eb900721e340648e5702c613c40ba8fb5239b1d543ac87eb0f0a0ffc248851d2387150c83b81a8a14b42948c2c4531dd612644f287ef1eca46128d2c6e50aaa14228c2c0c9231a395a852c78d03160094042808702c609d477589e50fe2214414482851dda3a3c778857713b91e3670b82691b7e4294229878d21cf062c0568025010e01dc0648e5708ae11c4777919109d61ddc21c85dd237d42960c580ad1c2e031401280c91dd6059c4f284e5010a1fa421d8f33202a29860b481288f1b062c1348dbf202a02b401e80250f1a03c4852478da02a41941e480ad007a009464c8c9d0856428c03646d5815a00f401290a484d3385c0648e5702d6119401c80910eaa1dcc8c8418b84d2439c3c68015001e004477584532386032472b8d530212326464e841b083e3b84237887b082a104c777859f095a461470b816309e21c0c0a1844f23a6062c36a84bd0e3629847785185a1ce1e340078d53083e3b8420d91c308de104c251887b1dde032472b91910ee620ac8c24269a1ce1e340148e8f002a003c0088eeb08a6470c8d28ee108de473470b816309e2050c2278f6104d217c477680a71dde15dc05884011d721fc413c8851234547368e191a51dc211bc873878d00523a3c00780c91cae354c08491910eea1d2c8e8805ca34b439c3c680111dd6114c0648e571aa60424019909b0e921d343f58785234a385c0b184f10e0605a40d385432399439e24c91c30192395c6a981090f6a3b842378049239e106c20984a310f63bbc2708549231a119c40e87fd21ce14e28e7c49913ca47263f787f30eca1d4486ed0dd01bd1ed6019841f23911e368e191cf009211bc1fa8eeb08a6032472b8d530212326464e87b51c2e058c278844f0f1a106c20a84130b3e12b443d8eef23a612cc25e85231de23ea4530c70b14c1474e290851d0d321b2433c51c5884a21ea86ec00300b11e368e18eeb08a61ed470b8163010a473c278808b08de0fd422780b11d72032472b8d5302121e3402e90dd0182099c0a1478d810a02c475c808b046e1e3286ec4530e921d343b0878501be471486e47b5a386473c02480c91cae03148e991910eea3ccc3a587630f021ed420d887aa3a703148e191cf009211bc0648e571dde46443ba8f330ee61d2c3b1878110561ed420d8413094646123dac0c91cae354c08480df0936470c8e7804908de325c64d805900ba00bc01887b523a308dc75c82ad0162029a8e7cee11dd6032472b8d53083e00cc84d874d0f0a1d243f5877308a6470c08491911c2e058c278808501623ae48e291cd8a3a472e24883fea38b032472b854320ee06b28e1c0c91cae354c0848dbf005a4714008800f239636fc2348dbf239a3b84229802d0192395c0848c99193a470c70b816309e21c0c0a18169078a418c3ab87590e961e1402c81a70836150c28e8521032a127424f86cd095e19e42cf8416a39b00b40648e5708ca107c7e3909b1c2e1d1c0b18f350e0605a483151c59aa636fc01680c91cae04248e28453239547166a98dbf005a032472b8109238a)))) (q (q (ReplayFast.packedGroup 6 0x107c02c528984a208327cec23d1f3a1ada943c2f507dd2d0655b927115412ae6170826c94e32ae453880d701aa2d02538ca7114b5433e1fa90ce94b30c4c52c528584661ef253cc02d08be418c3a9926094e329c406d8a78a50701242378412a50305540d644a788da129a93fc35f07d949f616f826aa4f7108c23b527988ba11e27dcc35f1f720fb293bc54d08f549d627892738ab247e2938c2e907dd49be0b58126a4db11942054ab994b62ab406c8ab8a4d7117c23b526982fa418a933c02924cb0a140434b1188a605940444b01879a1c7a54fc6a306a6039c3c5438787260e5c1c38b3a953b2a741be8a9b06f22a7a1beca9d06fa0e0c5814a9d953a2c041c78b1096370c4c6234b13a4ca2c6c5868379162549969328b11070a2c0a932c37f07222c02931c87324c103be07980ef004549862118058a4bf117c049525d97ce00b45d5525b85720af419e5259900a11e2445cf331e6a11a444552578eee202a92ac57d214d47b635886ab09ad221607c802290630f241e290128de31afc8f686f110622212929c49f214d494622f8094812f00e42328096a49f117c23c524d9fb611e2903d20708f1492e22c8478a4931abc3568640a48f00b402d524580961052921c02d23c549067e28f3c83db0b5409587b103d948fe062923c972b03140a7923c96cb0b5464c8f3c96ab2e545b2838516a948f68869154a4772ffc79e8cba881f12c420784dca473177422e87bea46f05a4251853ea46b220c0945233808648c608d922f804a02dc035522da41a48ae20e9229900e489e3f589e4a44b138422d87c28f4708f415287a30f35149601c840c8a3f147c21f85249f8f05247e3522380d601b4111919ca4433d9428451bd804a46f290fc70b0a79102e01c840aa43b439407083850a0d486e376850691cb139447252198512485e2f58270a42b208c28347db8fb6209a909c77b104d48461ff88230a05483e23390baa41b107464e520b803a09c2904c0330815481e7ed83fea40b003c00b84f102c6113c0a1826701151f8e01287e320c946f622a91bca40711c483246218b76083a30cc61908821882900c0551f3d1b2e36486cb089d1c5e1dc871685870b0c0c480a8a3ff05c408181a6a3fb10a4021887aa3f7107423b51f988a6059428e51f78be2436a8fac6830d6d47ce1dd908aa3e3071c1f651ef809211bc05351ed8d7e1c5a1f1c3cb0c723de21d7c725075e0f8a8f5c6330e3d47a60988376a3cf10bc8f2c80908f1478e22f84791b7e024a8efc5e50c3910c62708430a21301d40be84eb221202428eec0bb0111476e2a28474a383275c42d51bf8516022a8d7c3cd0e35460e2a88474a2cb176c36d861c8233151408c44fb88ea13ec30050bb8a3a149426f86db20ef1efc42486049ed300a47b44e579cae083a3dcc79f0f711e7611e879d0af502d632880b4a0530584414c4f10a391e76414879c9ec3113428e4eef8a86146a776caf308ed3bae0b291629dc313c40a14eb9823a045419e4e8f8db61482543ca870e8d395e0ed800c9c2f2a1c4024dbf8eba203a6a9c7bf100932762a984768f331e644294af38ea2203a4ebc7f7101107b6406847881a7031481440c9901211d2060c0c91cae03044eb80d31aa607b402180250182051c0648e57010a022c81a80b9015a09d41448e8f1d7236fc7768af3083621ec777846b053a468c42488531e6a1ecc04a819b05a9326679a87aa95e7034c6a980250182051c04582891dda40d4747827503da010c64c8f630fe221448d18af29933034c85d4a8188d229d60ba809483db3b845408dbf01a6354c01280c1028e032472b814902ae459470b8eeb0eaa1d6422984f10fd61e14042808b01723ae453a82891d1e3bb4547849101ae14742a1817503d92a060698d53004a03040a380c91cae02b44eb808494eb03040a380c91cae275c81a4a6d81721b7a069c0c10192395c06989d788a6476a069c0d30182051c0648e57193232740a481570212385c77584f113ae0fd4024846f089e29b420d8413082a12b42cf85a123a63bbc25984bd0a463bc47d486c90e1619e454086970d360fec06d8a7494db034c4eb846f07ea03040648e5702ae3bac0a48e1714da13c422785db0182051c008802902863a3c1338f6101123bb405885771d7229de13c90b694db275c1fa80c91cae03040a48e1702ae3bac27880d308de113c2ed8147011609d481a82891d1e3bb42bb90b693af03040a389d700523a3c7708a6d01120a041448eb919363bb2536c0d30192395c06081491c2e055c775814713ae004438180291d1e13c400a8ee10162027c75c8c9b2305275e77080d30182051c042808b01623ae48ee8e8f193646fa0f6d0770355034e6df802d0192395c03a80510182051c0a481570212385c77584f123823b848ef91af0022003c00980290e06050c74783c523c6106c0ca8fb5064e03c407e8757062e104c3a5844700ae08dc75c80d3050209b44eb8a6d05ca29da069c1ed01a6003253bc1f514ed478e0648e5723c30424016805922e21d1a8d7c0c1028e03248d751df805a032472b87551f69470606080c91cae055c77581491c2e04246df802d00a2051c232841f00b21d1c79a906302d21c0c00891c0a3bb03040a3903483171a7c0c551458be245128edc1571dd543ae87587c0a3b3001402d51d1a206) (ReplayFast.packedGroup 6 0x371c77e825b1d82052477dc0c51def0a7491e4cb1818215a46ad8025268921c643887cc94eb3bc46588dc714ea057c72f81631dee117c9ad92229d2f45c44024a759962371c2b48d5b268e397c060845f24ee15a46ad802501824cf477b8453010a02e47608cb11b8e4d1c72f845f100a3cd474b8efd053a29d274bc8070fd615a46ad802501824cf477b8453011613c41448efb206a17c474b90cf1dd24dfe20e8f62a67b15a46ad8cb11b8e4d1c99e8e5ea6f7009414080b901054cf62a9845f244705d4983922309c2117c03a8807100a3cd43fe8091012a14ec29e802b0072128c9128ee90c4e104c2368efca447117c2b48d5b083611dc4028f35012200e42138ee8996315a46ad8025015a4c8c72f933d20ca32c4859845308aa03042ad854d055a0afc32a8a40996315a46ad933d202a00940569323007a32bc65890652446106c72f814702c6475477b533d8ad2356c01280ad264610ec2388085010e03040b1935b0ab60ab452082890ca9465e09f8445014915a62b4937b1ded15a68cb8efb0ad2397c0b2933d1b8e4df605782891621465e2b480c108464dec77b919700523a5c22d933ea6f71264060937988464acc9bbc7ed1012476a9bad24d13c94dce23390eaa6e300b4861536f88a21472285c50b089d476e22d91daa34317ac8d0536d809247129b5c02d1f694da634a912ea6cf1384282528f851a17ac5525191889e411e1fb90468ad315a47784f3f8f0a3cfa2b4c54d08b649ec40387eb256620243a587731fd23bdc211810921364a3c01580010066371c774846f0ad213c470f86c9829246422b4c3f50922114c6588caf089e176c3e184eb1c3e058c291851d0d9210942098415095a12f42b4867914ba1a6c9b2c0db14e54d8e148861ea6c3116c23b535f816240029aec42d08ed3fa62a98423093204240ab8fe90ea21d9c86e51979cbe403c0b291971b8d4d6e0b1815f1dee154c72f5359846e4b6a9abd3091e794d567958746a6a7015c00281fe9ecf17c43288f66a6a3201c964534f89c211843df534d8066426a9a5c5eb04d94d2622988288ce704ec3394f599eb210029a3c0c1032e465c20d8025016e4d1620e8ee92687010c7d9533d8182065c21191979cbe03048cb8efb267a3a5c9a0c45f267f11e440387eb1ec54cf681a81e50e860a14220826d016e030414992431ab5465e22a916b1ab611541449196a67709d4136440b883e102a96fc17508d2152427092dea4ff117c64e51f788d202428cbd1351d2e47747608237005a016c3a487470fd63cd47b190ff1df63bf43268237005a016c3a487eb1ec63bec3a38f3521fe3bf42f284550512450c30d517989c2465a798c17522f119260628f30836b06d493f46438c92111c3214f478a8a48e440e8f468ddf02ec7b946bf855e47da1d7c6bf0dde0eba99cc6a11fb94cde33f86b586a21ad23f2c05504811bbe3f286eea66b0d547d5533387961c7a998c17d1b8d4cbe0a6808ea5c711ac971532d901a11ea103c3570d3e081c18d532b806a00dc3c55329877e0fb21adc35b0d2a0c6a795c4651e554c9e3508f9a8f8b1fb43e253259152008a991c18502be0754042801708760292911c3c92445216631888590a714b7e96f853a9e6305f441a8f31012d4c861b1833ca63f025464ccc9905a94c761ec86e90e6d4c6e0c28afaa4070afc90153199e7a1544946531785a60d2416a531584ee421a989c16301154c4611b82d2a61f21bc35b530d8092008a985c27725754c261499042a1c743fc14e90e28b37166c80952599e6a4962934c46924d14c1e2a9847aa60b112c325530390164b2279fc1571e7d4c0640492ff8a9a11f296dc03308424b6a97ec46f009221e4209816925f7128c29d52f9866e097a96dd2db10b54bde11b92dca5eb0d6418b52a582124a92979c5f10c954b2e024880d25962174219862aa5c74b8c04952f1808601b2977c37304d54bb62208270a5d70d9c84152e9a0de14126a9cd5308e90ab614082aca5cf00d40b78090950f2a1c02c52e587821c7a51dc6ff147541ce0079072a5c71d6c42e862ea5c3118c95552df90661d7404852dd88be00b423c92db95e6016a96cc85b25af20243a5909aa5ab114c0b190b2811f05ac0d487830f021dcc79a8095011e10b400181288307032c0c1813ea5a70d5c18b52d182b24162967c04910f5078e12281e304154b362c485810cf14b2e237880d100a21743fe853d0a7205a425180ab08320a4c2c68630a5931514963c45b08f54b1622e89e51fb6460a961c30107661f1a960c21d257f15742cb514988ba11ea840c287210143ce2ee85e30ff1415e2c284550522437a795c0391e6a1fd48a48092855b02c41569057010e003c0098f2b014d415e156843b088243cc82b52bd850211542f580870026445e13682710556445a95dc3d705b14ae6272814d02514ade0ac85491e8f13847a352b5a0d6180a959c42307fd4ac6832826984d2488a957c55d0bbe43f47de52ad88a211343058522a55700cc20652a987fe208c28052a78b0a1862952c23700b94a8e1a481aaa5430074065929f906206528b9c04b22e54a761e681449053058c414529b80ca0d8c0905299805a117c02c874b23c94a5e43b86b6a52b108c0605293862609dc54d529188a640d2947c02d08be3bb67768058a51b36fc23d528b8066)) (q (ReplayFast.packedGroup 6 0x3fe28e9cd391546359a52fc4670bba114c0b184f10caa113c2fa91d30cf212f425985230db61a6c06083ef04f6297c30288490ffe18ac3858d6d021239c283dcea7151e3a9c73793cb1cde38b413c8577279e182483d80c0a79f21249e6cf330d914f2e2488ea704f235ac11b93cb09323c4a9e5c45302c613c478d8523089e0f7c36d85db05b218149e4cfd70f594f1e3e58788a78b13ac875519f82ae467a9e1c70b16f14f060b1814189e205029dfc27b01814eee1eb80c0a70b01dc9c2482988de106c02484150b1a4b3c21193b510523534691854d08ba4b1c965870b1a9d4ec602483f5050a00a40f293b10046423c12a820f0b0e19e406785f5277520a6211846f0836012420a858d259e20a46968d7508ba153496392cb277b1c2c6bb4829a59e01242378413082a167c9dc858d095e177422e93bd277e34845478dc70922212442887ff101a18ac23d92c90a86149c695923908a601dc4148d0ca77f1774142802903ca4ec4149908f0c5a095442b820f1fae15bc301827b1a494ef62ee845d0a9a4b1c403880d25963f5c42e870b1b8e18b41498d41276301241fa8285005207949d88022a773128c23780491a5e12bc256845b0a9a4b1c403880d100a3f5c3d887fd277210cc2ed853b02d205b40558d1d0526423c9dd8d3f262a35629ddc28500520794841825506ea083c2c38678a77301241fa93b71a7e0a1401481e500464ec48478255041e15bc301827b1ab14ede2bb82790c054ed6237841b25614ece7eb8dc6a763168c1358139878a04e40c852b1807a02b401292b0a75f08b41ef82d8a56b4ad496353ad82b2152495b881f20b149662299258a7570b5431687ff0f55494e29092530a3d4ea62aa82fb87b606a2158c2b101520efc17d53a7805644f483953a599623a8a9d1c54b1ac94e8635786b1009210629cfc4510c324ab430f539d893248429cdc9e50ee223929ccc45d08b2358a9cbcd310aa234aa89dc5eb22754e5622e84591ccd4e4e211841d1a4d4e462a58e7ca71f1abc20c514788a2451a52ac43b14a94e362319208a717488c97f53898d92345a9c3c45b270b13ac3df5383861e4e06084909b000603729b0c653254d4d6e186830902853026604841b083a217c6fe5347883a11e2925c41d24954d1634f8fdc85fb13d417e44e384e2138c13652c78a9a4b1a99ec3ff26633f6c23e5323802a008410551199fc6446297dc5b105ed432623390c8a5434ddc2004cc9885e33221d7c725075d44262349108a40b4a840c7438788a648121bec38706f9483622c920ca4c7108c931518388ba460a8ccc14d233117f621985fc8bf710cc2fd440b88ca102a93bc67f0d6d47c61aa91f0954b0a34552476986061da239ec3030e7941c6238907083270bfc0c941b5877e06d20f1c02703c5495e05793228a4b119429251f5868e47d2161c471058543960a890e4a10317ac84051598be6456252ac4470c39294e92b847a9463294c518872f14a949be9118478a4b313c486752239fb610028eac0f10329468e27881610a4145b636d85229f7f13c424885590a393eb61de82c49e9715bc8b64ef18bd61872760c25700e133b6270853a999313842a28627259232ae7df853c990f3eb43204c678aa211ea60cc29317311d9e22f8075060a0c0c016842308f21d0440741198ece051c6648c670f06306467084991fe21d8c41081189833051c7608c871992058c0b28cab183230fc1eb816b0a9a06a2633c767028e0c1418087610ee63fc4670816302ca30649378c3e8ecf332422f8ef118ce00b45ea80250116020c22980b719c230fc0ab93071fe21d9c4074c6799923bc422f8075060a0c0c39d873f0fd220143ab809305263d2c5ea802501163f94220845319da40f46708aa318cd3d2e21184789d8333247788ec1005600b45ea80b9004a021c0418453028e33847f887650fde279420d8f4a9d833bc403a830506063b045ea80b9004a021c0418453028e338439d875f1fe30c1417f849901c13b0603a8ff1060a0c0c39d873f0ebe1dd47604ff188be01d4182830308461cec0068747100a426c93d8c3f0a8602ec8614ec18602051c7f88c3f02ca057c7604ff1860a0bfc7d9c10901b93bc67788281190d3bc61448ced050a319c13a8cab1de22f542bb830106060bfc100879520723ecc3768ce1216a30fc1eb8155073d3ece3c9884d0c113bc603a8305060600b4778873b0f1d3bc618182ff1fe13b0660c90e519c1397e0199260993b48a464e4e1f88b210849554dc784f2468a6adcfdb08e932c60ab91d4995f16ac2e94a75a33a01ba3f1c03d01663eca0c1c183067915a653a85690856356a134c03d004a02143f1843b04d129d67788a751c3e32bc6e393311d8132be6588caf14ea387c2b48d5b004a00f4035811b1cbe3bf697f8ee9a4ae1b22760c5691ab600946588caf13da29d4046845f1d82010c035811b031d32c62b48d5b016e397c060854d19613b06774803924b20242658c5691ab603040568dc708be29d470f80b71cbe05ac05c8ec1195e4d844028f350ffa024404a802b00720a747748efd08da104c27592fa995f29d470f85691ab6030465780b9016e02b47608e5f1b8e117c2b48d5b083a3ba4021887b0a9a3bf414e928d22a932be0608a751c3e15a46ad8025195e32c472f841d1dd2010c42f887b00da) (q (ReplayFast.packedGroup 6 0x107c65992cf07ea01246658ff31b8e00a462b4a5f84d20fcc12e87f30ea21fbc7b287e91e661fc44288a5f27c220048469037272729ac20f8f031b8e3a6281bc7972726107c73090371d314e4e3ec8d2926a734e49c4827901820f5c95b8d6708a613c4838836702aa0c4c1cf508da0324232848c27b21214236400904f211a107c6948d6b0bba4e1468b80c1256e442e9f38d66a11b4fa49f1507b87f6141a52fc26907e609743f987510fd21fc43cb885108364b3c83d8a5f1d9e42346b44a5f88de106c0248415259e163452f93d11da1297e237841b009210542cf92cf0b1a104c1fa84ad221617746e38d391c7a119c9c28dff14be4f2c060510b9cde35ac7539037846e15dc13c9036a0f711bc20d80491dd310542cf8413095e12b49d84a6b9a72371c6b5426987e6106c01e80ad004a4184035822d06c6092c12b8a6b198a09a2535c41b20c20fcc12b8025007a09743f8885114d631e47f98c570886371c83282bf199529ae20d906107e6095c125803d004a02b40358363045a09a6958907b04d1294e0a4884087e709743f6880914a60fcc963939287e7294c1f9842304ba1fb440487f110a2106c024846f08261054967859f14d64b1c6964a6b94d64b1c6914a6b895e12b49dc93b11b8e4b1c6904a5387e6294c1f993b484bb09741978321065a199433a83f3198a31e461a8ee9178a107c65983f500923fcc0148c570b16097c09082370aee04245354ee9998a19d43328307083600f401290611fe6095c62b858b0aee4f744a443f38836108c20e83f3179e2ecc5d28bc1259e0fd40248bd71fe600a49638bab2766201a1f9c6750cca00f41f98cbb015a00948308ff304ae20a6628858b0aee22aa1f9c03d07ea00947f9425d90523ba412e83f31001207e0d6881f0a1141de81c884f0c113e1e2ee907690033c0420f8d6887e74f841f9880126a6107c7c38d2927a635ac68b82790aee4e243bc81490f2e1f6415f80c107ae0c4c1cf820106ce442a9a9ce611aba388474c82370aee09e408486c90ef21dd43cb874b26a520069f093ed083e3e1c547849104f215dc69484991ace114c0b184f12692148c2a186db1ada0f7c304884f10021cdc382870b1ad611c415f85f1203a45f41f7896aa7db39846ae8e99046e2a3c2bb827909224fb424c8efea7db114c0b184f10a461b6c78283df279218221f9d3e12032413c1f993e3083e34a468b8d6b00ee13ac2ee88030ef64e229f1ce611c423c0c03b85dd27c50fce9f4841f1a5235ac2ee841f00524f9c6b384e10a920fcc24c90ef02ae001c281856f10420794142876304260c3c07053eb801603829f4ce611aba3c0c2ee810927ce3bfc27085490932055c281881d104245e43b1800701bd4f9e22993e582c640d29f1c4eb0d921ddc09584388133005c22981630e06026404253e19a8e107c76153df81e2032c381534f88a64c4a12ecee9083600f4056802520c209a4958806b045a092c12b825d20f7115c21d844708e2021c13a8101028e02b401e8117233a41ec9a78e6d1d4a38ac06286c90eea1d8c06e93dd862603029a7d34f27ba392c7688c091c15440e03b84eb22054f769ee81db211e09cc1e280a2a7bb15dc3cc81ff1cde38b49e6878ea7b701dc2758c96a69f3a9c6ff8c091c7908ae0f3822a87e74d3c270854902ae12641f953d987ae40fa04ec28503ca027481e826b0bea47a2123d239100908561238214a19b0a1412a90729dd31074211882908363ba49c98d611a8a116c2a692c7100a203c3fe8787219a345403b816d09d64e1429d853d2472176c25187051ac61f9c23882bf207a192c6b28d370b660f7c54781ab0922040426c50cda58e20343d888071fae4f6469b80292032358c14281e51aa209ec95d90cd21ad4f6696388071fae40c4547857704f2124430486db1aa24adc6af93d788a646be0b184f10a453ba64148a53815a009420d92b10876021c13a8471088e115c830825d04ae092c116803d00d6107408b919d20f6294c7638ec91c923824604c5dd27a9294e20e8c091cca388c2a68a530d91302601e841d1dd2177484780a3078a09cc0ed8799181238ea3ccc5771b8e1e640ff4c0998124b1c8cdd38510093ba67338e251dd24b1a83dc025015a466a414c829276a41ea7a2c02903ca3d1283dc46f0836012420a859f08264b3c83d8ecf1ad212bc25693b1211b3a9411b908d1ad23b3c11b91af04ee03028d7ce2b1cda3b3c06083d705b21eb43b986c8a11b012420d846f1cda3b3c20a858d07ea03041eb8277235e3c44270854902b2423481891d38932140a8d7cecf1cda03041eb8f1708ce114c2788f190caa0fbc227870b0bb617d48e991af16f141ee237841b009210542cf858d08264b3c83d8ed1095e12b49d893d19d0615dc060827d08ce177430188490ffe18ac3858ed2a06f07fc0029036a78b01dc9e253ab82da13ac29d51d381560a4c9d5507b88de106c02484150b3e163420992cf07ea12bc25693b120f6474c9eb84670bba37bc9e88e3ca7af119c2ee93d71b8e21243ff93850c561c2c71753d79bfe4f5603b84eb10061dec36453d388ce177469c8d1727a3371c9e7d3851091474e2ee8a5f23a6030413d93cb1c7a39ac11b85771b8e212442691790f2600240ff53cb84f617741eb8ff91d4608dc6e393c9a7920b627fcd2b70dda) (ReplayFast.packedGroup 6 0x310c61f8e671cba311496d9209255609ec302847f0ff61b8487e409d820e030c04e8e41090249e473c866926da3992334d3591c811206404874b046e016c002805d100e1fac9598791046e03640fe82771cb50276083809d1ce648a423e85511cf5027608380c30902012404e9279238a39e204ec04907ea114c0148c3b187a201c40487eb0e964acc20084910ade0a140f28ffb206a021c1098023045a02741ab805d0b460c64080908f0d2a03e421284d8890339942409279203239e2240c033100e20243f5874b0802016c14bc56f2601041e061901118a63acc52f8c4f0092041c93c8fe1238a3ab2083ca5f100e2034402885d0ffa041c2a9829708ba17742378049084a104c20a84a30b1a18b414985a302d233b214bc55320623f5c8f48049238a3a52083c8070fd610042b892b30d16297c9b68ead0bba117462e8c61101e1e1c40287fd101a21743d8846f0092109420984150a9a128c2c692cb0c5a1c543888293052e3a442d191ff0cd205a411d81070a761f1c240865c989f030c8088c531d66297c627885b1fc23a6a759d2ff10121d2c9528fe91d55314e62992fe8cd30f5c65e866903553a7613a8fec98a7404474e8805100e3f5c3f5880d0f622174404874b101e1e1c62780c32566124452f810921360174000901508de01242298425238a10542c68e9508ba177491c862d09be0a4c16482cd0b4618140b486db1dde06aa627c0c31d3a404440387eb080215c4959868b101e1e1c404874b1fae297c084909b092a397c02e802f0062313c629823b0a9a05dc3c488391d1a177c370900a9d3b404406192ff1d3a11bc02488090e96042402e8237266e117421284150b1a1534965870b1d653a76404874b02123a7299bc23726da3ac274ece5f00ba08dc74e52cf888240f28ffc27b257544a62298285021201741168029011608340a39382a0e34c0496d501587ae32f40aa8669034931160198c44a0234bfc06188070fd610042b788090e962f46084930100b903b6084938100ba0c3c11682108187030c69680ed14be34825e6c9e5175b1fb44049278975301dc80840ed9a5a406469785dd1a4a09ec93c88071fae18143738d30818744a40618a5f01da11f42ab8d4081db297c403880d101e3f5c3f587b10f0e0ffc0768d3f0bba34d413d86050dce3502433c3df05531c2c39b40ed97522eb404686231a6a09ec1eb8155257632f410d854d02ee47fc0d682a902163daa061c8671aea34f493c88070fd60ffc20085790ae620343d887d50ec22f445e684951aae09dc1eb815506264c2c98a839f074a08d4117829b0d8220e43c480c301d9219e97f88070fd6219c80a4a538b421062433c4531a7a201c3ea87731aae09dc1eb815506260e7c1b3886720e205a426f84f114a6346a894d12920324bfc40387eb259e4cdc22e89e51ae14ec613d86ed274317743025337900e203496787b10fd610042b78c9d266e35529c3c56f1ff54b3e40387eb080215bc40687b10ee64b3c99bc27b25764c061168ffb80520a147fd52f38bb640f2967c453206a058c3648d12a3d309ec37690f582b243d2894d0191aea49e440387eb0ee627946b78453206a058c3648d1aa02b27946b74ca981a21cea635c55d22521652626c03325ad312601992d725fd311622c8807100a20243f587f50e964acc20092ab2412016c345821d08fe4aba614d3371087210c43a442f80ee4e1a18dc839107e1fea129c83d10da1ada097c25d04a604bc6638c7b085e316c7b1831b0fe104be129825d025e3214614842f189219ae7b187ed260110be01280ad0cce0a143a180870876110480a91e9210504be01280ad0cd60cec01e8ca9256210bc62285dd14ee04bc610442f99524ac4335833b259e3134217845d14ee31aa626c479100e203440787eb0f621e1c7b192f3052632f462652f3815a0cd419d803d014605a40c892d50a9a31349688c62a59f0094056803d025f0a140f28743010e10ec21e9015004604bc0674ca9815a4ac461e8335065232a41f483d70caa28aa958c4710d5a1abc15f92f2a4071c14325501189ca48e27fac5dd14ed1b563f888510c11111e2ee80d380ee034a08fc0c52021045e36a8447007a02b4012811f022e0aec7fa4f4789c23d1a832c545203d111e8328447207928762bb8a1c9feb0adc19e82851fe9032e065802294ef15dc53b519b9d1237e497f85dd23353fd67fa8086a3cf081496950f989324cf2254c76301b9094e12e80ad0856094c238865514710f4623c900705a5094e01280ad007a4ac44528ff282ef0f440bb81a901ae06aa122c253048a0cf2076c10301b900ee061803b020612a4076508d9ec61fb4404924aa10f31547b150378caa174a65ec27b210d32562158a7498ab1fb44049346827303dc09c465f82da197a5e1c15520b1297e7b1857704f21fb48f390b6943b177485b466982d243e232fc14b20b109a640292c684bb097413483f30cbe2f1c20f8cb48cbf108c20e8bc287e711bc9d0426984ba1aac334865f066a0cec357841b04d2331c63d80ad20c2095c62d858b0aee173c18d87f121de330c22990b302c619540c88afa863721446e39203199d09a635886af083600f420b86690cbe0ca420e8cbd015a418412b858b18aa0c6c2bb8a1d0626325212ec41b04ba1fc442883f304d2297c6628c79178a))))) (q (q (q (ReplayFast.packedGroup 6 0x4540d2908f155e029c26490ca83b3053c06281d103b205a41e781290ef21dd43ec8763074a038436d84910a3d40de0768d6ea02b02bc8079011801e3faa805c02508561f8a7f7c0af229d3f86851811300e13dee2bb84e110c53d662ee93ce9ddf1f147b14ee98aa211f274ec6ed02a6141243ed05b190d157e237887c8187116c23c92db100e201411b87eb0f861fd406192b30802157c904868b094a43ca629c5e121e52a5e2f8859a94b7061485846e1823a0454847425d8d3e0c620d2d33906321a6c28f412f8d56136a076c54521f1027612e812f013a1b840d28e4b01da3b3c7418f630fde1d942bb80c104fa042418981551dde3d6a3e0c14b02120c4c82640ed834a392c37080ed19623b32076c0c108a600a472580ed1c1613c48eb8163011604240aa827514b6147424883ff0f821fcc00187512135296e0608e4b152e296a076c0c1029600a436487750e961d8c3f684010ade07940764a9787b63b4a3e0c3ff152e314a303c40108733dc430341a58dc206947368e9d1cda10e473589e50fe2214480c8e6f0bba4244060443988a610e49f28dee887339b4060827b00ee13ac0a780c5203239bc2ee8467087242dc3e08f870eee15bc3d8812d1ff60dfc7f74c4f82da313a240d0670cbd06963708ee9187a03041eb81a502124e940aa8eb31bfe058c24087490e9a1fac3c283ff035a12442a193488903042484d802b00663a64237842508262adc52e84af06be04820d2c0c107ae3ba40d284810e921d348188785256e04240aa81ad0a5b153c78a44819962426c6618cc1005600cc2408efe834b03047bd87490e8e1d343b987eb0fea1e141ff849107ae04240aa86c9035a06942a1852d0a564d249048e2100923d627bdcee9005203041eb827b0212055484d8eb3005600cc7ac816323ae296c9a4849107fe2a5c86e4f599c420fd42378425082612bc2568f449dd33ba47528237021201743a487610f22030413b831302aa07f4777c00b01b93ba60848cb11e22114c06083d702aa3acc9f28e2a94b70fbc5a084cf14b53ace0b690690d913a7661e8e3c98a7055406f4c4f82960692626d387080131162ed92ea9887177423187be987f177423187c2987b3d8c2bb8279046e1fcc7ac875123b121a60b488688e7304244f2849902ae4722370c6e1187a11849b68d5c8dc31b843f888510fd235a46a38d290e7235ac53585dd270a345c060827b1ff2442a39cc6e10fde3d943f48f330fe21f646b48d471a5240649a946e19ad23d8c39c86e1187b119c6b547399ad23d8c69c8d290e7235ac6588d671ad217749f38d1722064e22610c27b14fb1bb47c347399ad23d8c370d0191a71041e21292fc820b1f6c1d2409d825e097422d809d020a041c39c86e114fa394471b85dd0aee42dc13e8e4694fb11e4403880920623f5c3f5874b1ec6466c53e8e85256e39fa53ecf631d121774959849108a6058c278883f0a46004408487031cbe3ce474084250caa3a2c3858b868dc3027408281070e721b8472885dd14fa4dd47264a7d805211e440388051fae1fac9c292b31bd2124441f46e1813a0414083873908f2201c40688051012203c53e87eb10ba1d2c3c386e118411c569c28e0c8dc3177420085710aea4acc7f48109092a1b8484d8c7d19020174024846f084a000401780310a9a105491c858d09d218ac32e87150a6a4a8c3e34c219fd23b5a53ec105013a041c39c880710121d843f5874b080215bc894483f88a6058c278808b1d3a148a39ccd231a9a11742ee92ff100a4e1468892ff100e1fac7eb87391962352239ccf631a6600a422984f102c6022c1ff8275092245b43024107813a0414083936d08b61ce480c8e371ec61fb4404927b0a96394a39cc45b0c46406497f88070fd63d8c74088070fd61004404874b100a1fd401992ab1cbe016c087c7fb043a043c7bd47138526190a388c5770066042493146e19fd2042472f8ec4820f4db404e8107020919a64f2849902ae48843f741079a8a116480c90871a65041604e81051c9e352c3348ec725fe11bc0248edb08ba201c40287eb0ffa4acc24884250826153425193ab1c1e041c9a484bd0caa042453e4669813a393c6248d4a87a7456433c41079fd23b52082c09d1c9e352c082936d1d8d041622c8c4d24f6155c76e40c380661164403880510121fac3fa874b25661004955912b00b502760618107013a297c08286691c7e0f4c5e68e428cd30414061809d14be041c1e98e4308ba177493c880d10ba19a471d804908de109420a858d0c561c2c722466994be390c93c88070fd6100495988051fae15bc24887f50bba114c60e8c2125b64b84116858d22b240dc32a85d10d721334853851b0db6181413d8e3887a7297c1e9936d1c750f4e3118a5f1836307c42d845925b6201c4068805101208ec11987eb10221fd43a592b3080248249558e5f0aea15c423f80e90ff620fc423883d10721f1c43687130d6e39142a583d30e7104160618107013a0414024802907ea3fcc1f9848188de10947744105820a216c93c90191ccd041640387eb080215c42ba856f256620243a5880d0f623f5c0959019090217743348c31185a395413d86051ff61b84116805d00b60b641698495021a041401883ab058119a640387eb080215bc8384481900e1fac20085710aea4acc40287f51fae) (ReplayFast.packedGroup 6 0x1dd408084a88e2b030c04e80af24ae403c7158f110e2a21e478087e31e2e118c062815113ca126441787ef1d4a1d949ee80e0905f139403b89e50fd23ccc3df8c4521c908a6057887904523c023f1d2571c56403c78882bf015e21e478080a3015200f42388d691e2e08a608b939b13ca14ac1144715818602748078f1124ae38ac29dc169273508a6594938c830f0304083c5dd13ca3dc484840c3813a030c20d8423083a041c0578229001e00943f38d451a9634442af936d23de01dc22d84eb0b1a35341498186845302bc92b87e3201e34446a28d4b1a9201dc024846f26da47bc20a84e11a9a116c149858d030f177487541078e2a1074211841b015e14ec0078015004a00a43f3845b030e20bc237887923de10540c482930b1a08a44208a3309c2151497e882b1fae041c68e8dc71a1d041e818810690830a4c588845302ca09d4131844f09be2f5c2ee90eb0c5a01dc42b93b31a1d20be6b18d1527b634da0c3c4230e2a116c057841d083635d468d8d61179e2f4c03b84eb0abe16942cf846f10f247bc209858d1fc605a40c38293095a047435d90eb0bb6103c6b785450a1b041c90988e4881f114c2ac816524a6113c286840e8a771c5420e8423083602bc92b87e3201e116c4208859009211bc43c91ef082610540b482930946163451984e10a8a14ec415882f10ba30548c58d1c982b40c403b87c30bba3a746ac4a339ae234642ee93c490b3357c6b18d150a8a2ea440e81069083108c38a841b0fc6116c8079257083a02bc6ba8d1b1ac235bc272804908de47bc2af8413052616342518545277a216238ac423083a106c05790110fc6403c38a9257015e3c944208d1490d33fdc30448418a8a041c40e8f3311ca21a48724715a6da357a064c0250fc5030e04e80c30191069603b84eb0bba3bba08fc4991465030e057811f0186069442080290fce116c9ba8715086617747088ed71d122c442ac81651ec6031413a87ef1d7e1d94189814f20f2076238ac45b190a1c5460a8e84990b116c58884530ab2059413a90b70aee37e403b938521761fa424892b2982b1fa47b14841834a030c08f80af24ae403c22d80ed108129867b2880b23b5210676b8e0d0bba4e143f48f6308023a142b7828503ca3fec043821306ae110418c866109c50696061811f14be069401487e708b611e440388051fae1dcc3f592b30922279405788410bba4e147008b110ab2059413a8fed0a3d21067568e050ab2059406284eb21963a54812814f14c106960618a5f023e116c23c8807100a20243f5874b080215bc076900f24ae02bc42085dd270a38046098c150349210680780af1d5a339c67181a5850a3fec0439005274e095421d8fe30149030e08f80c31db6210400780290fce3a1c70784eb034a3b5452dc545022f045c4f241a5990632140578b110ab2059413a81a51d79210692b900f1c1e3b5427585451082201c8c18edc90833af40a990310a0a1ba476e40c38186003c01487e708b602bc23c8807101a20243b987eb0f621d2c9598491108227947558e31046e3d4427580c500ba3c1c06b8a6110f121060578b1108a615640b290cb04ea147405280a709be05a414982d3046e3a4c70187f7829e21023f3c00f002202bc0c2815f232d030e22d8479100e1fac4f2845b08f220343d888070ee6403c92b80af19ba3364718807709d6030c783887923de05a414987e701061d0c13a93111d551f9e0a38840823f02bc808845b20d20124022801924ae02bc02382c308e24ac415f85f120260c24794908b1d721f9c325866f0b6a16cc25884d909b612442a18d5b2565045e3f78f65020f139424c81510a05032604e80c9020e045c08f8d4d0bba1fdc0148d330aee42dc13e8d428fef495c8078d111a922ea43f489e4823f402c04e4117a016352a083c0af08e2041c7f790151a92045c00780a502d206149cd8d10822f3fbc92b8d1109ca40646998d431ec61bb40a990650fdd041e6a590b515f64c6c76a81692736383a064c0c90fee041c08b845b023d045e0578025216a495c3f18427022e296c8ed8807100a1fac7b18e9f175237f252dcf091fea3a6a083c0af201635846ba887908ba06148268d1b1ade13ac2a291db100a1ff408347f7819202bc3fb8fef20320afc7f591ef001e34dc8078f6326ee357a3fbc0af1fde3c946b040c988b2419c80580c9023f421c014811f01da1fda08fd087005200540078011015e2c44229855902ca296c13a811f088a432c29084910db60ffc3f888510c0a18242ee85771a7d047e0578b1104ea05942299025014e05a40c482b704c6113c26f8bd70bba29dc6878d3500ee053c08f4bd78ab22f5c5ed8d591a3a34fc75c831303b1421e0579257201e421c0418087028e110407687f725d635c468c85dd00ee13ac06291d0a10f09d414287f721e63d8c2bb8a770fe2177442890871ab143ce69f8d0f1a6a01dc53ec4e514f91fde6b88ff51a75032622c8407015e11c4161804725620afc2f88feb015200640158045030a404c1848f292116446475c87e70c9619bc35d858d0b6a12c420684db0fee150c06450dd84f6421e3768608822f009408b828503ca199c043844109c541a60578feaa0cf402c81b904d97a62f3c057900f162215640b28011001e00a413a8a5b1a7a346c2758d57034b053c18981d9023a)) (q (ReplayFast.packedGroup 6 0x405c29050f3893a123a126d3450415090e1268243067943ae15592ee910705ac44192b8a17710041ff856f09224e7a84ac45923f5014e0fe800300a603723b8d0810ee244fa802d0050ad111d622d8474a11f155c6f15087a18a138a842c653205d41e62a2854b1ae541a62a58568a0cf0a0c30e50658dd210c25f7c16d1b092fb65f68bef0cf1413e2688a5ca09b1ba4284502f8ade44ea813c56f271540962ab8f1ea03310a42095015a6621002808c4512275402e2a18476a00b152c9354ff78ca6446a7fac293045a0bda7f7c46b09d605f490f47138b1a1c4a7f6d26d0a5622227f1c6af0d56175a7ddc3070616082a7d8c491091d3e763f68809249d3e5632882af05f13e1e8fe8da29ef7092417c4f678db60e927acc2af202528ce3f58a329eaf0abc8174f459f2209ba79dc3c106c20fb2792c7eb22853bbe37383db07493a7607881209d0f3a1c782841f1ad93a1e20e84231ac9380e184830b04e5339e37393a099c732cc20f8bc499bb0d447ce4cd9901a49e2303c5770c0d11d62a58474999f1edc7dd4ca98b42471423684a7105e175c25685870d76416c6439172990b178c6804c458fde1d940714c438032004c0354c15a18e34d25ebcf650a0d2f4e02184169653167c8ac4a87805a2a1a53ec6ad0c8529ae2708500848f091c93c41898b1a0622519c0d707fd218e219850090b31b9c5274857884a28e2420c5770daa3d8a417c42522d120062bb86e70c111f9e2b790ac8f7702f412787ba8fc70e4450247c58922481a3bcc42925e11dc62c3869b04191c56921829305ee08b496e45e388da16847b345a5893e3ec22a0c049082514ee35286a70c5513a624c8d70895309cc7ca908488af15249b3440f8856028a0a0c16102810ebe24c84e124350cfe25184d6858732a402c42638a9e0f7c0d542298bc613a43df41d98d2e162a0d2c54b1aed062622e918a830f17d413640c98aae11f2061c3090616404a051c0271e75027604e8185015e028c20d80c30192061c0c48ecf27c2382c768804908de10548f785dd0b1a0a4c1d74189830e0274051841b0192061405780c3031238ac68b8e2d083e177471083f5009211bc209841523de12bc256858d0526119c7a2862d1bfe4ecc42b4189830e0274051841b019202bc0618189034a076420f8263001e00a419f822884c7106c06481a503b2107c05782630586012419fc46f082a21e48f7858d02d20a4c19f85dd075f01dc2759372867f3a9c7bd8f12858701dc77f8f031d3204ac2728c9684c702bc060827b00ee06140f28285010e401421d843d08822e6484184e305760c24333866f22320c9c7a280491dfe3c0c8278a7c83b301dc6b58d6709ca030413d86ed08ce3e1a0d2c077083603240c280af201e2c44229855902ca003c00a802904ea0694060841f045211bc20a887923de16340b4829304c6113c26f81d91d4e17749b942299e06413c7ac9392834b4f4c6b54189830e0274051841b0192061405780c3032e33146638f1710020fd4024846f0abe104c43c91ef0b4a167c25184af095a05a40c48fe3052613ac2338eb9067e1aec7a28ea5034a3c44062849911ca054443187790eea3ccc3b985790f621d8c40e882b01c2141c2a0831303f60ebc16a41a59622098c2074187813a02bc80880a3013a106c0578047058611c40c2900f25620afc7f580a923de0064022901306120ddc19e8eb90cde198435d84b1094213620c2c7e724ad04762ee811588ce4e12051c0c3013a02bc11481850146045400780290fce02946ff8e0b08e23d8c2bb82791c5a1fc442890d6822b028c114809d0186495c8078e0b1c5212a40c340a3813a02bc0c288790452030c29d800f004a00a405180a508ae10ec23881a5022a1c549cd811713ca14ac3f887e910a21fd49c28a6b0bba48247814115815e2c442ac816504ea07443f1811d022a332c667908e8a7701dc04e80af030a21e411480c3201e12a429d871509ca1dc4060812b02a61bb413d8f871d4e3d8c3f78f651ead1dc67418ed11d863d8c62187e88e2b3a8c7898ff51d9914ee254812300ee027405781850452030c060871509ca054c37681e5050a021c220939b022e14ec13884e30a5e17ec1e386cd16611c5605780c1201e3c4c7668cc31982177413d8285010e10ec85b80a9014a15bc15d8045042b08547fd44a9813a02bc0c28471204d0616114809d015e030c0c284a91c161c5400780291bfe3d8c3f888511b8e3fac7164715830a403c7148715030f061c7164715830a403c71490191bfe3d8c2bb82790fe221444ee8e2e8a7727940ad90950f8912a60b4939b0a7600a403b809d02d208a405780c30e2a06942548ea31e2613ac3b844a98ab22c4413a816508a61f8c75384eb09511f8e03b85dd08ce4e1485d87e923951c560079069013914ee04e81690452030c807853b27361c520d2ce831da2119c0d2477188ce325a38ac0771e2613ac2ee846710061dec06281290dc3053c060453b84520274061853b057e02bc23880a70032403c27580c52032404c75180c106ce3d8c0a78771025908a604e80af018633146638715001e00943f38d691c561f8c0b480a3014a11c478b82291e2215640b286e103a11f8e061809d0e2a1f9c71580af09d600a4752939b1e222c442ac816504ea12a606081d9818a053c189812903b2) (q (ReplayFast.packedGroup 6 0x27fe163809d13fe2aec62849ff858e027420e803915760c2c18491e305260a748098c6893fb017c163809d023e3eec6178c3b14e610741428a5f1839063622c922c823f047c02f82c7151229ca08fc05f146e2af408f82c706560c841f4832d04be19c4332827505122e840c68237183a0f5c37d8a66831b0c2418389fd13fe0de40c64ba1994a312c5cec42314bd047e163832b06420fa4196825f0cea19941838ba517562eec13b83d7140e047c5338a290c2a162a578c28901392af602f82c7017e2a26500805f058e027251bc02915123fcc55e8285146d2af67b9805f058e027455dc28514e52a26184918494f7021c2209082946f017c163830b061228da4f3ca8900f2279a539c32d06560c2c184826b04e217c41624a6786120c1c510ca1914420e145174a65865a0cac190832f18ca33c45ff829d03d928de135809b017d07b61eb86750ce2199433b931503da04ac3d58f35012610745f64a0186160c2490c466b870601e455e418d86120c1c5788a7b00f2280208fca0103f2286203fc4330a0d017e02f8abb023e310403f866b031a2f9c05c86750cee19943388fbb17da2ffc215858b083a15dc51b466b80fe2ffc4e98be7173a108c33549d3851600a48cb4829900e4c1a03fc6750cca299403f80b9004a29cc0c69171005600e47f98829197506361458c2480ff06344e98a6714ca117c185830d1742304c0158039005a2f045e78bbb07ea008c014807f16122eaa609cf3506160c241868091012605a4149904502892e860c689d302ce299e61c8c131fd22e82532c9d30e8e20146248a6514ce2f2265bc31301c5312640287e913a600945398c49196e483465d4cb7903a117c2a9922d0932453c6494c4986160c1c66d8cb7083a10047b1856f04b6084462f49d3831a018422989d30e8e299c7aa8ba093a7018422f8f3502ea274a606c4211891276e2298f5493a722248318c0d1f762e820c6c9d306560cbc091818d02d6117c06289db25721ddc8c549db82d6117c4ed8f35235a22245e48cb71f77009453949db829205ac091874714ce2f2405c816713b5299e016810924c1299622f930694af3cd4402930693a70cac1978123031a114c4e98a571eaa2f3a52bc4231f8d274e229816b14ae3da47aa8321065e0c1c09089d302122eec5d5828123f5295e0a4816b06420c2c19783090172048452b828b005249f47dd4a5781720c241838a5700f248848fd8bab0212299c531838114c9488605c830b06122eec135810905ca29a28fdc31304fa2b4252bc3071516295c0848bbb06262eaa885c80522913d6618583091eb109a679a82689883417c02f4c3986560cbc184830d032a04f208fc05f221630e408f8ba508460c2c0148c1d175a443c6204c3998560a04584919718392c262fb86750cca0c1c0f5831304fa15dc2c58b08823f00945398c2f083a02e43328677060e10ac50d91fb1872128408f51fb88a63da461583131839442e61d905f86160c241419216a0470a4c8094c25849e442a3b7c4230edd302e36d850496b7156c26a4abb855a017a031d05f24f5017e02f8063176602b490f405f984a018c5d9802514e631dc02f8abb0a860cac1978309061a2fa40ca8175007222243aa90310ee62d6c3648f31181603640a293c109be140c63f4b5b86120c340a38149027a302a539c30b061a0fd481140639576150c612842308b632c493d8c7f100e1dcc3648c0b00c3058c910405f80be2aec5d98c2506560c8419783070ab601840b1812118160644084924280c33094195832f060e4884605819102da0524545405f991a0cac19083f1184a0c1c92a806116b60cac19083f11576150c612830b060e0c34012805f00462cfc021806280bf2d6c1858307061a0094056802317d2010c02f8c7723f6107453951fb96b60c2c18680250046010c63b845f005606740488f35100a47ea030c32b06420fc455d8543184a0c1c20d925700c2019c1fa8941117a31dc0ce845908ee201479a8889015a2fa292bcc8d06560c841f88c25060e495650c83db18e1490e0b68a6496b70c1c1fa894300c7107463b406180c2018c7f94abb86560c841f88c71184a2aec9218b5b144d490e61283db19194886278935a9577309455d8b5b8aae323255dcc7106560c841f48c2506120c1c64683db16862d6c1c18381157601e458b521f813a447622a80252239486e2c19146a4270c9419883eca3ff13846aa51ef800248e28ecc781034d453e0ac914ea3a315bc30051cb8a923c52537c2752741150623784250a8212f453750f3895a43ca8e4c3db0e6d46ee3f38600a337160c92a40c981923c7a8cbc2511f75453622786f7229943ce06690f295e700cc20e8af28e6b152c39a518b90164c1a8c1c033083a201c40288090fd61fd43a584011c3e016c2b7858d045a17428b6c1ef058520ae0b686c909d620aa777c155062609f43738eee95e7426c5799278a2d311548dd50d98d7a19e283bd0d921353bbe83b8eeea2b30d4411e514f8dda1422874c69b06390f561ea90e890671b249d5877b106544fe2ab847aa257246c0fc8926a25319bc37d40dd82aa0c4c06e511b8626080288cd06b21ad2eb65d68f62a217009c7dd482b8ee620ac29e5103886614f287ec7650f2943e697a80708c1b1bd437b860d232133c66778cf10679405e222843b2196) (ReplayFast.packedGroup 6 0x10c8fe8edf0ad205ec051806b1d16040465b417b9e6a116c27080ad02f636ea879c545230245b4879841d24663b2a879c4e1093243cc90851818932353c9bc8ed2a2db43cc270841b093248442a28ed2a1e7056c2b450c380e201b47bec04123392e6e81a8e8a96eb086c1648f7c96770e641c48b3a87d3073c1f44b3d86f60e541c68b3c95c32b845ba8b9b16f13a5e74b92fe9e9f11548fb4f3f9ee644d477cc165017d09a61348fb49de708dc7a74cf382da4602570c70519e50c361868ae084570ae4115403b82e200ea1c3c01b070d217e186885e90ff11ac43f473f804e1cfa72dc4f321e5157e024855e8133003c04c4e1b851a4d8261ac05f186933160688cc49b871a8c942477d80ee1df26abc575255d336e23392ca81f703ec0604ca78d9e113a59bcb3726662e4a651c02d1f6a1d5439ed031233d15860628151247905ee0ba92f1199202520bcc553005a05d47da8f3f0eb103ee66d8e1b00ee03ec6ab8423194e328c8348e5b100e201440487eb1e6a3bcc3a584011b8607c4923802d1c2e497c1a7821b02f605e40628789001a15840f7873c9de703ec6ab82ad25f93a4e79a87f51fd9396e07d8d5708b649ea66dc0fb1aae336c72d92fd08464c3266dc0fb1aae4bf421180bb030a057c6e186df00ea117c0168e9319b6150c772c477100e201440487eb0e964acc2008ebda2da016a66dc0fb1aae06146e1802d08be057c97e80bb0846430c3f592b309224d2424c8ef281f704f46e18cdb1d7a3be44028f35100e1fac22f92311cb605d444480fb1dc9336e77c88070fd61dcc66d80b92462396c1ff84991de64b543648e1aa463336c85a89e51de53be609e8dc319b6493a772cee523fa3be266dc13d1b86117c9188ebd2622396c66d8807252d336e9188ebd2622396c8188773233e1b247798cdb1c3548c620e8ee523fa3be409e8dc308be48c472d8175258e36fc07d5231883a3b94021841b2461385e22f802d1c2e49ea988c423218e355a986d30d1aae0ab405c8dc325aa117c64e8ef2a61b04241568dc32607117c0ba8a869f83191c32082930b1a3f0297ecebd018202746e1845f08464bf423c50e18526438297ec02d100a202479a874b24be43fc02d82931df208dc2f8903d1d254bc623480750f7d4606364854d029204248c052ef816e046c760c42b1d814bae09e80ad1ee5220e403888310094b8611b805aa43715f490d52b98512187a958c40110461412951d14f08ed4a5e89f8568a4fb448c86f526188a6495e0b29034a4ab02c404e5243846e491a91dc55302123bb2913c22d24431fac62652198846485e22f93749ef7478c158c293207901168008045056a19441588f7a979b108c5e680c096471d2c3f68b23248d02a623880a8a41b108c50e51fb90a24cb28fbc2890bd6021c22780130ce609c28f4d0870c3d3bb622c84211dd9471e148861aa38319046439092a37f107c9aa51a983b6421a8ccc41f07fe10047a884e10926125c6298802a32f0f7c2b4518ba2c646160af92bc81533fac2f882bf0032006c22780a90ce6404a8b8c46b01f5453e2a88568a28b1b94376856891c300444704b858dfe2e1285fc63907961c6a850c5dd2211411600c801300d93fce1e1827099e72dd46798b9b8e522e6a679c72116ed2e6e3978b9a99e311546354cef815a4b5266dc0b925a932ee7c58616994b151427085031eca4c0a635c15f22d531960629198875f056c1d74c51853a0b52441c7731e6a220a624c087156b004c2714aab8aa64c1c40390311fae47a254ec16b11111ee607392c3252d0c5618a87b9047d0c6e353855d0635295652a864686fb2a741be8ab515560dec5564ab5871a0e0455a40f381e203cc0524c418e4228ba2f3c5e70ad90d962d0887b0b9e321c1b2917298770afc857448b814e0f2405240f9891603e40674c39805246fa617c163217d309614091dc983b00b48fb4c17a382387a609c3c107761b625ffc04908de10525f6d0c717752f3e0af916297830a34128858504192e862128ba0974b471c7a84ba18b42175a5aec5310a6627e25a2c42324f236fc87f49ff893631aa186c30b061a0fd498640d19402034239fc30b060e16148d440d180be03445e7813d17fe42d47dd8cdb1976107439f8c8313fe48ec91387548e7f03445e781d1a18e017a09ec2ad013903465ae8c8301a20ab45ff40d180be2d7464180bb08be00b406887e90fe61fb479a875110120244930927b02d204042a181d102ca2d12068c02d08be2d74641805f13a6319421192b3080203440488169027a05f460b413d86120c340af813c81a300b403a84230eae1d2c930924703de034439f4b5d88460c2c18382c7013a2ffc22f802d13fe024c3aa87570fd61d2c20092470ade08b411b90a118c927fe149829d13fd2d16679855119b5014e0028052957b17ac7014a898526030a532c2c51c0528de1858309228927fe1858309202633ba4fed05d035119de31e85d6885b09d408f41ed8aa6327424c842d2421047e1858309242d017e500811f1f76017c16386750ce2199433b809d03da2ffc5f68abb083a297c5f3466b883a297a0f6c6750cca017c08f8fbb13fa27fc0f5858b058e0274195832106160c24539827507d219ac20e803914be32945329013052607b2335c309060e32ec649857707ae2d145ae866b1451)))) (q (q (ReplayFast.packedGroup 6 0x128236cc6d9208d47de329858aa3e7161432a51d9877a0b841f851cd877a0b8c1f851b786a21ada1b6c3b106d931168778499188929562f28a54a3233cd43af5181804a020a051c24f014545b62bb8ecea29f00947f2514d82fa1432051d07301450d661ac812098e715246395115839a0fc21b7c3b306dd442e4718022a187236c011500588864c127a7c35116e93bb61648d429d7f15242a28e4a9d7707341f74eb788aa185a53dc02914f539fe0ad80c08ad715ac21285aa9c8f0efc0c84daf887a112428e4d438436337213fc27f20752bc601082728c0f056413e86ed0c0d217e36691f280cb0d8c94d806525f11e963e587a4861b0c3475d80c110be350c21189e5061a3aec060885f1a860d962119376861b03045788daf08d20c347238365201a00a473f816510be350c211855926e21fac1ff8f630922453c07d4af1861a391c1b28af11621384e08d878c90bf03041868e47216a3aec012885f01d931d608d8043084e48ba42fc30d1c8e0d9420d841d26863ada1e9c42b18e90c3642f8eb70182107418687c51b5d0c361b2885f1d6e0f4c1868ebb08a60094578808690bf384c6a1842710bd384e1868ebb0182384c6d7910b0139384e0608e0788460424981485f861a3aec1b280c10086153401292d510be01ac7038daf020205240b5888b23b10c3618680c098df177488a430d98de36bc04e819706ca0c347768eb710f30fd443c846f1e9d0c366378daf06ca009422d830d245a3ada63ad0a3218531be24c8157236e20a21b2c365015a36bc05b8e47018231bc75d8c751053117c4144c7586ca02dc7238c6f0e7a3aea639d19f02ae209c3c381a6979b1b9421843658182350c1b28ebf18de2f3475d43659a8631bc75d8365013a36bc22f84991c250d961e98eb708da350c2118c6f1d76401463a8c710bca476c40387eb080215bc2d0864d06ca174a637cc73015a36bc05b8e47018231bc75b9069883a1f12637cc73016e391c0568daf02ea03042a6845b084e31bc07d8569258e2034402885d0ffa47f475f85dd0e1614fc31584a30b1a2f4a639c0c11a86453472380af1b5e1564834934918e541a66a180c108b6124495987ed101241a493d514d87a63adc6a180c1032e02fc92a910b88de0fd4211845318ea31c497f88070fd64acc2488efd1c0e13c40b18e5b229a148a883c56f21bd401621283d31d6d31be6378eb7083a00e474b910698df40146a191fd221642d46375005805a108c74b8e470ab2453c24892b30fda2024802514f884600b474b8e4708a240a4639ce0702fa41a470b4c6f9c8e3afc6398c6f004a189c703911982c6459a313c45f10561c2c313510b8a9a441e85a8e46a1e700b496f43d3818211646a1841f07a611dc80fd06901810f4e6a18eed203e030422c841f006631d46388807100a20243f587f50e960ffc20092ab241201642ac84910ade1634251810123f2135c27784ed0d720f4a80fc0c11d76453c20f922921293bb66a18e47018200cc08490691dd916266438f368b0317ac143908103ca186c30e85890b02421c36690470cf213cc2274fc1807211947e04fab88a60a3c9898f6b8026443a7b0c025015a021a079c17522e1011e238803d008e01ac036848b01e64c827afc45f0fd21fb479a87f510122224936852b08ed3b7e7c886429dbb0abc83f4a7b850a29ea367c6cf0e313b668fe8db09da7051c8b34ecb8626080a745c22305891d0618183050e81397e7b582a29ca711c47af4e1388464acc3f68809254536ee2208f6081ef3e441e6818f032a424c07b81429a9f17ac1374cb78dae138a5ebcbd7109d181e7b186070fde10cc80f4cb18cc219b42c54c9181e20642647c3310646097a646c45f110649fa645c8891b7e4252305c6f50c161bdc8c84b9b815a0c32443d23922151f1601c8e96815302bc054460d901611ea2a0d119229108160198eec82f73b4c1028d4f0a8236ec0bd8ed90846183470987c507fe12449a485430ab2385c0ba8e528f8b05ec76c860d1c26058c27882051a9e15046dd802d0846117c22987e90fe61fb479a87511012024484d926b02d2394c2a18141216247e429086cd0022127c8b386fa8c1b08146a785411b76183495987e91e6a49a2306c2051a9e108c2a08dbb018a117c0be9269150e1d5406b91068a831504729817b1db24df404e4541840a353c0bd8ed902123b4c04e854119e6384a2a0c42308a6323464884f102c644d4745938b25fe201c40487eb0e964acc72f805d09223b2c0fb93490a4611bc3068540840b05ec76c8453004a08146dd91cd01391b0e9698a1a840b32c41028e131ca63b4c6478c8b0c4f05ac22f80c502921534364888b27aa20ac91e87770f021b0c1dc86270eb2069c38b8fb502164cac4434205996200940bd8ed908a6394c7698163262609d4102841d1d9615348fe8edf22ce3b748a488071fae435c2bb8b9a840b3b4c0bd8ed919de36ec22f816309e2114c10285430f8a1472102ced302f63b646588cef1b760094229931302c613c4729926b100e203c3f5878707fe12442918e9702ea00ac01c8ecb084e081408081a7155f05542b4420580de081452eca5d01ae4d9252eca5d01b22aba102c357040a3eaa2f3c59f0bcd32c60bd90b51db105ee769916d2302009424c90f31ca6055c8cf8cb1103a208420e87631d96) (q (ReplayFast.packedGroup 6 0xd43e388471bee1c2c86486310bc2165a5d9c3111be60aac6f484fb046e214c68644fb9bde0aac6f484fb1af60a7416987b1101a2eca27dc4fb1a1a2eee18888531be52ece8a48bab8a9637da429c45505123d823d9c02d248e1d4c56a44fb9bde13ec96d8dec89f737bc1558de921c635ec1888df308aa108c93c8807101a1fac3d8840105a615bc14982890bd6353c2d191530c3d0c461888d0d09f6108c6f7431189f637bc1888df523fa10746f643119bde0aac6f48311015a35ec3bccabd1b8d0c461558de91bde009427d85f7083a371c04e8ded10a635ec3bc87b3053a0c422fdcabd21ad13ee1558de914be37ba155cdef0556343412d8bab1bce0ab46bd8075237a02e40128df30ef215dc6f6841d26fe1fc43f487ed10a220245d98275010e460422981471f2a37c46fa85fb09f52ece1558d0d085637bc5d58de7055634348de8df304b6009405c87791bda107450e8df51e9a443a5d5c2ab1a1a02e47b484531be229b40a3828b049e009c21580a3208a01c42b7820b02020c3c62247a7a5ba478c23c9299046208e44028f3501221c6e1db80e70f4d0aae15582ad1af50116238804489f7117427d9238855737bc211802d23c637bc1558df3058e3014603871b0ade15dc6f38b5584a23fea38dc45f005a108c20092630fd21fcc3f68f350ea22024048924724f20edc073821b069e1e9a155c71b0556379a38dcdef055a35ec0168b5524be0a4c38d4b559bde115421187550fd64214200471b96aa0a3c22a8def2696076c329913b0ade1c6c1898dea96ab37bc21182ad1af6117c1558de716464792155c5eb051e11547b990811eee0aac17291750c392c6e42d8dee961747447fd4b0989ca484228ac0290109142e28a850a94e70f0484948858d0211fc41c411181d2044207fc0ff1109299e3678fa90c39210622e8c66900702c47b4471b88463d6a33ac25b0ef1044e008813e80d701ac020803f1fc101ae035806d0496044a184c30910820cba338c41f255519962b790ee86171774235880286130c240608309065e0c2c62b828116110c2e4e9832e86130c2419789d31eb20a046348b0919590c2619782ad00be17dc38d832f0cea19c4332830b061202ec4e982810b1609ac58882930e02299c2118be708462eb2533c12b06120c1c5d58bbb0aee2d5238dc32f06160c24140871a944710740764841a0be3312415c70b105510b600791c4865f31e406885f7065e02745f4432f811a0cbc55d8c46865f31c45008c83065e07ac3388665060e31e402f90b5016e31fc3808b1b0dda287a197c30b06122ecc63c80d10bee0cbc04e84231ec62fa43f4802d17d50cbe63c80d117660cbc13a920d19110cbe08f842c83a307e4585412b83a20cbc095827510821952216c09d14e50cbe216812a83a3417c0e88651198a274c09582751446017c05d8b1108460cbc13e8c6918da4b1462f432f865a0cac190832f195a15a49628ca0944733144e9812b18ae09f406041d1825609d4185830903a22f1438dd2ed1ea9074666289d302561c6c13e81d117551c6e5f6805e82571c6c156812a8c0711bc02492830b6a1062095c71b05021c6c09580b9004a0c2c18492ed010d04ae511812b0e360c2c184865313a62fcc5e28cc518ae11ac01685dd0aee180c4248f35050241541354a2382561c6c33a86651446274c8fb89d301a21774533857718962eac6368ce70846214466c4a6781a217dc33286710df60c1c85b842317562eec5ef86e706262d5a511c05f218e1c6a095c12b0e36332c02f80bb195a03442fb86710cca0c241838cf50df61b9c5078a1f14460bac1bc8a6699331c844ba4c2b843a0c5257bc29d08d6441238dcaf7185631e40958ccb0e3608b45f9829d08d644140168039178a2be67dd8cb295ef280409e4af588464b7238dc12b15ee1c6a55ec45d10921ffc79a829d10fe2b5404a853523dd1c6e57c8af506121c6c5e2823718ae2aec840809c8e7f0f6416a471b82562be455e8bf3027a1cfc62b832b0ce21c6c6658cd306560c8418383eb018231de1ec83130e162d2a55ec12b065a0cac04682c5157a1952615c12b15ed2be60958c7915ef03442fb865495eb04ac32a85f701a2334c63c832b06420c24183811f07d6030430983d915ea2bdc1c28af895130f641ef8c2a946f22d4425c7291161210651b8a7282571944326812b198a2a2451b830b06122aec8098293109605ec5d98c4718e2108c3738840909731dc2118bdf17562eec2bb884a98ef297c5f3d25d23c62f9a5f5cf3517d52a2651b812b178a334c3288c7917e62a240168c7701261d6c3d882d507b2030263bc46917e5300e40290aa97d7408c92f484b8dce0f64425860882571934328813d025529de20e8a76825747f4662812b02f62fa463b8c7908be017c85a8c7f0dca154423d8807100a3f5c79a86051e7a176c1498e02825747f466286710cca0c84185830920260a4c8a886fb02562fac6598cd317e6030479e83d919312fae184830700be42d405b8beb180615a46748a670dda324e50f83791445300e94b8c932632327a5f5cc0317d64a5e1ec8a66a50b0f3407e8f2d0cde12c293fc423005a117c23c91e325324b74402821b069e3cd45ba80910f36493e1db80e71f1d48f62119298a46700b4931487190e21ada75fcebf1c9948c61fb843d0a42) (ReplayFast.packedGroup 6 0x28f27e3c1cf24e13eee2048d5e9f5f015418a4c2b83f201546154f9581b6035c45e48d391a6235c0fc88e29eb7035447443158d1a07e418a4f49803a404a31bc1c91e9101f67ba8f9125ca1b4431c863700fa40b27acc35507d5380e7e88fae9107117c441847a9bef0eac10d834922fd37d62f2864d0c8137ce2aa904c992b08ac64a4df18a8e4532097c6b1025d37be2a891fb13b937b62f2845108e2492482390a71ca537ae4488e529bd313bc3658522971f2e3c5c8872f16dd379e32691de9a1b17743df4c998d621abc2084c3b88b6481a5f2c64f23bd2f8e193832303292ae67ef837c912313b4222921a84330864225843d0042005444882811572021a448c3ef04310e261dd83bd20250cfe2b7926e8433365410c8de908021fb440483f52496364a10cc2191b1a0e242bb8d99067e194c6ce8d8f07b2364219fc2191b1a15dc6cc856f0712112c21e861b1b2236741ec828f1b1d08661428be507ea364c6f38015087a021c2c28d99043233e405c8d8f17c624842de892884330fdc00a843d0b0a161c6cc808b028e15bc0f583f51b26008401984010fde1fcc3b2875100b608b4105830f0432124425080e1269e031401a421987ea364c019856f08021fcc3a8805902021fb440487e90fea08642e08d9508b242549048543067d08661fa8d930066016c490889112ee2f8c161849b043233749b4898497cb0a145f2843d004200540438c3b041d2f960108015051643425f1c27b1b210e261fa8d931bce36444b1896f071216f44b54389871236645f18577050a36325f1c3891b32112c21e8015123e09ec13e8d8f1b1a021c81e82e512dd0e262258449087a008400a844317ca2f8c64c891f1a1a363c6c8838904ee36342c082710c1e182c3668d7b9f26084a686c3891932112c21e83f900420fdc5f28be30ca6186c2c190c50cf132661c4861312dd0e266c88d9d0712343437382891b310e266c88d9d1af6363c1ec83ef1a1a1ba46cb891f073a0e641c488d91282254c0b193691e5232644b84d7b9b3a364468686e71b32112c21e828321f534366c88d0d050235ea6f4c3f51b26379e20e8d949af7112c21e8015125a35ec6cc827d1b1a021c81e82e5139135ee225843d21f534366ce8d911b1e0fbc1ec897299eb1fbc7b287f110a2056c37685070866180215bc4e10dca45ba0f3c1e7056e4d2a674cc8f209109be14485eb08e20afc9a5826f00320084055867318952fae14484550bd6187c01481e517d63fea3d9c2370f65336606284e5093227943f487ef1e661d947b2921c9997187430d86db0ade4ac2656c4530115328611086291f79327e1df8194993b12647264c8984360b3411e4c1587b209dc16a4bd38e16432431884330b1a14e42518bd28a031fbc3f68f6510124d7428045038932140c40e88210f7e1fb42ed910121dd2f3681887c322ca14121b2c28f1fc905e65e68e9101820d9405880b90176368469a81791c710d960608bcd1d220d9469a82ad004a368460a8e391912107433a8e8c9913117c64e4c15982a0d960608423179a3a441b289e498ab31544f24bcd979a430471c4bcd855a36840608bcd017234d41408c9e979b0ab46d090c11c722f346fd92d502c6475c69a8011021232225e6d0c11c72114c5e68f551a692f361568bcd1b41327e0848bcd1bf6058c9a7801101823226381816914f12f3694a8fc690d31b944348bcc8147093c0519045049a01c2641c25b18ff0a047ca4c79808610a40374c7184f20c32636c279046e438a634c5430a81319e22f84232499122624484f698bf421c30e4c4b8bd611542274c478d820dba603d10d24d12ffe13a80fb04ee3904163809d17fe00a460389e5080239cc2b784531ff6021c61dc257017d301e07d82771c8239b4163809d1b32117c5ff924c980b44449344bff9cda106c014841d17fe399412b80431ff6406c03785871fb92ffe69684231cd92fb611b8af495332a648724beb84260d5c155c69b063100d61558de9006a2fac6f382771bd52c8e211802d16461d5c92f4beb855637a401a827517ce37cc13d8dea97d3027405f4be78bd642047bb84550b0a0f0c8ba861e90e711a414e870b0c61122e24581908b5321cc923404d809a16a420a4bbb85262c86144934a96370a147b0403585562c6c6bd809d006a379c5908ded17ce34342c290711bdd2c6e01a8de7164237b45dd8f35100a2f9c6868b21163637b25f3c0351bce2c846f68def25d611646bd84fb17770aac6f48f3d111a0a4c8218df496432c8401a8de717764bac6bd4bbb9bde2c8401a8de7177623546f94bbb964200d46f391fd1bea0aac6f48257157a4e1c86b4b219642109468682ab1bde00d46f3809d084602fc1428a08964337bc1558d0d006a379c2c282911ee602fc2118425006a379c5908bff0b6e3fea01ac0351bdd0c468df9246806b0c446f980351bea0aac6f48bbb1bda42bc8fe82931a1a108c5f38d7b005a490c3a9925e97cf00d46fa8311187637ca5ddc2ab1bd22f9c6bd8bbb26b234325f3c41d062237cc22a80351bea2f7e5d58bb3880215bc14490de975710747af4035855637a45d98d7b08d60a7401a8ded007237bc92f84fb9b7e4d1a01acdef080e2ecc6bd82ab1bd213ec1178235055637a414e846b180a301c5d5847b101a20143d8885d1e6a0b5492f9171075a))) (q (ReplayFast.packedGroup 6 0xf5c48f82771d5223540cf8cd7088610f42b4817b062239c41eb83ef123e09dc7548cd30b020fd474386b512c508668c98964833f0ac40bd80150e2a45a4058828f237a0fd47438219033e3744685803320ee1d020cfc2b102f61c548de828f002a45a4058821907ea3a1c22f891b1aca1d043f487f30fda3cd43a8880920c607c40cf927a92370ac40bd8715237a0a3c00a9169016208641fa8e870f891d06158817b0e2a46f414783f51d0e112c21e891a84330fd47438311089610f410c874112373d2c200474186220fd47af8e688e2b0ac40bd843d0e2a30e40a38f6901722b9c3a083f51d0e24a40f6891a92530ac40bd843d0e2a3da405c828b18722b9c3a08021002a0fd40b189291ba2342c019810921a6498a494c3f51d0e008400a89291aca347c54e87550fd64352494c021002a434c084923292370fd47438f0b0f8a377a38ac92907ea0ac40bd8bbb01723a1c48d856915ce112c010826d05260b941708b231b5a1c546a04b2384fa35dc5918de292530ac40bd8bbb1236112c010826d05ca24a248dc2b1050205ea1bcc379123e0e044a0437986f60de448d4c29985224741cc896098530e041c2892c97770ac466c4ae7887a005400d84430162029c0438f6905b6098445188a10ad20dfc1bc88b321d2227a3a0c2b102f60c443a082ad1b391d0618883f51cd200e43a082b102f6112c0108281155f09b4305c29323c50ac618883f5058e0ac43058e690e822abc32a809d1cf6086401c8a5f23c64c247224aaf8622182c1fa8e6908b200849a388051e6a2abc6ce8ae710a634c2573c31107ea182c7348459268e20243a5874100663d4402d8e45045a42da557c0391776497a3d9c15511b11ad62de8bea8c170b1c18883f50c161ad4786856907de0f5c13d88a3155e247c03c88d88d6b0b1c158860b0caa188c20e8569058e0c441eb83ef12c616f42e585b50b8e25ac483896d12e230a43fd460b802a459c3d9860b05620c4416383ef0ad20f5c4518079123e09dc66a88a300f21b6c22c831100be112c010801507ea059c35a827106ea2b9c9168eae8f67182c1588311058e0fbc2b483d71146112c01087b300f2058c8438cd5883a258c225843d197f16f430f47b3802a459a305c311058e0ac41f7856907ae228c02f8449087a110c1fa8cbf0f66182c66a8aaf11b13356225843d07ea01e448f861f04ee161475047b387ea32fc18882c707de15a41eb88a30562017c225843d1e16154c0ac88d900f2247c13b8ea1210640f414987b30d9a0dd430f8e2723e64cbc1378dd08f67112c21e8021002a0fdc9668ae70db64d8a35ac6b5197d0ac63d982b08d6b063467542b1862233546ce83f51cd2116415888af268e02b44048d310e963d4435a8e4499ab0c441fa8e6908b21d042258443268e201479a8f2b111a39f2158c2c70622112c1fa8cd50f6639a473d809d043200e452f91e30562391266ac7b30e81220e2a988828f670b1c188856907de0f5c4b7474186220fd420e8e688d6b112c21e8585238d0c4635a80af07ea1d041888dd11f9e05ec6ec80b71a16116496d926f045a08dc2b78ffb1b591d0605b8e8686231d0401c8cd50d6a02dc188844b0f663dec6a047b38e820c443d98fcf02f643ee96e90f1846608ec63384010072117c42d8767182e478c40286a70ff60a6479a884721e2418a3a0ccd506220fd43a08ea121a3319c20090af8ade4c0496e4cd586223f3c0bd8cd517da1d0266acfcf02f61ad41888a5f016e335497b8d7699ab335435a80b706221ecc7e7817b17da35e266ac44b087a110c3268f2b0fd22eca188c7b31f9e05ec35a844b08860fd47828f1b016e35b466a8ea9193608dc78c864d0621335635a80b71ada0fd4782844b19a21d543ab87eb0e96100414b924699a30ac479e47b380ea3f3c0bd843d07ea11ac85787b321fe1d543ab8f350eba1fac3a5880524f233547828cd11d52466492b8f14a16f008400a8585225942be2358fcf02f61ad43a0888d1e6a20149a380b71ad942ae927879b0479427e00581fca0e303644634fd1800a03640fe4fcf81761ad266cc17b087a00548d346b5832e10f400a801b07ea1ad480680851e2a3f44717856920be3a1c447c11b085648ba35acfcf0d6a10f400a900d010a057c2b4909f20e11d0621e83f51aca42d46358f0b1c4e417c2b446b59f9e10f400a83f50d6a40340428f0b028e057c66c8e268d6b3f3c452888f08b200cc457926f10b64b6c60b92070b8e201440786a70aba1a2c45887f50e821ad4904886d10de20f444282290ff53f3e1fa8fcf1d0d427e21588a49f9f005400d8fce99b333642b450719a3e35cc82fc14f19b1415646c8953071625ca7e6c3271f9941363319128a0931544826446188c200e40ba8091208b45dc82c502d88464a82811c88d1b7e49e280dcbcd100d078e192831903c52cae270854725512c965958b2f0e4e2c927e8c15f1ce135ee363909e83c314640f04b8386ba0bc44304b7d86aa2dee17191508e031b34380493b927a1cbc49d40cb807e032a573c3f712e64b346bd4ac78d021ada53fc0e7075a3e3a51ec34f24ed0b761de82dd07e106d60da8fd107dd06d60da8a7f147a06e457381cf1706070c563852b01ae2df425b8b7a836b13445c184bf036a2df42958ae6972f14645cb4fe18a2e3e8a7e8cb8705ea) (q (ReplayFast.packedGroup 6 0x25e44aa86330d0e11fc18083e186362602152ccd90c660f841fd8937122226d4463899d054a256a1f0c93312162644461898b12ae0a9616686a700aa03a415243ab899a1724957898286db26244de83fb13310d060cf873107ea434c94a8935250a266c2e4819f252a243c1a4821b059a16cc2dd85c71352269c4be92dd0812132c95f88c5108e1e843f240ab810a029c0cf873101564a5449a88f70b92243c166819f252a434c1fc83f70b66171c4d4897d0d4e4b742658693118a3e14073805512b20a961808df68157021405382a50b92021405384c3054a02ac2dd84cd0b660d044c7893711f225fc48889b509760b2c1a4821b133a03ac23f84090956134440b88c70f3e1f921a0c6850bfe0d041fd836c86832424498834113010db6499890b13220d061658349043607dc2ae879c854b029c0cf83f907ee1ad449c88fb098612ec1d58993133e1aa415289b70b861a4448984d11f0a0d2410d82cd119225740ce830106fe29fc3ef42a587f6085e2668982815702140538021002a006c00f84cd0156236c2dd910b07f6130c46e40ab810a029c266801b088602ac10b83410b920a921a0c92100f22292152c4c3054a229c1fd85bb11550a9626682a505da16ec261892707f6248a152c01500364bb405f42a391f20fec4794217838a22740e28897010a029c26681c1038a065c452889301ce172444c805504360b343b640f1930216dc48440a7833e1cbc1e788e90f663dec053895f0da642fc90d844b00424cea053c0a7033e0f3c397844b00420d9c360837f01e20d241a08ae7129a479c13840f1833e0a941e78f7b01e24ccc152830111fa0eb41e783f907ea24bc458807912560b2c1b687cd0f9e1f2c3d487e107c20a8c10b82210b562702151c78b02de0a8a152c8fd075a3dec1e787b30c4618cc31c89c1125e0884458807912560b2c1b687a505490a9e0d886330c722704110892e8363085c0cf83f907ea16ac4e08221218903c60cf87b307f20fd435389c10c6616ac198871e814f067c7bd8ceb079e1ecc39783f5079a06c47b78f91250a47ac311863912be26844e08b8d125e2ccc18086c106fe0884648819f079e1ecc6758f7b079a47ac4e08221036e03c409181951fa6023405387cf25361ea457382cd054d3246465834b01d21e2c3e68f82836f0f340db8c90a5ef0f3479652ed89a201ba96ec19f252a26342dd92cb87f6269a957c5c30b9233664db83fb132502169579369033e1cbc1e78ceb010a4b144ca80d719b23f7434f89b907f6133c49452c587ee4ac635084a0810b051c0cf8ceb1ef648c41e787b3089210f41fc801507ee148c3508f8512be156426288cb034200d4092808511fa2c040c7864d24a94abe0a3819f0e624ac49578f9509a2251c06d898ca5631cbc1e78ceb129a035406d8cd9098a26527cacf95128a035446152af8986469a955d0d312ea25cc3918968a55348b44b752a397763cde1958f36a52f036c4cb529593921cc44d650978d362eea4d7c9af212d498e26288bea463112400f92309ef73dec397872913a149760e588a2a49b1ab4363812b208d48c67c88142a45f26b439989c6935f48bc4d98729135d48be399872b139d48b64e5872b1359487606c84d1119141c6838898ea43724ac03c88b083eb0fe40fa81f7129e26ec34f858a814f006c22180a5014e18e4580521185da22ca906c693094147ce06c88cca3df16ec4e451e587f2162c2e19322a3a3271c4e58721139146fe39389c6a34f11243499230a33307ec0c950a9804242a2895c43d002a44aa8c9c8b50d8e3e628c0c43d002a073c0e38084a2ff0bac225802105c609b28b7d1d904d945968b2916f13661c844d8516f8e4e1cb44e85165939a273c39189aea2a7227c44980d5112944b64a588c901aa239a895c08b0386021a894c6990941443e4a588c901b2264a793c7b307970f2c31c871e8c6b0fe41fa86351e4d435689581f503ee25222e0c96321aa17043d95101a1aa1ecc2e08982a1ab16f42dd89288b0316044c350d3a1a6274439589b0a1a71cc439289b2a18b4ccc4974ceb99d6273439989b09f13005400d8f88a16f19347d4509d804200542c28210a0ef13044c9503d8c2a160c22583f900420fdc7e7cf8504e13dee4e7872513993dbe0cf872f0e4a2c044e74f4b833e25cc4b88721160225d2757c91306ba25ba675c72f0e6226ba66cc8cb0e5e22fa66ac44b004245441f583bb04e5304e1928f6e97771ab43639046927726144c38721131124be49d892e95cf2b9c48b4b2385ca0f9a4e0c9c113852b9e483872f122927064e0872f12d924a64b189850e5e261a48fc9cb138e1ca44b7491b889611241b08c1307d91ece4e489c70e5e25ba3a0c9ad13921cb44e347158896008414182708d6b272c39289c88b030154466431186ba0b72158c021002a006c00f9324844b08942d5419f8622067c73885810d6a05ec15880790ad20fbc1eb87b285631ad40bd819f05623c641888e710ad20fbc1eb827b123d1ad60cf82b10b0249546ec8f1907ea3c142258021002a02e4743828104da0a4c16f8f3d0eaa1fac7b184010fce3aa22c0c43d002a021c140819f062239c40bd83ef2776228a158c2b10ca6067c158828f19a6335c225843d07f20084221861b0c3a1a5c84e90c50df90ac6144817b033e0c44738856907de) (ReplayFast.packedGroup 6 0x6f60cf834106860d240e0872d036206f4158434985ea073c3a043438682067c04287b3068619447a54343810a07040cf872d12d20d0c0d880851f2225d21a0c1b1010a0d044ba8f91033e07043968085068225a41a481bb11450d260428341033e070439689690687065c0ae82a7838a228a0aec08511e2254c360819f0e5a25a446c905506de04943e687d10efe057427f896524c60ecc18081b1010a25d40cf87b3054e2a7a1a0c19f03821cb40d884490042005400d801f038e051c0de91650e824c941e0807d037218dc49288f7027e23141ce8f2912b20c041d98c470f9a2a7c97291eb0c7226a41108934837b067c39681c7028e112400f81bd039e073409f8897116a224c1a08f2911410d061e088af06021b041c583b306de1f3454f92e523d618e445682211139071e1a081c7039e22521a0c021002a006c00f88df03864c9218ac3bb1eb107060d8808512e2273c1e081c106aa0fac0428971033e0c541a48740838302144b881c107520c54474894d010a25c40cf8741039a0d020e0c08512e225341a181c111950ea60e188b0868702144b881b1139e0f0483e41c19162070c7ad41b1810a067c38281b122ca47440e0872112e20d0c1a4c1cf11610d0e0cf8721062a0fba1a0c0d511950c5617a88b085bb0d541dd83ec8383067c0d8870522ca02144b982dd132e070426788cd062a071c19ac0d711d50c560cf81b10e0a47448b2808512e60cd418a8fca866b067c0d8870522ca0b74224843d05ff148c2ad41c185ba265c042897303820d540cf81b10e0a4744095916512760fec4dd869f05fe47c418f81cd07d90c7e475899701ae233216ec1b1010a25cc0cf870523a20b7418ac2f511650b76382819f03624744095808512e6070435082ff22ca0d5416e83f085ff112c224833507761b6216ec1cf116507060d889cd010a25cc0cf870523a245944a7834703820d7417885b7138616fc4dd927710da20f4650893d077a0b7488a81c7119a035447541c1922e07044cb81b1129e02144b9819f0e0a47448b282ff0982245c4dd89cd068e45942ea92770c6a21d449e879f1e9e24b47e388b285ff07044cb81b1139a253c341834705fe067c38291d122ca16b42de89c31276087435284c509661adc46689a310da03a4204883d1f1e1c342cc41c1836227344a78683068e02144b9819f0e0a47448b2831513861adc436883d063e245c10e83410b7a24ec0e0841f0b0222cc2cc835f039a4764314893c8683175426791f2863f067c0d8870523a216fc2e589bb07f624ea18ac1b1033e1c148e885ad13760fec2da8986838306c44e68683043a067c38291651f3e0b1c042897301b6036447588cd03820fba0d8d369033e06c418a84c3132648744a5431593921c8c4d641b18b8e16ec0d889bb130e0fec4cb8315096e26c429489a2836316ec0cf87230362269c9b484d10b76252426190708363171c0cf87230d4a005400d83f50362090418a898d099612dc46285c9133616cc487806f01d226a402a834f081208749608bbf108e1c3c3e34315a6d213442618945062a07e418f4315898612ec4c585bb062a0c7e2e4890a862b230c010801500360fd41168055042201bc69b84090b662642120c97d098625da0d8c1b106c20fec2d985c9130224249b4894303f20d0c10e819f0e460fec4be82410f42036411e88c1058e3aea120c84719422dec49841b18e0a02140cf92ab098625bc4b285bb099a25ac0d1c3fb12c502160cf83cf010a1c1439292ab1ef61ad426684c30b7602ae4c3899707f626ea042c08513a2067c05583cf139a0d340d189bb0cfe06c41298216836302144e8819f015633ac1e789cd069a068c4dd81b1125212e44d1867f0d462c041e388ff12c20eb418080eb0f7a067c3d982a50b962b9a0d8c9cd033e0fec4cb927710da21dc41e8217160223fc1e38961036212cc4d141b18d4603ac0d892c2842f1ecc31186390c6624bc4e082211f79068e0d1819f079e02ac0428f2713a1068e0cf83cf015602144e887b30b5a27044e6834d0346085c57382a5125224bc166831f125a0d0412083490c460c521a4c7a110ee1e6c41e85950cb21ada1a0c3f50846107c45982ed1d850c7e166834d07ea0c7c1208c890846107c0f581f50ca63b0a18fc34d0f361e843e488770d6e0fe41fb86570cf63cbc7c28960862b18449088654854b1ecc10e821b138218d44974217833e16fc3d941a38156067c1e785bd0f6502ae04291ef010a067c4dd80ab03464a52055c085137602ac4d881a3899a261c1fd84c3132d02ae04289d10b66270c4dd83f907ee17242e38917130e0fec4cb84cb0d2623347c281a312c2087435383a90602132c466834b00aa12dc4d180e90ed60442053c693225d02160cf83f907ea1cc404280a70156085c86992950c7a42fc2dd89a90cc21b4c4d385c912b2243c1bf8349043a171c4be92dd0996231402a8315225e251a10bc0ab010a029c26182a5042e13341e5836c842f0a9466c8216854b067c1e783f907ee170c34885af09a216ec35a8993122623244df84bb1f0a0d24353821d133e257423f80e906020ea418f88190956102488040ab810a029c0cf80ab0682130c1d582a50d6a13342dd836c854b112c22184bb1f222c0497b86bd09a2133415285af0b761912152c623054a260c484897712fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73445380e506930fdc288912885ff073445342e7839a0394453823f8d3208fa171c699177508fe1fb8519094107361e580e5039a0b9c457862301ca1b1c35683f907ee04ac3198679115a1a5c347869b115622c444f87fb108647d20e6c8b5115e12441f288a9079603941fc84b311620d4417186970c1e162c2de85ad03d6229445682ff043a21b443a883d0f3e08fc20f80550b32224c314835f039a473444e42e389220f9445488ab03220b8c44e8349194216d4456434985c6227424884b311620f2c4558847107a1e844368f4f0692226c44982eb1d750b8e17183bd16fa0dbc44f80d9112512ce2dd84cd03210f960cf8727116222bc2dd85c703210f2e2488899115e16fc2e58190877f0efc29788ee877f14a41d8890c8767107c1d943bb813a36e21d9c41d1a8d08961fc83f504490ec61fb83f501fa12c2111c223191e0b121d5c5771d8d021604280a712e506c605381b113a107d60f581f487531a448f2438b850a2f9a1b7c35f22290d4e1ca8b3a86930d4c563434786c2218217fc681236d089e113856a809b11b402642e787823de2053c6db014d0b76009915c85b708ec6e142b59fc632a2153c5dd1aad08a67f1856683db055c0f6421788ba44fa0dec467045106de0a48eb2824b09e43cc40f782b24ea2072c8b3014f029c0cf80e501ee1d0410b82f50042005400d801f11621cb499240f781ee029c0de81b1024a06dc07b80e5014e06f41f78b83058e0bac17a82e31162226444e889b0b7a19f46a181f7115504961f782f5116903de0db80a7037a06c400d89cb078212e415386a3133e085c16382db12960b748f8895d11ce48c418084cf11920d4c074812511f62c0431180f7011a400415a82ef1272244c10d90e6824b0664092803485b706dc16d84cf11910b6e0db80d920ed0ac6225802105d10a9e07289c6836f085c07282a7014e10f400a81b7122a0bbc1738086836f03940db82a70362272c053844b004208b415882db05d30ba413642db81ca22c2158c3f907ea19da153c0a7036206dc4e583c1037a021433e8983042e0b1c1f683f907ea0d7c75788c92402086c10e89390c7a26fa0dbc1b7042f029c0de83ee836f45fc05341b5a1aa244448281fb1205064645588a507f6229a0aed2cb131903960538361037a06c4072815d1395039605381bd036203940c881b7036a134c26388cf01b226620dbc36110c20bd42e388a48323029c1b081910b8e16ec09586ab014e06f40d8844b08920db44a8869305ba1b620c8c0a7037a05761e083ec81cb029c0de812b0d5606c4072841b0b7619843498f7506d9039648d9046814f06c404283f907ee25d4053894101ca25bc2dd85b3075225ac4b688bf068a05741fd89650d263e142e48953120e0e1410e8fae82bb0214072815d089210f44b184c70a360b6a0aec0e5010a029c4a080850986259426880d9117d039604280a71282067c4b8872d12d205744b384bd096603920aec19f010a06c44ba80a712821a243d98971068e1cb44b48f9112a60e14360819102ba3d2c0db8639024624bc1d888711fa505760c8808512e2067c05389410d121ecc1a3872d12d2057449488f1098a25941fd896b0b5a2704204885510261ada0c8c19f010a06f4053894112e21cb44b4815d117e455c4b281910ab5068e0be80348323250428980d511b1057626784c101cb22fc06c8964814f02141fb83f9036225d410b8f8512a60c040de80a712e219f40cf872d12d2068c82a86ad060e411c35e92310d461ecc0ae88f11e960f340db818f0c4618e43198191117e023449789c101ca0d4c1d882210f8e156c7b6888109f20b1c37982a58bee02720aec3f707f206c40428975042e3e140de80a712e219f40cf872d12d2068c46c8449087a05a40ae8199117e131417f4217810a029c4b8867d033e1cb44b481a311b21a8434f896512d60fec49484cf0691068e042819f036225d41528965034624a415386610d3e25ac0428971033e1ecc0d889750b962b9c1a886b710da20f410b8718854f25c449484b912ce1a8c3d983070d5a0fe41fb90471f0a1af44a983010b82172c2da896b15ce27042ae8351110a4c3a0d1c085054a068c4b242a587ee144c95841a3810a25c40cf87b3060e06c44ba86ad07f20fdc1fd896b0d3e16fc8238f8515ce254c8db88750f3e068c7ee88be8347067c3d985bf15ce0a94042897106a21a8c02a87b9047e23c40f58f4b0c9a32c2053c08512de16ec2e380a7034625aa0dec1b1010a112421e83f5037a0ac44ba82a712d225bc2d9896d075222fc1b788d903a6148427e928512ce17242e38f89120e258c02a8fba86df021415881bd12de16ec4b5836f014e0e2a0d1c1a312c90dbe04281bd056225041b782da875316ec4b584cb12ca0fec269896285b725bc2dd896b05b60e2e4b283fb0b8e258a1b7c085056206f4153896f0b7625ac34281b112ea16cc4b68449087a146c0b084cb098e3ca445f85c912c6254c1a28907070a30aa153c08505620a9c1588085037a130c92e88d912ca0d2606b88be856346041584343868622f446b80d712890d0e7ca88dd01b222da158c1b107ee0fd4158833307820efc4d9890109620d0629589a485630ac40de836107d50b6e1fb920c856306c48bf89cb07ca1c7c22590a905b62bc40d8917f1f22272a0e0c4231abd) (ReplayFast.packedGroup 6 0x3a3472a8e150292234a170c06504521a3c0c886ab01e20fe4010801507ee0fd4199867905c20c4436685c90c1e184c108837d036a030420e8e8c866717dc0cf8449061209040688c3526b6303c1ef88d902960302188c19f00ca08a4347819117760b84178d2a909a2130c7ca88e685c31aac34783f907ee19e4366871507dd08a603281b11e760212112c72b06d906469b4806580ca03940cf8225123e0d240e7819105de0fba0c8c065044a06440cf834901ca247c0e7844b08860fd41f782e122fa484c114424186420cac1204225832201940d8869708960bc47cc86cd21050646032822503220962112c06501ca112c2218333039e0d2c2ec82250622191a199c06501ca0ccc0e4835d81ca067c94383488667136c032819f06660d261e589ca866703941fb83f505ea12c4193833307d509664d7819e832306441a4825886830d744d9834112010d761ae88f70a5223d21aec52f0a6e266a1a8c9bd133a14dc47c42ff87f6262a12cc06503610646078831500ca0db40c880e504b2086417a819f0e4e07340ae42598e52067a112c5d9044a173a032c35d04b2019417f85d901ca02141a883c105de0fa21c1c76f19c50d7603282ff05950d46042835d0bb10d361a6841f083a35a21a6cd6108463c0218accd901e10c1e1fc83f7060d0bfe12c806501e23cdc1718cd884b3096479b837a85e718f413642df85be09b2165c741033d096605380651391094e072807d014e24b46148fa51f2e245a032c065014e039417a83c10c6e094c4668259129e03547e488ea84b3039403e82f50896008418a827084a70394032807d0337112c01083e304d9019609580f101ca0bfc04283e317760b8c1bd8f390cf61a6c151819104320d341d6838300ca25144c7893305e623740cd825912460bb430986550c4618cc4c8822104a63ef212cc2cb199e0962179cfe12332248a032c0f107061a6c07283fb0a22064c06c81eb09fe072c06d83511fc206d4179806487071a6c1de83fb128a0e341c7838312450ef6288838d071e249c1c1cfe106a10dbe5478f71276d0d4646e83fb11c50bfe09582ff06f6021217fc2ff01e204ac4b583fb06a2259217fc12b01e20bfc1b7819f19d60dee34b8bba86df04ac4d383fb131a0d46171808485ff04ac0cf8ceb0e662eec34c869703210b3e095836e81e3260c09582cf01e20d4417f836f877a021217fc0f1059e258c4be82ff13090d464b1897d13121cac0cf42cf81e2039416782b106a20f0431b898302562eec34c868f09b90d4615882cf01e225f41fc83f71312260c095819f0e4e261435585c906c216ec34785b30cf21b347d3895512fe24240108015128608440fc89811312039401080150036007c7e49151218624c480283830c523a52158c2b101c90ba617082e885630b8415880e481e303c44c142cf814e261a120c309058e0fc2078c0f1121209044c2835101ca067c053898706de25fc33f86b710ea1e7c167837b0c2619542ea863313121ca47e3896286f72614484897f12423d3c49886350ba90b3e07282e505da24c45ba892084832424072812b0a860fe41fb86ab09a216ec25d8241014e23044bf89790d16261c1a780e90d5211fc3478bbb0cf2262435e86cd12aa0c041da834b12c60b3c17282ed1262248410d93c71e5d0b3e05389870d5604ac1fc83f70d1e19e4366895507c2184c49082cf06f60c321f0c0a7130e1aac09583f907ee1a3c33c86cd12aa0c0435e85bb12fe195431185b307c10d2e1a580e481e303c42e4898481e3039417980a7130e0dbc4bf80f1039a258a078c67f014e261c0cf822d01e20394179812b069a1ca435b898910da21bc1f18bbb107a1edc498869b0442250c7de82590c462484309865486df03940958697033e2eec4c4872912c60d2e17a81cd839e0fba0c8c34b1329039645781cd0966064445388af0256039434c8bbb06de28dc0cf44b3898612ca1a5c98507f626e20c8c4910696073428984d10a360642289c34b039a144c25d85670a3612441b7819f11560db41fd87291309159e07283f707ea1b1c38e451b86de067c42588af23260392289c34b092222bc0e684b309b113fe46083fb118d0d2e1b781cd099a133c27f834b069a232a27fc0e509fe144c34b88aa8a270dbc457819f0a261ca42de89b88a2722bc09580e5177616f44de45118d2e1a6c4a444ff8d160dbc45781cd01ca13fc06d80d9116e232c7f086b7117621bc3db825889ff15bc45781cd01ca008400a84ff129a232c34d80d711d23f84155831d06ae083a27fc36f033e1ca4288819f06de1ca427f4511915e04ac07288bd212e233a27fc1cd01ca035c45a8895113e1b1c28b8f92881310246ae4307860e1a6c33c44fd871a247217fc733033d07360e6819e85e30fe4307858a839b073417f88a305e222a21f2d22f12dd0bfe072868f05fe22a21dfc27b17fd0dbe0e688a285ff073445180e50e5622bc92688b485e31ccc45842eb92ce14a44ba42e7877e24620e6c0e5039a229c34c82e7002a008400d801f05d6144499282f106463352178c0e5039a229c34c82e7033e0fac1908361177622c439388b485d70fdc25042e7858e039418482ff0d322eec45a836f115e0bc417580e505fe067c00a82e700421c9c45884cb0c424cd48a9436f86de22a21e5d1bf13590ef63478bba86df)) (q (ReplayFast.packedGroup 6 0x2ae1778ce8814f00548498ca71e5902162108ef280fb010c2369018803709f463840158036005404240698a8a322a032c459212a275c206405588b2460c23b402184fa287200fc03925bd0056053801f003600544e684c70036047a00ac01b003e1244359806500aa172c2648917119a01a42de89bb147a21b443a883d10761e7c2da89c3043a157495f87fb08c64b1400d8917137619fc35980650836008400a894f042207e40c991590af6041c9038ea280d3007c24f86b3003601a4993894f00aa0fe41fb819f22ca3e1412940558d660154034c01f09861304032401f81ca0ac40e6801e80ab006c165401f803e006c02a82ca803f007c00d80e50896008417480a7132e0f0407283470c6e070c19a88cc80ab007c00d80e500fa0bd405380550b76171c0554055814e006c225843d00ca27342e585bd0c3e195431c8917132e24f449681f50d023bb200fc1b10037006c00f805501aa01a40cf40d581aa03940e182b107dd03c668d8d6f1a5a323468340d581e2035402a801f01ca10f400a819f02224aa2078c01b0b8e03c2088d271011503c606a8055003e067c1ae89ae81ab10f400a808b05121bfc02a8daf00aa007c00d80e5098e12d406a81b90681035602a801f04b101a695485c7135d015602a82ab033e015400d84cd00d21a6c00f843d06aa247c7f09035063901a602a801b002a3e9c00f8021033e133448f90e90b7a172c107405581ca015400d84cf09820d0a02ac1c50481007e06a8055003e1ab436383070036039421e801501e201a408882c7013a02fc04581bf172e443a088c01500aa1ab436383070042006c07885c504260394034801f087a057404e830d017e323c045815f225645d4088415d81ca112c01082de82230de44a984fd127d03c602a86ad0d8e0c1c00f932301e2035422583f900420fd46bd82f30ba103c61fc81d881ab01540cd40b385ea3f2202ac44b004203541f180b300a9035600f8d7b003e006c07280d500d21b1c072844b07f200841fa86fb0d2e174431e807900a9035614086c701ca01e47ba801b01ca007c5f4819f0d5a1b1c18383e511ce13040e58f9480ab48c484c401f887a007c163865306120dec89d401f8036007c2e585cd00aa035426780f081ab1ab43638307221d015600d801f0b96112c21e85c50c36039403482e306420cb4148825e803f006c02a842b003613242fb82e301a21ab43638307213a007c18480e5178a40f411b81b5120a22e403c80d511a5015600d805509a6133c85b80f181ca067c1f283c10c6d015622583f900420fdc02a85830c2a3f3a02ac0550d5a1b1c18381b501663e5446940b380f2039202ac6ad0d8e0c1c84e85f70e0a006c20d86db01ca112c21e83f90886007c892819f00aa3a8c74180c10932056c1ec88dd1f92259202ac3f500aa3a4474d8e8507b2116423c880d1022152c39b4055893227942a88500803f034462b401b839e019400f80f101ca006c26884c3037612ec02a85bb05460db41a8853705fd01560d7806511ce130c9b48f948037019434786ab03c2411c36683f501e2006c0d78e87003e039402a92a9245a07240dc8341096e3e9c7ca80e511a2071c29788ec80ab03c41fa8e87035e007c03280e50b9216ec2d9805503720d0425b82a306da14bc0ae405580aa074c25f834080ab065c07281b3076202cc462899b12b226a448789b300aa0d3c35480e902220c041da821d0ed502ce1fa854b05ce0bac39588cf134a271402a84088037019400a801b043201bc2e485c30166064403240b380ca005400d821900de172422584430b721904072801f017a02cc34786ab03c2411c366802107ee092c0cf92a91f5a12a210cc11b003d078600f806501e203941fa8309070602cc08d82c702560cb4195844b002a006c221806f0b72190453241cf835e019408f868f003e1aac07883f50d8e2eec1838383023604ac89641af80ca047c347801f01e2039400a801b07ea070c0df81c5033e06bc2e185bb00de4aa41c18bba835f067c00f80e5038a06bc0df81c300ca047c34780f1002a006c1fa81cf00de0e0c5dd8341096e05741128218839f067c032868f0b924a8c954411f810a112400f80e5038610f40e78521039201941fb80a7023e1a5425080a7063d047e4758065129e469c94b401f80ca0394053801f036202141a382f51391007e00f806501ca112c01081e1023e0d848b7411f803e0784032868f089610f408f82290d8e0b3c30d822b0a321be2114c11f003e08fc1208228847f08fc00f411f803e078403285bb05c21a3c5dd811f1af50b860cf92a90483145c2ad41e1833e0194072927103c2090430a85bb0dfe35ec28b92a883c3067c26181e10a321b1c7d192a88483039493880650d1e067c078821904822eec1148fe10629090654483088457019435580f1010a0b3c18383a919b108a60cf80f101ca0db40ae872b19b24a1c10c401f833e007c0958309048230d41ef896e8323130c18a401f80ca08a43478bbb05c20644072844b07f2110c1fa801f06c20fbc8ec82f505de49c41f6864707520cc4657401f845201943478bbb033e0644178822905c2007c22480650d561a3c1fc83f70cf21b340a1819101e203942258021002a006c2e485bb06222ae41768be90caa01bc1158273057a4672188c021002a08441fa80c1083a) (q (ReplayFast.packedGroup 6 0x51c71d84990626067c40388050ec23cd4070800315a90c0e20e939526e90a969ca82a51cc50bfe9ca80a11b26365c20e8c5485ef39940508d9308be395413d82f71c760bd62bb82f485ef02846c9845f1caa09ec12b8ffb0ade0bd66f78e6885e73f5c85c8ffa85e3478c9848e3885df02847318d971ce6107401c8a5f23c64c2471f42ed88b21074937406982fa01a2175c66709c50ba655e93b085cf366c73c8039083a297c92591e305c2201c14992f30f850b8e42086e90aa24ba2170d0231c850b7e1e48fc305890b3e65b827085870b3c6c8422b85860b3c13b822b1c850b3e1158e5c8587364413b8d8c854b365c73a822b89f62232050c2ad014104ce00a8afb08aa394c09990b281430a94050822b01390a96050805300be02b45d3809d00b2014c0568d27083a03b469540a1854a028415fc85302790286050939500a6349c6968f73057d028692a8053015a4e5469380a1057f17ac1448d2108aa348c697841d240e49bc2b7861f1a620afc37b86f50e3234941f7831d18ed0afe24c8d2a814302b45d3805f013700540148f77210207945f580a10136312c01186d7091a4b3214bc8210ec6038a115c2bf03df0b7459041c58bd6317a02cc0150bca1154729864d08e20714448859d1d6e16246fa405380b207bc115805283a31abc53e40b1a6be003c23880b10ca2011404384412491016614b81ef00b2014c0e882ad05863662165c14718090b0e21080eb88b203aa151c479047f201c40288090fd61d2c2008ebd07fd08e60a78c0483a30164329828f08a6014c22c842100be07446f382d10bca1a5c37a856f0afa37b411c84770496108420085a90fd208b411f8f2b0c7e0a8a125c54b1b3908e614782d10ade108491141d180b20a3c32981ef00a61164210824b03a203ae23c8075006611642108807100a20243f58f350fea066c3a58f3d1112387c904805b04420edc07586a704721f1c42382c30c4a14cc3df42c38ff610020e8c4211b3649e401981eb0842201c40491830fd61d2c1ad840100b607dc0e842b18a56482214bc053052e0162151cf7505ed0a5e210845910b6201c3f589e5052d073632981cc852f39cc937825988aa4212125c2ad00b108fe0198f350fea497c3898e1e8467305c110842125b64a641a790aa83df01640f782510466014a0f7c1ef00b2014c7208c1f18360b1c22c842110b6305c937920725b620344028809043a15d42b888110fea1d2c66e92092516391423f834f047a1e6c41e87450ff61c1c36e873484671084118c459036507d6014828f226209445e090570b0a083c9b481f483df01642fb82c703de014a10ccc05006907be22c842124de481c9258c1725b615743458809043a1d2c3ce834f251503a622a828f154a094470d85850bd2086202cc05901d2014c0f78e4f04571164210933e83df03a411f805281d3014c02c80e8839f390c73c86551cba0fbc13d83d9050a2c62074d35901d2188c11540e988b2108493792db0ade08b47fd823080b3092c02981cf04660164728803308b2108442d8c1725b649bc903880510121634116856f03de1d2c326817b2306174c2a584cd13560b0a02cc03308b2108442d8c1725b649bc903880d100a20242c8823903de124442e87f50e96482402c80e902f609649a4803500ee0b0a12cc7fd184e308c38582c300ea10dc21a90c91cbe0edc2a1853c84a713542e384d6849708cc9ac80528467073c02982331c6e00a4148934f006a090603b80c5047700cc22c842110b64b6c9378807045a15bc72b423380a6073c2108459182e17dc96d8233048208ec0148291269e0e2a11dcc170b1e108422c885b100a1fd4904803310121d2c02c80e925b608ec119880d10ba1a9c60d926f240e12943458c530af6391441b90c905363e3a120c5f7045349bc4ff9206839f073c1148052847f38dc22c8421036b06d496d4229842208a2118c421013a43c46c6422b88424b6c42d822d100e20143f58f35189a390c04e888d1b1908a622c84211ce639345ce92db24de0a5c71f42258aa205ea0e7c053039e08441124227a73600d2112d3591c99073e0298211039d08667c9820c84231164210937483eb089c2e841cf836238fa0e2c0150bca11c42288deb224d06fe016845f0f4d014e0e28e65039e188c02982c7037e38ec6188c2d084615dc7b187e91e6a0ab46c9845f005a16a49198091012608c411c871a838b073c02986511866017c22a85e5051e186c0e2856f1b26078622f81d9884649ba0e7c4231cce06fc71d81cf175a39920e7c05308aa194c0299395039b40bc9374053884606fc71d8e4900a630f473241cb8cc613da029c053037e38ec7248237038e398c0e58af51b25072e00a864d08aa17947248c3300be11c472988911d6e142c73483ef1caa0f642a58b6e838f0a2422a90df0ade40b2029ce491cce06fc71d9395046e49e4903880710121d843c8874b25c2017472a831304ee035c029419189ba064426d41bf884606c40df82510052071c9ca87e724dd071e0d886bf037d07160588044837f108c04e90d11b2506d611681b3a70e49ba0d8c58517d506be2a88e68833f2104734419b86060c1439d419395ca2b341668ada83231a74242415d86264fac88d411f8e4a1ca4528411187663b0c2118d44820f36fc07940e589e24dba06acc131f59) (ReplayFast.packedGroup 6 0x63422c8ead1d0a115416193471b4e20347b090610f6209d411692bb1d2107de029818d03ed0d2e13b83d702aa40fa0fbc1f7249620243a5880d0f62201c3ea841d06960d449a68d4907ae4c540aa835b86260a4c1cf83670512353a1a8c30d1ea235521a5cd3b02124a2a0fbd24b10121d2c20e845924de07dc9a68d3a83ef07dc96d8d5504ee35221a4c6bf1b35032e0a78034802b00540654343802a37a219fc0150a1503fe00a80fe8657005462540ef802a03ba17fc0151ca50bde00a914685eb005480e42a5802a1b2a126c015089d008e00a80228457152c73b4097a362025a0f9c24f004e103c0e68019049a41ca0e7c5451ced073612d878c833f4b4c87c406d84b601b2050c5eb222d014e0f9819f039e114c0508053039a3d5469341cd88a63da47aa845908a633e4690841d067e34bc5d681cd1a59073e0cf81f308a602840e7802525aa021c01a822b1b2639541528e65050a38ec0c78577062605f44f9914b13d10a960cf911d039d08ae0f98453033e073c859814725aa00d417982a50bee07cc229819f039e009404380a11b1e0a1411542a583e6114c0cf81cf2166051c96a803501420a94179c039018a0ba68869120854b00948ae8d98839f07cc22980a100a633e46938d23083a0b0c69781cf17be34b20f9c2e9033e07cc64182a485df1afc71f42e9833e07cc15282ff05d2399c0cf81f3004a45a47328e6305fe01d472a815b1e8d01b67a6806d00e243ac7be42e9804a45a419580391cea39cc20e8bad23c638fc14992cf1ea90a961a181f3054a392417b8e62854b0a941a182ff05d20bd472742e9854a0d0c17f832b05dd0a9605082a5068607cc174830d1c9e1bb417942a5854a39321a1c1f3004a067c8ae41f38142014c6938cf9065634aa0e7c41d00720cc48f193091a41067e0e78053033e02e469380a119f207cc19fc33f068634b219fc41d08a60a3c1688bab228507ce0cf80b900a634bc0e784531a4e028467c845f083a0a040f98d2d175a49bc690856f16a907ce2f58653067e186a0e7c19f0172014c6958d27039e34b469286ed03e634bc1a1c3310d7e34820f9c41d0bba2eb493c8d21100e00a41288fd72375073e22a819f0172014c69380a119f2117c20e81cc833f073c0508d8f1c92067c22980bf004a0d0c72781f31ca20cc471b9043050a40d4149934f028e192401a41f3883a00e40128bad1c6e478c12b81e5050a0a4c7fd904104d6061c9a7858703e60c621a1c03900ea114c144934f006a031419ac5eb083a1164925926f100e15bc00691a90c3d0bc614e91e2845736343358d98839f00540cf80a1017e009402f81cf18660bc411581cf014202fc012819f066a399472a83bf08a6364c01a83491c760794142903504ae083c2b783428693073c05080bf004a067c19a8e651b2639541df845f0aee39a41a3c6e70a9647ec3044343828e222c42486090dce39a219ac0a11b26117c1449167269e051c7348035065b222c60143078a963054803847a85e3073c72a819f014202fc0128e67060e0a249a782f0860f02846c98e65077e2af42ee85fb276e15bc19a8e3a85e300d405080bf039e364c733829d004a459c0a3923e85c30c741ad92f5093e1372115c16309e24d3c13280cb253e00540128163269e13c413280cb27821c0c1b98017214632520e7c0a1033e02fc0e7822b05c20b9e8218293065a3cf2170c015083a02840cf80bf039e08ac17082f108a600941738a5f1ebe0ffc21584910686058c278934f2692148c13285430db641340658c8b212a39ec1f784b1101a0f645b38811060d0d0e01a817d19160cce2a58e7a85cf107401c807508b2390460d8c1f23c63d7c9258295100a3cd43fa88890a4a49b429984a50a56354c153840085c3114c144841d08b2441c937422b814202fc0cf81cf08a6009420e822b1b32297c9258d8d100e1dcc2f89083050a40d41b3934f028e414c01a422b883a02fc3268d9107de36741ec842b16d5073e199822b05ce10cc17081eb007210748f1829d039e39f2170c34314ee0b821a1ce7905870cb4446422b86660284012916711aa114c1448459058608ac20e85eb08b2492c93788050ade3cd43fa861f111a3fb41f78e7d0a2e0f6458b42e1883a0b82199c0a108b20b0c6cd841d268e201c7eb8333077e366450e90d71b1a0d062b7833584ae3fea199c459083a0b0c0128289269e0e2c21583ef1b3a08ac1ec8b14866310748464117883a045a173c2e7065b3cd4402924a85cf01d49ca80a1111a0b9a190c49920621fac3e1850721de176c8e141af82b60c320cfc19f035d0bd620e80392496478c40382930fd63d8c8218e3685e7392420e8e5124f217745d688071c6e3f5c12b8b0a835f392420e8e4d08b211e49158e48833f028405f819f05d20bbc190845f0656395473283bf0dda0bd471d825705e606bc23d42f385e6201a195c41d242d0bc601c80fb083a297c17843218142288c6c9430584f217ea174c0a1054a0c145118e671caa0ba4732431fa452492a182d3951b2636446cd8d99268e41ac9d8419f814202fc0cf8455004a0bfc03a845f060a398c27085450c9a0a248b381470a050c568ca80e08623056c8e943078a6e1cda182c41d06073d7c20e845517650bfe0508d931446365a0cfc0a1017e009417f82a50606399c72a916711aa)))) (q (q (ReplayFast.packedGroup 6 0x4da418c8327064a0c8c02785ab004603e4067866f090e422c13f829305ca3cf42eb8f350836201480584d680ab114c401841d00520a2c9a78f6904a211640f290ad2082161c9a2936906320c9c1928323009e008c07c80cf0cde121c271908b0bb609fc17284d70a86425402a8805270a33da0fbc56f061e4a220f9c65303e906c601484530362032604e80bf24c9011601d80c907c20b9c022418d80724c248f14045883a01140c681b584ae08c20c6c6bf019b17dc22c809d036a3412032c09d1b0d0116029804500ca116452b935680cb415c31181eb204a00e420e926b00ca201c40287eb1e6a3cf411083ff13fe1002022c05300be063402290571bb5011682b8cdf013a49541458044819300ec0fb80c900a606340f9805f0582087401c8075083a0b0c1f5924b23c635245e58807100a0a4c14582510fd630fc79a87f51ff62e6426f8a9d24da15bc2c390511a32128c1fe80cd1f610b0622c841d069635c40d9c257036507ce0c68ddd03e6087612b821c8453095c839840e843b107493c9221100d07ce20e927910121d2c1d840c983ee00ec1f080c881d30a2c05c81f28193032402980e91e3a376c6b782c31daa02e41fb8f69100a110479a8cd081d3235407440c980a600cc91d842100a2014c07480c91bb503a67b980e9017d07de01d81b1027905de210845925b60874114403b83ee00ec1764099817242ca01dc053013200ea087d05d0cbd026620e87c506621074311854d25fe201c40288090ee61fac3fa874b05820b1c0878099004a0ab405c844b23ae05da04cccfb26be1b2404c8d0e858310742fb8453013a367c3648d7d181a058c67d90b30856112c938838307be36840aa8ab682ef35f42a692ff101e1e1c1408d9f0cbe368201dc05320d200ea023ced3035100ee029841d181a00ec2298047027a3d54683404788a60a3c81390de8077011c227809d1a0e423c012809d18022ff46db841d08a64254403880d1012203c3b987eb0f6220443c383ff0802124434584950ae600ec0bb86c91b12058c278934f0a4609d436d8de307be1cdc16c8709045e08d4160444f8a9a19342f2841d08a6425440387eb07fe1004248856f21be185c13a86f707de0de418e844f08562da45128b3f0a2e036c5a0444f8892289c5128517099e29c2023c45300be1074606844f07f210ac2f2864d237a011c6d08d9f07ae05542a692ff100e203c9c587730faa1fac3c3856f08960ffc0d6861704ea03647b3444f9a7a33ec5d780588893017c5f480bf08871794326805908e249221f5c2c30bba116420e9279101a217429d8bad0ece0faa1f8c27d0626055454d42ed85da07dc029841d0f8a10742fb83f10bba49e45d688071fae1dcc3f58af3027a33ec1ff8025092220fc22443f18bee114c1f8866b07761c447aa85f7027a34221f8c5f7027a36aa176c1f707e20bb221ec7b126290d86029834b88424782176c34b00a610f41fc8459083a04f41408bfd180236dc07d9347100e2034407920705da1f543d887870d1615cc24a854d06c110f61a583f908a6014c20e813d181a341c2158f551b6e03ec1eb831304ee2c541aa8b0486f30e3c0bd83db06190d2e029834b06f10fd68cd832a8697014c606854d083a0a242f58453212a201c406880f0faa1fac3d888110f0e0ffc200856f0af215cc1d4861f0db610f41fa834b0ca605ec186870b23910d2e433834b0ad10fd668482ad07e910f614484531ec2453c239850f06550fd66a6849507e90de620e828908a615341bc9095100e20343b987eb102210f4221844b88a600947b0934f08931b246be44438a9a34d46a0870b0d920ffc1ed87371a1e100424886db02c615bc9cf443d9a7e3d846d544378db646ba1facbd91ab22f541b043839b5a33bc6a0401f8706007a0a2c8891e7a05a41498f49028907de0fb83f486ab0d5418b44358dda154c983880720623f5c87a440d827a35f21fac3e107e9102609e8de087f304f46d443f580a641a41fa415d84ee05721fbc41d08b2409423b43f587ea0fda005c00b22350fd619883f487ef04f46d343f5827a376a1f8d06900a50fb637686ff165905760aa815c81930fb421080c887db00e496b420582da2b5a087c41d0066081470f805b021e10021f5c03924f208ce40291e31e6a08cc44443e9855a376a042c0851d261d1a1f2c09d083a34ec74290fb1b4d0f8e04e8ddb0cd636d21f0c18d00a507de1e581f681630a3c05843cb8ca6492c20e83c1900e0ef63f583b588020ece2b783a887634d3468243ad82b237ca1d4c4550bd63d721c7c3d7232d0e0e8dc91b3094612440808b5a86fb406c983410582b2041422b4379821208121b6c27706261ba41d2435d8db63d4a0fbc1f706ba492a023c471249200940568046829b05640a68d1286bb115420e88070fd62eca0fbc053031a07da1a8c22d261507de02981f706a20d74029836d00a610ac1bc837b8aae05ea1bcc41d06f21f146da4379815a156c51a436d883a11641619347240e49bc403880d101e1a2c2b987d50f621e1c24a836d0aae214c6ef436d90a62fe45fd83611b810d7602981f706a23b5c1ae8ce519c2107484a8807101a203c3ea87eb0f621e1c20083ff0af215cc24a8ef506c309dc1eb815506264c2c98a9059073e06b41d2823504360edc36090a486bb155c79043518856) (ReplayFast.packedGroup 6 0x2792108c0b50606084476a4085807201d404240b5816a10fc22a9037001a057c22c8479100a3cd44448169027e07ce00b888e836b3b54067cf5f13c902d6006815f18d640dc027c64d22ce0ea4009856f16421004149924080670c7c6a4400d880e0194229800d019e013c0198029016a014c0da8f69100602e46068cf6836b019400680cf009e00cc01480b5080e014c2298d7f181a2c6c68840b5a17a403c6bf4033809e00cc067800d00ca114c10f85f7013a35fa027c04f080e0d8405a926100c9013e05a802900ca114c20381b51ed242f402741b5819e003468881b5016b0894067800d1bf200cc7af937e8067033c0328453006602d4179880303e63622112c06508a6087e203821f007502d6203822500a6478405a42f3880e00ec112c0332182019210fc165184900ce05a8033080e087c96c8052843f087c05a800d019e383c0288407011a089405f8f730075089603a80cf001a02d4707806502ca44d46fc803302f6152c11f9094816b0894032800d019e049c22982f31ed202e405a8d1a85e7019400680cf024e0ef2112c065001a033c0938e0f07160ef2093d0b502ca34448b18d1a819f3bf4067404f81721afc02740cf80ca114c203805302ca309409380cf00ee003411284eb0bee091c1dd42c18bda1692112c00d061a053c0938065080e014c85a80cf0bee0b040b2845301520894158d0351b3d089601980c500ee11649bf823f0fd211dc79987f50562461a093c0c5001a089418640cf80ca033c0cb84070076114c17988031ed202e4093837b19e6341a093c453032e101c01d8f69017230e40a3828b153a05ac3aa8773018a049c1b38edd009d0dee203819703e600ea179c0cf032e101c01d800d05e60e2c0d942f3801a033c0b5837b1915033e2038053001a0194067827f06190bae11f927884ff3bac07d40cf80ca101c029816508a6033c612821f801a087c0d9c09d1b6d06960578b10819f053c17940b5880e415c027400d80ca00341de805f058e114c22c80b505d6027205ac029050a021c16381b3017d0036067806502ca42d4229800d034a40d4019845908f220243a585f7058e027405a805b05e243c20d2c00d019e01940b290b508a619ac81a8d0e801b033c0d293590019069606785f700ca059485a82c708a640d40d2809d04fd069622c8479100a3cd401c9120819f069403290b5058e087c68d809d1b120b0c0674085847e0212112c14f022d0696032816508a640d4163821f013a087c03290b5034a4d641128da8834b341c0be81a51915087e032816500ca492c7ed916700260a242f590872175047614482851d55003601980c500ee216c4038805182e00342b2821f0ed2211c08e8594814345a4009828f01410cc61568cfe84830abc2f8877c84770d9c6a742298aa6014a05acd7d26b233da032c40700ca0112034c025015a1154836406580d20c7c05a80650482112c20780770176274c145802908b20314937823b0ade08a42314241816a019401c80bb1ed21104145824080cb02d418f80690bee0cc47068065058600e48f193091c650cc61f480cda5de033205ac31f00d202d41988e00816b0c7c034844f016a103e2ee9279085e201205ac40f058e0c241988da71d5a318c05a4463979635c405a8d04889f01a418f840f058e113c198876718c20882227c069063e103c19890c71a75103e2fb809d07d20f8c6d343e98072492c4028f3522410cd61988e84848330648f1406980d20c7c12086ef1c620cd46b7822507d10cd637780c501761b7c0a392eb022e376a120c31f066a090404e8ed502ee033a120c069063e0cd47b980af048238346c382c320ae38ca120c2910052090219ac31f00d200a40688335013a35bc76a8cdf1bb602dc1618f1d050a079482185f104e2095c043820f057a3ca421d806b0b7a3f0219ac069063e44d47b98147015e02dc68282f31a310ba60f281c480d301a418f833505d2103c225c2ad1b0d103e0758e00866b0c7c03482e91c1a4d6470042e980d200cc18f8077066a0ba4755433580d2031403b803308aa0a2419a43cb8bd60a2462f43b187623d42174c23f2495089606281171ebe05f495980d714f101a6034831f218e0f2c6b7411780720ba2034c45900d2045c9ba80b71d0a103c18641179a223524112811680d301a404e8853013a1154057831f1a76355413b85eb05120b745069087197e2822207c31308561b0c709406980d2103c0768d86881f103c01280b714b6376c6d38455010e3704189842b1c26479c50d440f9a0a151408b43fd816e4572034c40f00d205f41fe8c8b08aa10862a58f1e881f3d7c2078025016e45744f28e30881f279468c43fd807205f48908c8b0eaa1dcc83c886522d50fde81a8d3287c340d46d443bd880e00ea1d8c3bd0e910e0e14485eb05ba47a21a5c2890bd60b7462f4085810a4252175c2911ee6026c2f581e505d50c9e13c827701f50bb61578edd1e52190a173c09d1a9234146b782c3031a35c2160c09d19f909fe3358cfa831b188c2fb866b031a0f92119c6ed10c64242118c0b70e850886019842108b208cc23c421da59e40d20d8c4211dae43ec6ee4177884249e44028f35111a08446ed40cf982e4b6c11b817680ab0fbc1bc8a24809f00a4229845903620a2c12888031ed24d3c02a81e5215a41042c3857f268a)) (q (ReplayFast.packedGroup 6 0xf5c82c87830f021f5479a83a3047649421b0c16b0a190d2e877882323a50cbe24c90f684770a4c11d432d88be0cb20c3c4990626427c070415d88aa0a240ae815f0111057622a834a8163056c1ec86e908621f6c1b6406182ba01841638309016200341978d95237a340c20f8455051e193c2f280c1030e374c0ac854909c2332a181cfab06050cbe03082c7061202c40068eeb06c2374a0aec187077a018422a815d028e00ea0aec45500c20a3c006832f083e05748f08e6a865f018414791bd001a359c1978d28877b01848b1815f01510d860309163028e1154147815d89c205720c3c45500c20a3c5f2864f05a23eac0c3432f8a9205d423284e100723ed43ac882d0a7a1c143aa807500c2193c2f28bcd003e10ec20d8fc085f70554176c54f05f502a632782af05060bb476e8f291eae29540548ff686071144327913b05062f940c3cedd030e0abc054c85f25f5018682b806101510bfe35c84d880c300342288061060613c417f8bf717e60ef422884f105fe058c6d28db319e24b548a78d9501820c4c1eb8155063e49c4556431f88a20c7435086f70a450c0e030800d060609bc6d9430380c20c0c006826f063e340c6ca8d851bb204241ef81b6863f059432683348607018400680c1216a214c6ca8da51b0a063c0b6827706050186006808d00c20d8418f8c7b065e0ef614483b182c6114404480bf0ab249f21b0c00d00c200e40468e0b22421d543b983610c9a0dee2288289066a07140b280bf05b90d8685a86c91c950d5e10883ef15a60c6603c89ea80c3114418c808d06ae058c03080bf226d0186326800d0ab203040b1806105120ea489186ab0d5a316c66b827716490d5e18c831f804a4462179c02505e6459a18cc08d08a21794326831f063209d46f386f5066a3be46244319811a193418c8165066b114414491670026071218fc00d216a0c7c06082771c7a37fc754814b0a9e118218fc08d216a0c660c7800d03460c0a065c15501950c0e10883ef05122b4a179c289004a45747e4821115a5068e0ba81a285e31114539864685cf08d4166878b073e0e943e686c106e104ce24a849b107102a600680a902663b3400690571d460b9c6b3864d0bca3d4420f87490e8e1fac79a87f51e560ea479e840b0a4a1114144856f0afa160c14984a30b1a100c590907f0c86124400e848f1f090b9e00682e71c520314370811685cf00346788e6b01820554296846085870a4c152cb210463004c8b341f388aa1384144815d893219348ef90df0db615bc87b4133801a0416060864d0932056c22a82890752477c2b786db09c243da054c64d001a02a47668dd320ae3a8c0828d67083e0ec2082c133223e01a2054d057020a08c400682a508aa02a400682c305ce057420f81f285cf126468b8c651a510b0e0068e3d0f6a34e2118c105001a00941fe849900d236546328d84820b415c006810504620614152cdb31b4a05746814231801a08c46ca87b51a0508c622a864d0bca11c417f924909e613d4118425d9f6e0ea2118c00d0462392c694815d1c7908c622a800d02ae1ed46a38bc51a723edc8cf8eb70c36209436d82750fb24f64060415d883e2e92082d0570c9a17940068cf1026636cc6d28d950932030418983d704ee467c082882510421b6c3cb87631d6e15bc0ae4133815a04ca050c45522c602ec0af80a0844b410c1498b64844318ec167824c843b0c3c1d241c394122a840e18b1483970a940e586fc84274584472421181820de48198e4a83e71ce472541e38b0a46820dac755111106c62a28a6a814f321c0538640831b0ab46d54187855e3b7c76e4183855a37720bbc0c5029e038200fc039032e007a08ec0dd01f503b6912935080ff3f5c81886ed2122056c03f404f89ea013a066c45300773dac8d5403383ca0a140128257041e41042c3831903c60c8c1628187211640ea006c41d006600340b18453206a00cc006816309e2114c20380cd092214742ac803a819b1164903406589e211cc1954045813a376a020c1e51eee420409a837300460104162403381da107406680d100ca288c019802903d6101c022815f030a051489a8ddb1daa337c6b7817718ce3c74200811d03ca40d410e856f042610fc15e82b9041e0d5c0c140cd8066101c03280cd008a051605d815f0dbd03362038045144600cc066806502be00cc1188a23006617dc04e81eb05ce0fac0d8818d18fa320411040ed8066101c977804481d7057c1c540cf864a097205ac0b91ed100ce20e8032810b13842a292e9259100ce042831f006600342038045030a057c05a91631bb62eb42418ddc816b00342038045030a021418f8033016a341467883e2816b00cc0068407008a061418f8db526b2021618f8033001a101c6d38185008900ce20380450066003401c815f01760a048ee80830882004c557404f86ea0512019c04f006603b419a404f809e00e401982f1063e19ac756404f88b200cc23c88051e6a22240b4800d063e063401280b703e60752019c033009e0c7c0758e84809f00cc027808d016a05dc0428eb0816b0b0c019804f001a057c8b3801316420a4c79e87570e96490c18f8eac8067003405a803319e206d205ac04f007202d417880cf1e3902d601c800d19e20bc418f8d70809f02d40288623001a057c108804f043e02141f2421f98ce) (q (ReplayFast.packedGroup 6 0xc1c16a8d0f04ea0f92171d0b502ca344c14483e483774a3487f412782fe42d4208812719fa108c1e08474824f05fc192805902ca1c2c22d854b08aa17dc23d88050ffa3fbc1aa8127051205742618fe7030306ec858417f864a078c171817f0e16116c2a58455001a11ec406881103020f641ae8736830336f46e083a918ea15bc8168cfe82ff1c2c22d854b053a003423d8807101a201481887eb0f6221744088f350ffa21cc317917121fe2b548aa86a70ac610cc0c0817f006e14e426083070b2e21144238819080a35546788e1889831154260931d1c0231ac69d44c19a6a33c46fd42e388220c94186835502ba02dc6a484e1035e0b8a1aac45b07650c9622d81e30822016426090b5064a0ecc684432580b242d426684d30a9615641928d5906260f645a8835516dd134e22d8d3f0767108c1d9926e899b36e474483251a9913060f1841100b213046ee8059001a4b246e7880718ea1fac68484c988462792260c54b0982116c00684c9099a0c1c268c29308aa0a242f583a90c3a353c3668fa0899b3bd477383e318ea3562264cead2592201c81883e91d29130676b8db91d121304678914d1c21131e5c992e516dd130e5c98fa9234510160068855095606c4202865b0db615bc3e3861904ea4c5a260ced707c63532192c07508b6152c1924411817605720facea30a8e07d21d8c425169d0c96211927b005a08fa155c16109e20c7c559428786262d620facda51d4645346ff40cfa1020a1c7bb83c31d160b1481580cf231d078e0fa8059076242041438f7707863a2c162832503c6420436682871f420aac106428d895a10420fac1f504a20ec41468770896b12d450144b787b228a225aca2b059a285222bc4f908ad111622291c085e3113417844b388464e2a174c28705d112c622881c48137280404d44a98a9a4e4212ec6ad04b90b3e22682ce8943108c2d4449b88ce2f4a246c54d0c4d122e2289124891301d468642db8cfe0b6a051c02701450ad621282b4854f1a9c153430b80ea0c2a02cd05700b107060e08efe890f11548e344859f220f0c321447f80a6398223bc54b1d8511c61ec83528893156c0308a3487630a1c953406180c2152c1d8444383462fbc6ca404d88da010c1818427009a29d21e7c46d009a0cf664c833c876b28a452387291495018603091cb1ce10ec62a785471cd50e162a3854b1d990e062a68ebe867b45cc3ee833c86f7281c3f18a0e86a72d7c5a3838516ed047e518811f188228b2181c6b1271d0bf61ec8b6e85a32884649837f0722285a12ec6991f1907ce17e813e820b0414589835316920e045b041cf839e07cc5a9838d16e107ce1cc83951685073e5838b2707222c5a082c3cf167a2c4a054c54d1a5501862a681ce80b3041403080a905a232d465981f30c9a0164144830307620dea082c2d1015201840828efe846300b423492470ea6024a054c25d00c208c405481f31a6e17dc06884431b4619342118c6707690976054864d0bee034422181f306060dec0f9823100c202a412e83030c9a3544278816308e2014c224831f062605544f0447182c613c46a8831f27460c4c2ac8b5084bb018411880a9084609721f2cfe7216109762fb80d10886116c1f28471046e2bd46de825d1ba111c66d88075005a05ec2a58ee487cb17dc06884431dd63eac029854d04de068c70b426f99e6360a118c5e50bee0344054823104de07cc22a913324b213bc22a8289059e312400980bf02ca459a12ec277089508c622a913308da1794327828f17ca492489285a7238102a605481f300c2179412e8e9b1a6e3a341378da3005a117c23888051e6a0f94049936b1bfa0a4c029828904da057c11844718a8a49ea22bc553272d0f2e77e8e0885a31154899846d0bca19342d091c0815309740f980610152357c0f980611aa219342a284e103c30ea42b781c782b60d2a054c26f04ba018405481c71d8a2fb46e540a980c209741378455051e0b442b780a903c2372a054c0a908aa0a3c5f286db00c2097413783cb08ae2f3c029445788b605642a984571eca202c93d43cb9dc60f8c6de41af835e352212ec64d04ba1154899847100320f2a238c46d0b4237d420c86d109110976326825c88c7056c9ce425d88aa44cc27a846d0bca49242fb80d109e60972227c0192389112e1ec854b201110c6914927a881f116c655847687fb4b841f5c02b23890926251853880974714025824887d3056c8324249a2e6092435d8ba087cb054c44543e3884600b403a823f23b507ce42981f285e7122c05241f3a3fa07ca102c7830f021dcc79a923483e7447c03081f31d32372473091bd004a3b0c10280c104ee05d414482f3269e063a11dcbe32651081603091bd1d86030477f8e610a9205d4968878320623bfc8cf8e6083e7447c030805308aa46f4012823b1b4636c42a6828922ce379c0a381f31b964d3c28b8dbd1b06063c13b8204847700948de911f00a6018422f823b1d0205d42a69167028e3a3482c87850c1908ee88f8025237a1154029828922ce379c11d934f0a2e15341f78379031e05d4571423b88aa447c1448de70c9a00948b38147237a018402986db07c60a2422f807508aa05d42a6823b077a3b8a1f1c28908be01d422a8ec50a9a0ef6270850287470c4c1b6c15515590c560ac8313233e126418a423b84ee) (ReplayFast.packedGroup 6 0x2741038dd90856007c7384207816e046c760811b016e138404e802519a6335c6ec8ea9073a15dc78d80c1228a1bfc524842b1c2601ac62185b1040e0e2424282d0873b066444643979d46371c789435586aa12221c9c00d1e0d0e160068f0c86ff00b411b832715ed0c162a2854d1c7e39d41828d9686bb068c0c789f486ab21fc29a917081531514054435382b632920dbc109036d0cfe1898ea2866b05d49d642fd82aa296200fc157003d0b8e9c381d8855710942d08ba10b9e08b42b784a0854b168423685f1014d002e00580dc850f00945cd40e181c2465428341e1a2e206663ae830a815b11ac8d640638aae05ac4fe8216808f03540238063015a06641f781e104770a2404fc16309e211448a780891fce02fc381809f065507861bc80c10512114402c8a672786153c7688e2d09021b220ccc0ad00c6153c02380d500b203041ed91bd03321c2c156845100b20a3c53380c103c213c40b18c391fce0c7c3818be326522b0c58e839716950786060805902aa110c0c7823b03c106666b58155033108ee2288a671526145c77841e38946163420b41e18886063c0f092e515c50786221818f15d502b6031854f01aa156c1248063008e03041ed80d50ab6153c02c8455051e299c0568f130e162dcc1568dd302ea08ec57540ad80b203041ed854f015a05648de80591ad606660c582ad1bad062e0ba936b22ee0bb2056c70b098d018e02380d500b239bc385806308a202b472580c107de08445bc871f078e1b3c7d4832308e2420465d40ad81aa011c031845100b239bc38580c1051e299c2f583a90c3a1a5c2c28e3d063a0a1a031c55b00c20164737870b098e2e4c1e38fa916c62e441bf80c0808f035402c8063058e115405683df008e1c2c1f7818a808f018c056800d07be0b1c2a580d500b2011c0f0824907de4b1c407878703c63b9c32f81991c49078e23784550bd60a2419f861c83c3018c05682c70a9603542ad8248808f018c05683df058e152c06a80590492156c1f78a2b017e0094963880f0f0e011c0b681751b1637140ccc16301ef055455f40ad8a96035402980ad01ee02b438580d500a6018c2a5805903320f646c8829d168a3494213914903732034402885d0ffa126a0ccc2c707de11540c5cb790512299a056c0d500c60b1c22d805903160fbc72e83d9145602b41d98d2e8317016422a82c70a96062c1f78e5d07b22dbc51580bf004a17ac14491670a2e18720c5c059058e156c1f782fd1cb903de0dd914880c7035402c80f708a206640dc818b03c206e4228845b0a96016403141e18372114402c82e303171c2c18683ef06f22de438f83c70d9e3ea453383230c2e062c1a941b983c601647288d8f061a0a24385845114ce06e45974199855a03dc22880d500b246f41478a67054a1c2c15581e107b60cd45bc816d02ea3ee454281991592058c0848cf683c3152c3858b9303c233fc2118109170e133c54241e18a9605d40f08e1717710aae2a5870b051e2cbc8de8053055606e467c8423084a2e1a0dcc54b08b611ec385880d100a20443fe81b91fde2b240b180348557116c6c88d250846385c91e92070346035c0b18ac8854b46f4228845b0a960a9423d8805101e3cd43c3835507b60d741558d0886bb05d417d43559b8a4dac6ac42a59b360a94697435387b60d4a19acaed04762de2031c30d06f20a247b08d4d0212055403142e39ca2116c2a58db902ea385c6a6828905c50c960a58a8c85c700941868175229e4d3c0a38e1105da13ac10242ab82124a02152c42300ea00b470b926b034608fc0b18c391c8503de2a580d500b2156c07b82ad03c609261f7837916dd078e02c81e31ca103de2a580f70e162e4c263871f078e4b9438c8fa9074e0f345b186bd17222e3c574837f054a092418642a582da06747e9800d15061f3425f84cb102a2e2c42a8b888493014c2128b81084646f469240f788b6152c1248ed71b7239440ba847b101e1e1c07b830c8493152c4d582ab0a9646f4147845b054a0922155ce751b3646f4697842307c603b49508e430bb615bc24342a588b6108c93d84b3100a15bc79a861926d61b6c3348ddc849335c4684845500ea055c1de41bb88de0124385845b0a9606ea0f1c70b08b6152c029804908de11ec0ddc8050376336c3fe82930b1a168c91b841883c3116c2a5847b100a1ff479a800d0e1609a40ba92e7006e2bb4928853d0a7e2f8c99482a109ce1aa42558b7910360f743e341bb88de01242a584670e1620344028cdb10ba1ff42c690c9083210cc12441b9873a0e4c39b417f88b6049e211937481ab0354057815c81ab049c208805902fe1c2c0dd80d502ca03041ec82a502ca4ccc144815d066a2de47f381b90e05035638584d100b203041ec81e1266603545bc41e196724b9459a41bb82fe1c2c22a8127082201640f18e8303760594186828902ba0cd45338fe709e242c4189831f03720aac5878393169506ee1c28ecd09c20784186417f824e104402c8ed103c63a9c0bf8165216a35ac060823704ee0a242f59167066a004c278831321da0c7c577417f80b23c4c05880c082671e2418980c502660382093c1e300b2152c22d83250e1605fc85a812703760b8c1d98cfe85c70f642ac84c6837742d40b2845b0a960a740dd847b101a20143d88f3522e245540b482e307b2))))) (q (q (q (ReplayFast.packedGroup 6 0x30437f83d90dd20da20fac20701aa195497780c106ae035405b8e130b6e046c21588e125de0f340a3815f079e07d21e6c0b7004a42cc21d843f079a07d473f83cf8aee21a21e6c0830be2050c7c88ffc840f4bbc0608f15040e3c621abc27704f63a9219bd11313b9099e1fd90dc81ab0cdc06a8266866f0cdc1ab826718ea42d405b800d1e0e03ec37f86e9149d0cde85a8267016e0d5c63a800d0dfe0cdc52786e71dc50f066d183b99b9636f4152c57705490ea60068db086d7006c2a0435d88b210746ad937e837306e423d4357a16a0d5c788826701821ba41ae43698182331c66280b7004a4bbc447842b1d4a00640cf806b06260e245a4435da16a1bfc05b8a4e86af02dc13390b501821bfc42c4337a28a293a192c00d1b950a9624c8cf521dd099e00f80b702b9097e2a284e1083a4e72122c0c5029e3bda087cecf0a9a043c0d941e1a56e41bc97f41df872a06a20eec54d1b6a043c6a4413388d2152427092b7026620742ee92f0826705d427092b702b220744138f350ffa4bc43c38fb525ce025429e85df035200dc38b83b907a9007e00f817a821f05d470b410ba3fa3b5a07bc54d021e4b1a064c3670741029e94992d315290136122804c80bf13ac0be81e0803f027402f8de3014e017c064800d003e114c6bb8f0d168a0a9479140c980be02746f180a7001a017c00f90b51cf63c342a6810723fa3c8a037c54d020d017e00f845300be01bc0149261019101be037805f014e02746858b9d1b59036e6808b9d1b4501be02f801f08a601bc0b29035003e029c02f800d08a6036c15280f71a822d1475a40f7973a1de46bc40db9aca2e74750406f813a2fa4085835c80cf49a4702405f813a007c85a805f1b3a0fbc2b48379145609ec58c807901ed017e00f809d00be04cc2b4405f814e003400f90b500ce1534963810704d2201c00280030ee61e443f5805f01b647f475a806f1c69036e7508e2700df09e42bb8201151e036c8c4405f803e029c85a80670a9a041c13492c7100e1e440028025269e09d402f91fd1d6a15dc88d856880bf009400f934f216a02740b184f1014e114c006806702ea1534083845b04d24b1c4028f3524a20a4c01581dd00be3c3a033c0531c8a1de48fe8e7c80bf099400a802300be0274902901300de2a4420d8067240e035c5344091834602420eed0b525aa0d72099c27b050a009485a934f031e068c56c40a7814e3c62085c09d17d24f9c22991d702c600440448ee10e062f8c085833704be42241d4410b832a327c64783c0814f029c04e801f1ce237640ba810b277e03041f7821127ce04ca085c09d014e376473881751d5209e406083ef0422042c099c18f1c5e0d5c192410b9ce2007c0b180c107de084407b4103818a05242bb8313223603741cf81dd03be042c081836b06d204ca0e8c25718f1064e2ee836e80df09841b98267049a11cc0e890a3032618dc03743c1879212d21d4c261096908c636a8a8e814f02746ec8231003e114c0b2903508a635b40168ea904f230f411b841b1d0e438c78d887b0b4211b41c38e2f2212176c0534231a16a007e00f82311e3d0e167f48d9884d71cf4403423184d608c400f8e7b05a31cf49a84107820e4522135c231013a007c1358de3243235da135c231003e31d41c242319e32007e00f809d046209ac168800d07522fa41e08d051b96108c42b43c188b60a141828a0d04f635521d4c029001a095c1d48dcb077b31e41d9cffb268a41021d4c25700523fec820858707523f7463c43a9801a116c73192c702ea201479a80f3012a4c2478442d184d608c404e801f05a2377c22d8d73060b076421190ae85a3003405b8285141a09ec63a8ee284d709ac11842b588da294a135c2850ad209ec1f64231813a007c118826b056a003474d8d3b1b4e108c0168b4523c6438475642b5973a35ca135c231013a007c006826b056a3a6c6d38e3f258e201479a80f323fa3ab215ac45b04f215dc15a91fd060a11ec2a08807100a377473a8fd70f221fac79a87fd04d205d495a8609151e494400284330d0e0a6429e911b0de10ad62bb8279001a398c6e5854d258e09a40ba8807101e00143c887eb0f0e080454780d901b6069a135c00d18ea3c2a118c231003e027413582b52592201427083a91a6a3684816842325e217e416843a9a592201c7eb90310a8a1bb486e823307f60b462128b84856b4b244038fd704f215dc8a2860884d74b244038fd72062003413583af1d1909ae5ce857721ba3542118c01f013a08c413591fd08b64b244038fd7056a1fac2708aa31b4238e41688e94856b09ec21a90dd276215dc721426b88b6014c5558568846302dc2b486ed0dfe293a00fcf15013a3764118826b09c2027400f8d6d03322aec78d8425056a09541ce43a7875e208c4f2423184d6138400f8d6d03323c6c7439043052608c20ccc19921fd08c6016846904610e5e82182930463024c11892270ea909ae060820789c21bb475485770273056c197401f813a007c1038dd308d231d47358175072e03047358dd304f60f5c98f828510d607941498ad9027209aa1cbc09d1ba631d473591fd1e260e5c7ec80f2840f007c04e8c75040e03021ced043057a0f3a103c2071b2a4adc4128851276247f46eb42d1833203ca103c4e100ea11a419a8c2123fa39ba00fcf151e0a) (ReplayFast.packedGroup 6 0x15bc228846f04964ab41a1824d09e20a8c3098ab519590a8e144939e849704dc228805908de04740bd80470c060fcc211845b240e12440ec856f03e211e4402830902c60bcc2af84ad00f2167c17b86f70c3e176c0dd842f1c2108fe084843483e305940578b110c26156428f41dd8796014a09bc137023a08fc04e81f103ba393211fc00d026e047402c823f1c9a3b1476b83ed03b90836148820c847f04dc08e81f188460e0422d8430826f05fc08e845b190231f421181f1013a3b546da829f026d07c608e817f001a3b1421180591dae06fc6da8075005a07c4706815f226a0bac74241f1884649a4062817d0eaa301c5198a78837f02bc43c413783b22bd40df856f045a3fec742411d855a0a8c09b811d03e2114c84284b284333ddc17282e883e33bac32980471b3904761518137023a116c171411d83e20424006842309664bfc679880710121d843f5874b07fe426c02e84910d16000c01882190aee047210cc1791afa368c66e815502c64d24212904f158907c61408423055636640f88029269e00d403b84eb048e0d220f8c2ab1b32108c6c68f630fda202422d824b24f504de15181371c0e3bac1478453084607c40b1934f1fce0224009870316422f8c99482e520223c9422641f19dd6117c2118035247a11e4903880501ae222a09bce0705020a8c22982ab026e00a461c934f043104de15182ab005a01d421181371c8208fc199926a826f0aac029845308460a7c0f884f102c64d3c09b83570022390c13e8313027e15dc2128be3160a3e2c58f41f1806a0b2c3a387e903e20ffc06b8c0485973cd420242ab88a605948ee42a18a9a092a14fc5dd08ba108c93c880d10ba14ec4028f35175a00b457a923d0ece478c83180e7069e0a8414f8f4285470ab415182ab0596003431185e306e90b2e15582cb05461afc00684230bc6110c6d142ab85960a8c211830905de0be415581ec85f300341848059084607541558a5b1c450bbe16582a305de108c2f181ec85df02ec016842305f20bba155c5a108da194421282ab19320a3435c887d00950bbe006842303aa0c942f18a5b1bf90b2e15182cb001a178c6e542cb884600b417780590176104421082cb1d55108602c802d00ea108c11f842124d5104605d802d08460c9420882f985161944128860b05f11046006841085df11d474b82ee88eb117c2118059005a4cfc24044118bc63a6a151c2a308221164211846793ca1fb44048ee91bc9104690c82a2864b108c9a042a3854637742088ddb08460c946cb8259096510462118ddd064a365c259856f175a2d546d3432581760c948c58dda864b2eb42ee92791b4e20140a2842f1b0d0a8e211802d08ce11d4238841109020a8c1928e971c7d120674b8e72882300b42118305082111d674b8e7488232eb420844678176119c23a86ef0597051436f82cb1c6111d605d918b005a01d42118f1d05d63aaa233c0bb08e2108c2fb846708ea1094240828b1f3a282420085ff147512062118c6118ba076493f828114110a8e016807508460a8a171c25105c511d6238800d1b960c1474d447188be11746ee446788462eb47b18f9d1bb907b60f6805288b31174093444d805a1d243aa92471fea497a221c5772541026e04d8f72886b051c1bc81ac87db0fb40bd4433807e027a0efc5dd22921504403880f1fae1e1c0ef86008833194c023431797c60c5a208c2691c7d10160d18c1c87db06ec10b43e58e1605ea0a9c15902a600d21f1c4a307bb3cd43fe80930a7204ce1499202810b021409943c19e6a0f021eac00d1ac50f4e1988d251106344a1e7c15b02ae34921e0c17507820aca1e6c5eb20cd0f0666492508757128c1d54219828e08621dac1e904d9021637280848757116c2a28cec8713362c02c8d8886eb373c02c8dcc86d3366402c8d9a86af397409bc2810be23b7401d8137219d0d163298bcc85e711bc02484af05e50c9622a928e85671384978427388da07d42128c988407178c02941f58ca2168423691c50096005c1598485190e190c226929c83ab057c241419f9b8e3f648b8416195fe2aa403c8a108237485454740f982b2152407c4041a26a009c020816681f305d482280f281ab21ac1b980f8807b02dc012915d01aa02dc70985bf007a05ec21592ef18ea046c85a830d033e1bfc0ea81611d0a288c740416188560c4c0b041d58dce1ba476a4161969a2d5c20e83aa823702dc012915d007a4bbc74190b51d9a3b3c8b6849921de33d418640e587f6080a01ed0b5007901ae0b083752416450201fc4510ab205840728e5b2346448c24f915a807b02dc012915d01aa00fc01e80b71fd6195201fcc75016e00948ae803f02360c9405b802501aa04ac22f800d19723c1c44792ef1c2610ac00b801900563a6c32a8f0b045a17242df806b0aee09e488282930be220c41c4827303aa3ca41da411ba5de00fc08d800d0782373208dc03f08be4dd406a803f016e106c0fa819f001a188c37f811b228a03ec3748f0c8237287c08d8e1313b216dc2e485bf068a29345288a490aba19fc35b88430b25081e22f92c909c2122440241b98a9606e20fac65501a900fe01f80b7243d00fe05b802522ba03541038655016e0094095811b25de10ac709888f188616fc01f81f51e22330c75183d30aee0e2425b80c083eb0354103865503ea)) (q (ReplayFast.packedGroup 6 0x9dc04d8eac800311740ec856f17d601540788459037e108c93c88090e96203442e880708ba481c0ec80011d224a9472c40018d1617dc13b8c5d1c7e426c24a81bb00020a4c08e40f181e2015402c813b024e070e6ee847100b22bd411b81c1860a3ab2093c42300b2049c22f8466827703c402a82c7084611745a281d9240e15bc22c8dc108aa17ac144861f084a04ec05f8a08827710945048ddf07b2070c58a814703923e9c52e40f188b603c40df842303b215bc02a8479101a1ec402c81bb17d60a4c1e882d5046e3a541eb8e4281e304ec21180f124f106ee23785a305120cac3398d4e8277108c02a9279101a1ec422e81d90ade06fc23785eb08aa2fac144832b0c3e06ec09d829305a60b5411b83d907ae391209dc5a30276353a0ddc46f039506ce11b92e11fa2017209fc4250891047608d8c530f8618bc31686c50aba1fe208dc6a50d4e18c2078c1bb0ad102162a28d6e80c7021408d811d00aa018c2788163027e014c2298c39001a34dc6a88155036635842bb80f08367354469b8313063e194c558413f8612047408d808500c60ab4229816309e20a048d58011001e004c09f914121d62f8c0ca8e9d067603f472d8425082e167c2d282ff0cf103c67778d6480c7003408d811d00aa018c07882ad001a178c0298d151a02116c0a5816b09d608141768d6480c7015408e811b00c634945dc8bbd1a260cc42468d5880c70ab403180351a3a33dc0d18d1f02aa053610b905d05d9018e1568063029906be6048d0680c7052c22d80631a1206cc6bc816b0f020bb2031c1af00c62f745f0848c80c7052c03141af9a161534415414d99f2053c1968d30810b046c08e8055061202140a6800d1abe09cc6958d551ae20ab46828155015205d410d8d6f03be15bc2bb8b551a7506263298502829b015408d814c82a721048379048829b0f3c08740f18bc63542042c05502360474156800d035e03c40428d191ade070403b84eb0152178c4438d70810b0ab4006814d02a6080c64288831a262e8c5cf80851a35054e0a980f1829a03c40c4854509c2071c3768a610a09071e6928d13191a0cc20d7c281055a053402c85eb038e116c22a854509c206bc1188cf700ea0d14414423188aa15140d784e10ca601dc22d837c835f138467c80350ca6222c30e881d181506266958d19035e201497f4153829a071c0a981891a3a34244418d2e8313115c0c485dd100e0f4c8188fd70dda08f4284415381f6346c6968d751a0e018c6bb414d829a3554695814b1a3105360a9814d1a4907161f382e50389071e6aa8d2b1a3235c46828d7300c70f6c031418988ae452208dc11b2182047208dc11d00aa08c408d80fb1aaa47fc2a281891a2605140af8d350aee0cc403a84831ab248e43f490ee83134534198411b8462047402a8241028a057c08d8d6f1a7609f42bb80bb0502120c04180891ae2003c009843b0882287486b826d083610740e08849052610543ff8188823706140af81450496120c2a284e1023634fc2bb81c682371384376815b09323d1c08d807519f5092e14084e10a8a057c05d808301120044007843b087e056c12f939d23a604fc6b0841b103a05a420987fd075509061258d191ade13ac22d82ad050234140be814f018a034c2ee8d710482178c01c8d5e84970a8c37680bb055a056c1d3841d049633dc68a80751e8e178c68e424b84960a7a151cd1b0a8a0ab48a68d06853f126414084e50236141c40e8f3321ca0d9c76e8a7b1a7d092e2ee84e51752212440e907b0c0108f61fd86008463028408e421b8ca6011c6b941b3911634220d7c88b1a09047608e8055035e34440b184f108a60c340d98d23043602745f491d70a2a00446998155062604fc18b89e0843701540d9811d035e08ec68841f189221b6c0ee41b380aa06bc688811d02c6114c0068d450ab24d248d184910db606cc6a583f703bb006c2bb8230836701545db811d035e3444184803e835f01545da8bb1035e348c0d9841b0222116c2a6883309464a0c2538cfd091a35320d9c055035e3bf469141af861a047402a81af16224034007814f051202746a58cfd08be06cc08891c51a9a05f422341b380aa0c3408e81af1622114c0b285151a660a2404e8cfd1a96053c0628f630fd23ccc41a41af861a053c02a80af19fa0cb40bd413780560f8a08ec0551a9206bc087c4991949015609b811d0846015422d81b3021e076423c8577100a202479a874b03ba00b43b38af5247a418c8f1821b069e08f43cd924f2136309a0eec45b0846043c23c880f0f0e07642bb809d1b1e07c4150823e8367047402a845b02f6027409b842302ca06cc0ec84790aee201479a81f1005a0a7c0ee41f188a60ac20d9c16508a6108c0d9854b24d6385c403817d0fd6383c7df83fe83bb2bd491e906323c6086c1a783b70f45043e0878e4e80ab04dc08e842308a2116c0bd8047240e12441258055013e184c8d74055826e07c408e824b017e108c0068055084a077202ac18f00aa27b40d18d8e8497108c22d817b008e481c24881d90ade11440b292ad0496184c5888cad03033f9c0099087030240a2125c165054507c608e805908b604dc228800d084605ec0238479240e2034248881103e2092c764805308ee1c2c1bc8efd0e6e10dc704424b8846047422d817b008e481c248813703b2) (q (ReplayFast.packedGroup 6 0x37746d3845b008a11e202fc46d084610942d091c51e82129c64c828d0056151423e933d202a20144048493092e15bc3a5805b045a20bc2ea812b09761ae44bd8b7f20b6066c18d856d21b1011640687b11b8209ec6ef83d926120b5201fc00100aa0b1c04e800d084600bc1ba8de102fe011422d847910121d2c2298165006207ac1f0403187fa36a2017c00108ba00bc03182c7013a00c401f8be900be0a7403b84530192058c8eb85150112004413a87031dc205a45f18261033e4c7c74e89df1a4206844ea40c980ee114c031805f058e000401f8be924ce03da03bc0d700bf018c1638001007e2fa401885dd013a00bc22e8cf901924b1c2298807035e3f5c67b93b702c6145467d403f81d6114c0b2903500c600c42ee80eb00be15649a4849106de01dc14e82c7005e000401f8d4080bf018c03b8031005e041c02f8d1281ef03dc0318031005e017c687410780ee03dc075816508a6018c14e802f206a2e5468740f780c61de401840eb80ee035e0318031005e035c6aa827b157a339c6b940d7840e00c203bc00100c60b1c04e802f0062177422e80d71a0a114c0b2807719ee15649a4849106de02a203bc453058e027403b84eb192e02a206bd2c9100e33fc7eb93b08193018c1638001013a00c4017845d19f234145558cfe815340d467d40318002018c163809d005e341c018806f1a5900c6000802f0062018c163809d1a0e0a742ac8d77007f188c2a5870b0caa2cda018c001005e35bc042914909c2201c818831101f500be22e80010846015493c82c7100e02749038fd7092200bc5f48031007e114c0548163235e022436d8a6e815301541638001005e2fa404e8031007e114c9338055058e00040178be9013a00c45ce85dd084649e44028b45022a35f201fcb9d08461174903927910121d2c0ec856f168a12646cb8bd11b4d00c6017842324f2203c3c388090e960b1c04e8b451b3200c402284530212017411b8da90a9a10d428a4031813a0e12017c42308ba481c248927910121d2c40382c7013a20140ec8b45005e2e74018816508a649cc26f84f1048e01dc81a8d7c80632d1422c8dc1084649e44038b451fae09ec6738dde805f1a2c2488773058e027424c804502ca00bc93a8d88805f114c6008bfd00ee045427581bd0bc20f8411b92e100ba000c018802f092a035c086865d02524b0c096400180b2000401f83d5015211440068059000200fc9cc80631aa20b1c07584f102c644d469b831f04ee0c4c6b283d90192014c1f7836c8193058c27881850ab23404290829d263e1b6c16a81690f5a4f043ea80c881d7018c01f800d000235440548d1501d6091468040eb80c600346a8937d01ee014a054c001001a00fc6a88d5f0932056c0a98d64807f00fc000805901d602a468e8063058e2f6c2fb80d1051210ca054c0eb00c60b1c01f80590002356405480591a120a245ca82931642004c16e8ef9195903ae01f8059000203ac6ac40a9807e01640008d5908de0cac05484f101d735c42748352815300fc000805908de0cac5ed85f701a202a48cd80ea81530a24237832b059e004c7f281bf02cd00fe054803f00c60b1c08380bf1ee6000402c85eb0512071c16e8127013e09c425884e3210e0f1c330831d0b760fbc08f837b04ee3502083c46f07e60474054403f837e02a40b28063058e11542fb80d100b217ac1449167002609c459083c3058a400c19c803f210e075a054c00103022f2c0318d55036234ac05492c7020e203468287b103760a4c98a809b1a7506c600081811aaa018c22e81bf1a0a0a745ca8d1902be44d469d83071ae5060622a92c9100e40c43f5849921de06c42b7813b8db6070a093cd2500de33fa000c18100020154093813b001a0b1c02980590512027c6798e248303000402a8127027611740ec842324f2203c3c3856f00a6114416385eb0512070c04f90870a9a004c11f8cac8277003402c813b1dce01640b29135001a04ec74f8237084609dc2258f0e8277108c22e813b24f1049e0008055024e00342118059030207b4784418188ba07642b78beb084649e4404874b00a600340c092a51d3506067f48052824f000409381810002003421180591b9e087c784418180aa0004093800d084611745a292070932372a093c00d084601640c280af024e3c24773905f1c49049e22e81d90ade03c622a83828003049c078800100aa0b1c2118181017e06cc200856f038f11442f5828905ba070c04f9086838717ac95c41b3884617dc3f68c6710124bfc1b4418188b6000421184790277481c40384910fd6059422885eb0512459c58881812175049e23783f3000204762fb80d107ea03aa078c0f1000201541638f3f01e2108c02a9279101a204422e81d9168a000409382750ade114402c85eb0c3e1b6c37b8fa9063a047413b81fb0ad21c2c1d84127884649e4404874b101a2044403879108ba481c0ec856f168a11442f582890c3e1b6c0d9811d9b4236b41ec854b055103c600085f701a211740ec856f01d711bc1f984510bd60a2430f8b290915000600080f100aa016408e81c300b2015409d82c7024e3dcc89a80eb017d04ee11b827715ea3712093c423043e36aa08ec27500aa0b1c211805908ba2d140ec92070ade12646e082771b4e07947fd85eb21d900061f980f100aa0164000817f1dea) (ReplayFast.packedGroup 6 0xb3406c81aa824f2f0c74a411f9d120c342bb801b040218241cd839103510476010845f007e153423d88050ffa203442e81750002021421480430bba01bc1f28114807f000404291fd0042117c01e803f1cba3944721827b0aee0d1c73e4091806a053c062888b106a1e3c3bb911b0eb20014048403f8042117c000803d007e047471b8077229104762bb836a807f000404291fd004200fa075c001007a014c7848ee700aa3b22074c805000200f4029800d08be01dc1e08ec4810b0004010803d00a605d422f854d08f6203c3c3880d0f62201c7eb826900560034012808506f206ac08080e905b208b47bf40e99d020c34400817a818713c40614021804203a40004021823a000405c80250cea0ab4075805304b6041c010811f07721534000825b01720ab420e812718fe3712093c607024d047e63f818c80430ab42ee80211b7a368c08f8dca80431534156841d06ba00840f08178824f31fc0c140219b4e00846e0411f84fa3fe208ec0010172009433a825b01d6014c134802b1f01045631581e30a7d044e0be80d2821b114c14281e5208617c49a78220814702e414580a2820f276c00040558aa6015207bc6651ff503d66f78dd081d7431c00040e79416452c50240db84f209ec74a4033804a00ca06bc001019300941428033a69e00ca061c1630a4102f605c84531ed101ce000803d017a01ca054c27d100101ce00080730079021600d8e8104f63a3203bc80d100a2174033cf3506a9018e34d870080ab09ec02a405f85262a5a01fc54b007d01565558159204100fe32a801e805f43f40fe401788da114c2f882f503ca0a1492c82ce8003003400b802f1aa200fc22f80630002003400b802f274611ec40687b1100e3f5c6b2827b07b20d1c40082d90ade4c0469b402f805e1094236805508a600fc22f80170be20bd4054925909be1d5479a8773100a11ec80f854b1a3e05f43fb402f80c600fc00b802f00be34bc96381750a9a203c3c38bc31ab1017e0008063005e005c6ac827b00aa0594229803f08be40d469f8577068e35e2000c03f001a005c01780011aea3584033805f1a59019e00b802f000235d401f800d1ac2168402a845f01f635dc2a5847b100a3cd40b280770186019a03bc03f08be018c2a5847b101a1ec41ec8055002e000416a830704ea01dc69e406780aa114c00b802f000235d401f800d1ac211b414985f105ea496432584df1a361c140be840e80bf0fac1344055807e117c00b802f001a017c6b88d5f00aa106c83c847b100a3cd40544055802e017c5e48bcb007e018c0068d5f005e35c402a845f14be11e469d88070052410c0f287eb05260af48f1802b056a100407f856f0429017e02a803f08be019c02f847b100e40c404280311d0d0216031808500ce00fc02f845f08f6201479a80c3883602a623685f1238a16847a0802b24be0a4c2cd408580aa005c01785452592201c8188fd70fd627946ac82670465019e90b803e80ab000400b8d6f010a00fc00080172592201403a80ed0bb613840068d61005e35d422f805480bf005c83c405588da16848e28425026e129a01fc017005e000403182c7013a342401f8d0500aa2fa467c800d258e340440387730d92471467b805b801e475a02ac00100c60b1c04e8017007e34140b2845b1a0e00bc684800d1a0211b402a841b0b4221ec685800f0a9632b423d8275100e20347eb87b11022032467f40558002018c163809d002e00fc68284531a0e297c054403f8002005c03182c7013a341c68592c9100e40c4018c499056d005e000842300aa0b1c018845f002e2fa401f8479100a3cd48318169080a01160b184f10226475a01fc055058e000400b8be9084600c46338401005a117c3b38af5247a11e44028f3524be418c14c80e705b6156c03084491482171c521401780aa00c463392b3092200b422f8423005e2bd491e8479046e04044028f3524be418c1498169002e0594022855903a64d248fc8dbb219600fc27784ed1eea0bc432585b304a616d407a404582ca117c2118479100a3cd48318169005a497c149923d02022bd411b8c67256612442ac81d32692147c42f803f089e404a01fc45f084611e44028f35060a019a00bc055006200b422f842308f2201479a925f05262bd411b8c67001a00bc00b8045243200fa00bc45f084611e44028f3520c605a4016925f05262bd411b822d18ce10040229219018615bc8218c6324d210942d091c5165238042ea801702be1ae40f9404588be13240e0403fa0863a6a018c00100aa0b1c04e800d007e2fa4018804500b6014c06d802923ae09ba02dc09d0846109451c8655238a1684253802b0542108c23e9015146a20242b784bb0e9644f42ea404580aa0b1c000803f17d2108c09f8055058e000401f809d001a108c0f68dca806301541638001007e2fa404e800d084600bc1b483751bc2011497f88090e9600c401491d719e60e22022c2c7013a3784006837500be376a01fc04502ca114c017805500020b1c04e803f173a03dc00680d701d605942ac84911b7647e486584250b4247147a08c99088a00ac095845b084611e493788090ade1d2c2b6805b214e08b48af40f7a4c236aa075d03501b5035e2118c3a81931b9c1ec860505aa1cdc2ed813280ef00a4656404580aa00fc5ce8001058e0274211802f02fe)))) (q (q (ReplayFast.packedGroup 6 0x34a207dc0011a8d03d60008e8281db000475440eb800234e2074c0011c79036e0008ea281b3000475340d78002315a068c00118b503260008dd6818700046ca409f8002369204ac0011ba501de0008bf280e700045f8406f80023722029c0011a0500fe0008dd4806700046ec4021800236ca006c001007a392a000c00100de0034019802100b200fc6ee82d1001a00cc01085f70002025488f8368807f0254000803f058e00f40068033004217dc02c83691b8a0f5c22d854d07de11ec40787870cbe362c0b184f1226a0c7c1d18daa807f00840008853001a00cc0108059000246f46dc400d80e6014c963880f0f0e20343d88001004246f401e800d007e01842ad802522ce051c14485eb050e115421585f701a201641c783ef049206b40808c791faa08b487685b70b9216fc25682d703d22db426e81c30c5209745b94073804200040129167028e003401f8287237a00f4019810f1b2d014e0008021237a00341438033007e36d40129167028e043a01fc053000200341438033004246f401e82a1004a0164064828922ce4d3c0a3803f06f24524406880f0f621e1c21a81a9020205b463c8d7d06a2360201fc02100020a2402c91bd001a0a1c06485eb00a600f41f7842b08ba00cc6c88d9d1b1a00fc38583d904ee0a4c7a28b1c80a700040068287006600848de803d05420094021842b08ba036c0bd82170e1601cc0b691191afd00360008021013e214c00680331b9611740008021237a00f40299307100e1fac818822908aa055c03b409f800200844298033000200848de803d00a6003496388070ee61b2411d8d82812b0004037c853004101564f38ace8067015403780330a9a117c04a847b100e203c8188787233e0004012854d004201640ba9167028e416477a403380de00cc02a845f012a153423d8805101e1e1c0ba8021000200940cb80590512459c04f81471116416470e40958066015422f854d02ea11ec186880f0f0e0bec0bd4077a1de12642b7813b0a1101be02a806f006601540108001004a0c348b38175028e01da039c80d100a21743fe910302290156039803300aa0084000802500b2459c0a38095021e39d204ac00100a6109c22f8095053a00fc0108001004a459c0a3810f1ced02560108001004a459c0a38e4d193a329202ac0210002009422f80590512459c04f8147006a222c196880508f615a40bd8245095100ce00091bd00430084000813d001a00cc04a80c31b9900ce02a8095000204f40108033001a37346008bfd07f203ec1938155062615349638807101a203c8fe87730faa1ec43c384090d924c2c98a8bc3053608bc0b882e6812b0154010803301f605542a692c702ea417482c4055800200cc163803d0042014c09e8d990852117c8fe8e79053a00fc73d403380aa008407d8001027a00846db8033001a3b1c0ba815523fa3b6c03bc14d02f5015601980550932008407d8159194901560108001004a02e40838675072500fe0dc8000806700cc00080250172431c000867500a500ce0108001007a393a010c001007e030c01980550002008401e8053027a153422d800d08f609ac6e54033807e0084000803323fa0a1c064403380ee00fc02a8001004200f4029813d001a36f4963880d0f6200cc65e407780aa00840008077012a47f41438db8812b008402a8453007e0a140008f61075101de010803f0002188c09e80c880ab000401f8021007a015404a807701ae030c0ba92c7100a3cd49288293001a410c07540d78002030c029407780de01da061c02503a2095c1d9407788be000401e8077040e08ac23d4095811a00fc0108001012a05d496388051e6a4944019c293050a410c0194095811a000401e80d900a5021622980c280ab117c01f8021000200f402a8085070211ec403903101d202548cf810a812b117c0108055000200f4042838108f6201479a800d007e03a40ba80950526035a074c45f000200f41c0847b04ae00941de80e8810b0154006845f011a00fc0108001010a05d496388051e6a025414980d701b347f406440d7807e00848218ec8810b008401f8623011a035a02ac075011a00fc0108001007a014c8fe8e510bba03b40648e4c807f0084000803d007e021406c8127027a4b1c40390311fae015407a91fd233e377207ac021007e021406c8001007a049c006813d258e201c7eb8055023e15dc13c845b01ea372a02ac13d1b8e369c02a8da0824f000402991fd050e365c6c68d9b023b15dc13c8c6e81b3021401f8021000200f41c080d9027a0d742bb8db123fa0dac6dc40db800200f402982871b1d021601f80210002114c04280db001a047409e854d258e201c4078fd70fd61e1c08f801b0aee2a3c30484910db646bc09391fd1b16197c6e241279b06197c6de411f9f0e36aa08ec021007e021406d800d08a6000401285dd027a4b1c403880d100a3f5c3d8842f1b8e10346d184f102c64d3c41f82750c0a1b6c29084c51b5a4ebc63c40db804200fc04280010a9a036406d813d06ba3b641dd40db8042006c2ee85772569036609e8d9e810b000401e805323fa0a1c6c78d8d1b36006c0c985770bba371c2488849085e00d46349348807f000404291fd0042117c01f854d02ea09a423d8005100e20144078fd70f221fac79a878724a2047408f80db024e15dc10081ff151e) (q (ReplayFast.packedGroup 6 0xabc1408483028e1df2021c41f0bc611a4093805f008604ea02fc1450219016e046801700a2003c02f82c7017e156c030805b0836107c066846d0b42129c14684a300fa060c0c684990dca28fc8948a4480fb00b496f807d035d017e18480510122068c08a841b083e017c08b80a90341045e23685a1248a0a3464c865100960c8c643855b024217bc2f6905b0d7204bc2e74115a3c2089c0c140918612016c20d841f00be129c13984a3034243cc0dd405f88fe328c093405ba3c2060c00dc3a7018100661498f4108da168454b400f802e006c02d80d502ca11a4229802d022a045c23685a1238a003c00c808b04ea024411b805f220902460278090822f013c09d41158ab204542368387238904560b282c72522013409540d5858e023402880bf019a10b404691d70346063c1f7821113d5033623f811500fb04240ba936b22ee098a02dcc9b083e478402d8165019a02442ac807c819b107c23280c524d205f408b875514662a1a048c45304a501f620f8465005a01d49a4808509221b6c1ff87f10fd21fcc4288f350fea066c3a880930ce2102c92382950592129430282a70c11016e16380d501d1013e11c80c08037006c1848017009e06e408f845308da016c2ac802704ce030202dc02d00a2023405f81a11f6a1d543b986c9238a016c09b404fa18203342f1847f027600ee0628149180d006e00b841f0612114c00d81b923c206840b2903501ea096c20f8f630fd23cd40b2855908a6009c01cc04f202d006e20f846523c2430422986bf007603a406081630aee09f404840178036005c0e9402784ba4d242f782c0802f006c01380fb002e04b401c810f09320304152807f01d61d549ab4039804e006c01c8107002e04b422981650ab240d4075804d027e031408b814f01810136229902903e2021201cc01b004e005c0968039011a065c05f8fb50eaa40c47eb87730fd6467c103810f02c6114c28a808901d609d42bb8a8f0c12124436d93d6804f006c00b812d08ca009c08390c1021e075409f804382a205f406985fd11c9009e0968027021e12640ab86bf01d6042c0218a8e804f05d40da84530ee60924103401b802e013401e801b004e06cc0e38157039600e48e74027807a005c03e802701d204040c1410d8256040615280c0804f01f401e80c102aa009c15280f504f60402013c0c102aa06ec013810187ae030437f83ef04c22b02054c1bb0a92091a03ec03d00fa060c06086ed09c20d0409c407d80fa047c0938097866a030203ed043052601f479e875b0f6232f4060407d837605d404b919e803700f400d81cb038e00e403e81d1007a071c0e0808d02ea3ed43aa87730d9205fc0b180c1029605541eb831315164224080407d818205540e080c108c2153c086801e803701f401e80c10036073407480c1062615dc012803d011a08440c686e70152213442787932072446c1d283a103b6032c1b38015253e4f020e6c03d07de0de408080c102aa00f40468175031e2b4c18c8a8c820303040aa8025011a058c278934f04ca005494f81751519035606083bf0422089203ec257004a00f41f785f103ca0a14841810d20824d3c8438f91003e4da4570404d93b61afc02681b303a2126405c90c7039a071c08081570182072418982970759013605c90c70dfe0304130855b00c2291200bc01723fa074c07585770bc603ec13c810b009a0cdc087404d8be211b4229925905ea04fc06084df018a05f40a780a90fae04a2013c1bb04f2036a00dc27b003603d200bc46d004e074c00b810f20860af415c804d040615bc7fd8255084a0cf2026c49921de33d4060404390464692013c46d00860c0c2038217004e01f4257804d0be20af406a8ffe84d702e4087426981820a9406c4267847204da12dc13701ea096c93442618dce1bb40d7425f807a03ea12ec4f10499096e7e28f6284a740d40b8424b87be1b9440f40cd82c60332124c1630075091e1b08136848b0a7423583d704f605d498f40678ffe019a120d14d027d08fe2bb8a8f04fa10e211ec5eb05120b742714233a7621bb45eb4231a0be05fa081c27d020508be23483dc80cf11ac033418782b6061a0e2c28303890436014810c80d717d403541c38afa179a0c8c455038504be097819080971944025422b81ea43fc075416182c6030417e814b88a60c7434d86a1235d01560cb816b02960154701816080171d843c8800a845308dc89c4221846e03a210fd03501d5086e87f875b10ba0664298887e8003000419f42118002084210bc00115f108560008e7e840f00049c4420580023332101c001178908060008f1683ff00045e341fb800230420f9c001198d07b60008cc28183000406041e3800239ba0f0c00117e9077e0008c5883b3000461b41d780022fda0e9c0011ad107460008ea48397000478041c980023c620e3c0011cd907060008ece837b000476841bb80023b320dcc00118f506ce0008f108363000466041af80023c520d6c0011ad506ae0008f128353000478d41a18002392a0c6c0011ce1060e0008e6a830300046c2417f800238aa0bcc0011c5905c60008dfe82a70004714414d800238ba09fc0011a2d04ee0008e20826f0004705413380023c0a096c0011ab904ae0008e98824f000477f411f80023b0a08ac0011e09043e0008d66821700046b641078002) (ReplayFast.packedGroup 6 0x51c091800f040207ac04680b903820a741eb832700aa023c16f854315a210ac1704041806e01f4007804103660804229802900fe071c142934f02fe025c02d80ad038202d40e9409780fa010401b81b3050a00a49a7817f08a640d40a3911080ff01f4020803724c206ca020c0971ee600a4007808d008202ec0674041801e3dcc04680410bd6115403f40419ee602dc02040978052003c0468097017a033a04bc29100524d3c89a81651ee611540468219017d024e33685f309c501f601b808d001e035c0e880d101b6114c03e8559216a03ac027817109e240a48d185eb049a127c24e86f501da11cc33c80470c1e2ca203ec00f01b203a40ba807d01ea03cc3ac878501d2030417d80ec80fb03a40ba91bd01d64dac07687590f0a0bec06040638212037a02fc3c904120b12028c70b00bd00e62ee90c8806f014401b80a100710146089849900c600dc01c80bb00a2003c27c80c10626056c140807d02fe057c8ee8083087e00440a183c703921bfc38586e9159501f60be821302ed018e01b80390226030405d805108d6018c377828b028a3da4118821509c205fc220841b02fa03143dd81d3005a01f2031c0370072044c05d918b03a100e601c81a309c201442358063006a23943bb877b0eb2024c8318106812700dc02891bd0616071a031c039006e13e4031816726f5018e6518549048200e60608039021a018a036c1e5012d018e01b815900da328c01b828100a211ac03a806280db0b1c18491bd03e601b2031c1d309c2152422a81888073030401b805108d601d401c81c700c60fa40c6406390421fb412c90ee807313842ee8062806f00dc01c80f5012606840ba80c101463ed400183148147056c3ac878505da05ea01cc0370126068401c8ca301f6003c27c808d008100de01c80930182003c046803700ba014407c80e8806f024c06080370162063201bc051053a00dc3c987af262900de18983d702b209dc028829d08d64c5498f87ad0f5605ac0b9816f0faa3cd43ff83a5073e2b5408d86e306020dc400280370f9a07f411a878a807303040498039038201442ee81a1256e0acc40e40398072212479a80a300b6071a051c0510bba028a01cc051001e03e401c409381820144007808d007a044c049829d022a074c87f8755172a1fac0bf815f06fe074401480f704ea022c22081e521de43b49c340f780a243fc3aa87eb21c608b407b411580a2024c14e803d01820454016815b172a04fc0af913501d644d422a82890bd64a4c08bd0e92296187a08ac09308aa0304144805115aa1d54235807509c2056c190409382260304028846b00ea097c0e0815b005a1154270826702be0b0c049875505120c82089c0c1021b01442ee82b3103a0eba051c07522f1018e8da83ae80a3003c03180d901460804060805103c604340bc815f22c606f467881ad046e056c14480a784ee029a028c00f0146080403180d902ea15240ac8051037a0f5c13b92d10f061e043ea8f3506b62a02028c00f014608048de80508147003c134806388d2018a04bc2510416083c187856f1889018e10a811300c6003c0868179028a078c06083a71946106c05181ac80c717dc007810d02f213e404681bd012e078c0af828503ca40d406084410dda09ec84190ed154e018c8204113801e04340bc80750402115489a829109c2051c0af80c103c6328c0ba8549035a02d40de905906421e0a086c00f02fa14342a381a881ab29ec7fd904102621a7c9a28f9b0e022764517819d13ed033613e8b0c815341441da867880db10ac0128281017201b2048c28908aa3f948a780890026071405f407f954a02fa020d1bd008101f63be81290526412a02fc02d053a4b8a02ec029019d016e00780f30401014665181ac809700f40d6404383da026c06d8277046e01743a787b120e900e60f193b1038d009e81c821d2081006e9d883d72791005e1f78211140d003e02c8017001e006c01681c90072072c23684250b42129c2518027036613842a385f1045e030440e83e8804f33140f9855908a6009c0214039801e005c0e4841f007206cc270854708c6030201cc017001e00e4021c04f02fd00e62298017001e006c0b28559083e010c0e481c1198a07cc0139349010a124436d804b080615bc02887471e6a00e2028c00f002e006c02181c1005a491c970822d1ff60742025c41f08d200b43f887e90fe6204479a87f50ea23074049840b248e14ac29b82cd0e6d010e2348cc503e6194486081b30086072c23685a1009607d4643817f0bb605440894043883e010c0d984e113ca1fa479a87f5183a102c060852b08c5010e13f8c2f047205fa00dccc500a2071c9b591e119461d541a6841f03661dcc364817f01aa09cc0e040198aaa092a007c05b001e005c0218019003630f4234802d072e036a00cc469005a014420f805f083611a424c801900fa11b42d08f41152e0a4c2b08093029a1d5481882b680fb04ec6f88e8680331264163815f01821bfc8a281dd02b609ec03f8aa70eaa0a1404980190255017e20f841b005a06bc093846d0b423d0454b829301261d6c3d880c104f61cfa021c05b001e005c1848051008606e40dd849902f61b9415b8b2b1042106c08887ed08da16848e28f4121de2a3c9228a970ade03d4866925a808700b402181d50036054c06284eb0be2))) (q (ReplayFast.packedGroup 6 0x15c04d823702e100460ab814902a5003e0058094801b09f4765400b802600dc006801f0306003c0128029021e036c2bb800a801f003401b8013001e06ac2ee8469003e060c9ea815302ea07b40d880750022110401a81bb002a051c03d80810072079484190db21d60f1c0988135052627e40118a8100561d543e18b5d0a4e27bc4f88f31097a03fc084810f0972090c03840398182004c01b80db000215dc13e80e6802b00dc006801f0306004c01a81bb02ea00e406d8577002a020c135800b8016030201cc037001a007c0c18035037605d4536810f26d61d643c280c105f606ba01ac037001e06ac02280c08023003401b800f0356007c0c181750022022c00a80db0516030402281ba802b004c00780370356067c14081ba8023003401b8013001e06ac00f8183018201140dd801101b615dc0058f55021d004601b800d003e060c00781ab018201140dd8147016a011c087400d8026114c00f800f0022009400a81e30bba030401a8163269e026413a800d0422010200ac1750022004c00f8469001e03040aa8039023208144ed81bd07ae09ec98f8293002a05e49ea888b25e61d7c3c787d30206036200ac0c10026003c4ed81bd04f60f5c0aa802508a602340b184f125aa4d3c81a826501b2052c00a83131516327c01d4039818205d40088013003e11a42ee93d5007201144ed8453026e4f9407a4045848a004a01cc01313b600e40cf81368073030413e81eb25aa052c108802d87de00ea008c01308a6007c234800f002200b40d681070bba4f5409f8163187200e4075402d803e003c02281e302124dac3aa87590ee61fac3c286c9005901160098453003e003c2ee8045031a1c2c06080350dce058c61c80e902960c4c13e823f09220a049eb8fa9161d00d623481a3006a032c069404580261774234810926d64f543aa87590fd61e14016c0c102ea004c0aa82ed034e150c229814d02c64d2461c8491151e03b2008c01f0026003c04680bf0022475c060802d04ce08e40bc8245006900b6009800f035a041c12280fa8023007c009800f005200440d6810701f603ac0ba819e802300a400f800f005a00440de81e301b20424114936a802300b401480130bba4424008813718da05c2008c0290022007c04680bf001e058c0228ee117c6017c74e83c5032a03f402581a101ea04240b0404b8026086c14e8a1280730a04060814b07e1007e01c804b009a00b400f8013001e013c0de90a1026d013e860804a809b42d486080fa8097007c2348013001e00dc0d581530bba05f4060814f01a500e600f8013001e00dc163803d007206ac087815309d6066201cc2c7007a004c00f845302ca156401c804b18da066406084df1d1e019a025c2c7007a11a40098075027e13ac64b821e8073003c163801f0096013c0bc401f8026003c2fb815f00d600f432a8039003e014422985592052468c24886db00f2013481a80d880f300f402884530026064c03380c080a3004c007803700a101ae009800f0bee00dc6178145035606bc06d870b00f201ac33082810e32030437f827d166101e6617801304c20302035c03701b6004c2fb828101821bfc18e8001019900e6184801308d217dc01b825f037605ec01684530ab240a48d1849d093e1b6c01c8fdf22f6050201cc013001e06f42ee8037037606e43aa875b1fae2174302803904ea0a4c03580a880a306ac08785dd00a1019e009827b206a004c00780d904563f649d040659dde0302005c01304fa04249b5800b0ea901060098c5100ce1eaa01dc15506262ab403c8b02803b045c5774013808200ec0098037003a10640d74047831606ba00ec037002600740c1800f035606ec0798013006e06ec00781ab053a00740c1875b0f624c54060401d81420a240078037002606ac0f5808d037600f414e810f046e030402a800104ee2bf41118aee80271154007808d003a011c14485eb1402459c0448fe7229e004c05f826d1fe60b1419c855900fa450481480650386169203ec5590bd60a248b3801314021154049908724a5016e1f78aac808f07ac02a8289008e03040b18165003a0234189807d026e068c02d407d81820c4c0f58055008e058c0b2801d02d601f41f7821115b901f6046818e80b709dc1eb8ad11c062c0a02ad14b21d20642023c16302ca051c00e800f03c6068477d8034803b3bac00e804702c600d406091bd0472041a023c01d1dd60634023828f08aa02241b2801316450076046805503d6030418980c102c60a3c22a800f011a4af40e2801d03d2016c0c883cd229647dc0598661020a0ddc0ba8adf15a20e5456e405b858e0c2477591bd0dee1bd428785170a320cac02d867906760ca409091ec80b7123c256847280ab03040aa8313051e3bac22a81eb06ca0224009809102960f9c1728ab08077003c100804100760a040e080c1053a015401e81c700b610f43ad405580760a040e0800f040201041bf81d2807700dc0d9804103d6023401d817f02c64d3c00880251dc21c0c0e9837300aa071c08491d502c101560078201006e06cc0208c2f00f900ee01b81b3001e08040208055004a074c01d81c7218201f61bf81c0807700ec0e94055806e06cc062800f040211ac2298041010e32b4060814702ca0c4c0e3805503a646b48c88fb280ab00dc0d98165038e05ac02080c10626) (q (ReplayFast.packedGroup 6 0x3c229800a800700240108007001e05942298003001a08dc81a8036801b001c007816508a640d401b80090042016401380030aee09e461e8c9b083600b47a0846d0b422a5c14982d301821eb43c8800c8013001c860800e800f00940028059004e001c3f78f650061001e0018005006a001c01b90ef0ade12644f286eb083600b443d90cd0739001e00280591546009a002c0070079000e00f802a80030004060800910a617ac14482ad071601540018197000a0f5c00882dd210e0fbc00b8a19073228ba008c3d7002600440db817080230f5c009823704ee065c189803b01562bba002c01301ea04dc3e093cd0ebd000e144800903ce0ab42f58a0110a600040608455000602bc0d2815d037e022416e81ef01e208f400a814704e20aec2b785bf0cce19bc75c836713c616ec2de84dd0a8600440028023093206ea008c1711532036a002c23704ee27ea001c0c100aa002415682890bd6214c22a81a1020e03a401c831304ee0074674821116050006060800908aa061400c801b00521b6c00081a103b2060c270849902b6141c41288210f2e1d8c429809b002a00bc00880e8800300240c28455000600640608013003606ec1eb81ed0012061422a809b006600bc06d8001008e001413b80e480530a24014402f8072000c017403984420682014c1910b0a00a2019c01b003200240c280c1030606ec0848042805f036c11b81ba8053006c00c8009030a03042ad806107de01540e7401b855a002200cc009055a00240c2823a8013001c02c803c800f001c01380190036001c01386230012017401b4009800e009c144801b0042007c015823703d60024014803f02be03040ad80a68053030400380270036007c010802b046e07ac00484550c4609dc18985eb003a1264876817703b600ba00dc007004e1154147801b017646148ee401b800e009c00cc45500150026003802708aa003c0048eeb001500260078007004e115400f802b006a01043118021001200dc11b800b0ab200649a480850bd6030424e849f0dea09dc18982890152088c00e4019800e009c00c84550016010403e4019800e009c22a81650015002600f8f3e800f001c0108009093203040ad80188013002401b800f08a6495c00540078036003c00480370052051401c8499000d00a600d800f007e054427280c5001200dc14580c10dda126401981f701c1006e00480370052114c85e800a801300240108101001e114c860800b801600e2004c11d003600e4007855902ca114c00f802b046e09e42ee8193024a1244004920e8037065c00d800f08a6002a00dc01f005608dc13c801b018100ce0a8832e804704dc0888b090375004e011802b002a004c075803301f6114c40140338026008c07581ff00560b1c04d809c80331384119401383d6008c01580130032015404e40198046004c07d83d704ee0c4c0aa8019032e00cc09f804505122c0c7e6816d1c8e2b42022c09d005500ce0b1805a8027008c009401980460052005c00b02aa0302005c003001e002c0f5801f0056042400c8163018205840a5831327be04841af8aad07b6009200cc01f0056042401f86c91e661e040b681a70a9e0092005c037001600fc06280c10196007c0158109031e1b240b687751e661d8c3c08fb3189e0f5c1c6802105160114531400b8052007c9a791d7051602fa001c003093213e400f80150212055c060800b006e00a4142808700da02fa005c4f9003e00540848157062600141528c4500424214013400789f2007c00a810902ae002c01984e10a92467c1a5881d10421d8c060806301c60c4c00380c70d1a314c8bc4003800613e415f801502ae126408484e10a92467c1a5881d104215bc3b18ff100c6038c00380c722f204f45f5868d01820c4c0ef8c52802309dc0c3400389f2000c0088019003e00b43da80148033016409e401182661ed401e84f9057e0052001c01109f2006401e8003050e0052001c03d009211bc24c8157021213842a4918d069620842b7874b0ec6018c0718003061e31cc02b8169045a07e405280d9041a495200cc059027a13e400f80150212016401380350932055c139802100320092008c04b093200fc27c82ad0021012e2a4816d0a190016189815504ee08dc084804701c607f43b280050e9a015a023c1090f2a1e5c3b2874f01ba000c02b404580520794077835902420d8c815400b80160782020c00b03ad00fe0058180807b002c06440398016030a01bc00b013d00d600580768067002c039402d801601ba015c00b00a5009e005803e804b002c019402180160082011c2bf003f002c019800b004600fc01280c10016007c01e80c3004e027c2bb8eee804f002c00f803d01860554373802104f60f7c7fd856f0c12009c42740258016008c01f801f007a030c12b809f0aee01940194023801600948ae801f004200f406180c107ae0164067809f00aa09dc016401f8016007c04f91bd007e030415289db0129007e00580bd012a46f401f80c10dda29b405c824f003e065c06a8166803f002c86380c2802b002c029813d001607fc029809b021e03ac00980fb018202c4085401380160ab4029401180160604009800b0302027400581810022065c034813f0212037c3b18821233d004e008918d103a3ccc36481fb026e20843a581970006027403482070212) (ReplayFast.packedGroup 0 0x204f40028003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38836 : (runProg 6 (evenMask 217) (s38836,get4 s38836 0) p38836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h34 h38 h47 h56 h70 h74 h85 h94 h104 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38836 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3668,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z908 u2 2),(R Z4788 u8 8),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),Z6159,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7314,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u70 Z293 70),Z3879,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u85 (R u70 Z1124 70) 85),Z5028,(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u57 Z2070 57),Z6471,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2949 57),Z7503,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5431,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2350 u38 38),Z6739,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3209 u94 94),(R Z7773 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u47 Z744 47),Z4572,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1505,(R Z5770 u56 56),Z1505,Z1505⟩,⟨Z2574,(R Z7057 u94 94),Z2574,Z2574⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3745,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),(R Z4838 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1825,Z6296,Z1825,Z1825⟩,⟨Z2805,(R Z7362 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z336,(R Z4004 u8 8),Z336,Z336⟩,⟨Z1168,Z5092,Z1168,Z1168⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z6512 u94 94),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2982 121),(R Z7538 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4332,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1378 91),(R Z5469 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2379,Z6779,Z2379,Z2379⟩,⟨Z3265,(R Z7842 u128 128),Z3265,Z3265⟩⟩,⟨⟨Z789,Z4640,Z789,Z789⟩,⟨Z1522,Z5966,Z1522,Z1522⟩,⟨(R u116 Z2626 116),(R Z7084 u94 94),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1014 u52 52),(R (R Z4885 u8 8) u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1892 101),Z6342,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,Z7408,Z2853,Z2853⟩⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,⟨Z1193,Z5146,Z1193,Z1193⟩,⟨(R u108 Z2260 108),(R Z6606 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3112 57),(R (R Z7642 u94 94) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4428,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z5599,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2408 47),(R Z6805 u128 128),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3327⟩,⟨⟨Z816,Z4700,Z816,Z816⟩,⟨(R u91 Z1586 91),Z5994,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2687 116),(R Z7122 u94 94),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3575⟩⟩,⟨⟨⟨Z174,Z3833,Z174,Z174⟩,⟨(R u85 Z1070 85),Z4920,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6379,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u121 Z2931 121),(R Z7453 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4165,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1235,Z5258,Z1235,Z1235⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6665,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3167,(R (R Z7697 u94 94) u104 104),Z3167,Z3167⟩⟩,⟨⟨Z701,Z4508,Z701,Z701⟩,⟨(R u91 Z1427 91),Z5661,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2497 57),Z6853,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3413⟩,⟨⟨(R Z852 u21 21),(R Z4755 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1627,(R Z6027 u128 128),Z1627,Z1627⟩,⟨(R u37 Z2712 37),Z7170,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z927,(R Z4803 u8 8),Z927,Z927⟩,⟨Z1773,Z6238,Z1773,Z1773⟩,⟨(R (R Z2779 u38 38) u56 56),Z7334,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),Z3886,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z5059,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u121 Z2102 121),Z6486,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),Z7510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4276,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5437,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2355 u38 38),Z6746,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u47 Z3214 47),Z7785,(R u47 Z3214 47),(R u47 Z3214 47)⟩⟩,⟨⟨Z758,Z4588,Z758,Z758⟩,⟨Z1509,(R Z5798 u56 56),Z1509,Z1509⟩,⟨Z2585,Z7065,Z2585,Z2585⟩,Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3750,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z980 91),(R Z4853 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1854 116),Z6304,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2824,(R Z7371 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z350 u69 69),(R Z4024 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1174 u21 21),Z5104,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u47 Z2188 47),(R Z6524 u94 94),(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7545 u104 104) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z640,(R Z4356 u56 56),Z640,Z640⟩,⟨(R u91 Z1382 91),Z5497,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2388 47),(R Z6785 u104 104),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3271⟩,⟨⟨(R Z801 u8 8),Z4656,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1554 27),Z5973,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,Z7092,Z2639,Z2639⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1022 116),(R Z4892 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1898 101),Z6356,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2857,Z7425,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z421 1),(R Z4108 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1202,(R Z5189 u56 56),Z1202,Z1202⟩,⟨(R u108 Z2264 108),(R Z6621 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),Z7658,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4448,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1399 27),Z5606,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2439 47),Z6823,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3352⟩,⟨⟨Z820,(R Z4716 u56 56),Z820,Z820⟩,⟨(R u91 Z1596 91),Z6006,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2691 116),(R Z7137 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3589⟩⟩,⟨⟨⟨Z186,Z3841,Z186,Z186⟩,⟨(R u85 Z1083 85),(R Z4933 u56 56),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6394,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u121 Z2936 121),(R Z7460 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4180,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1241,(R Z5294 u56 56),Z1241,Z1241⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z6670 u128 128),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨Z3174,(R (R Z7704 u94 94) u128 128),Z3174,Z3174⟩⟩,⟨⟨Z724,Z4528,Z724,Z724⟩,⟨Z1450,Z5710,Z1450,Z1450⟩,⟨(R u121 Z2525 121),(R Z6860 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3425⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4771 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1653 u94 94),Z6122,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u101 Z2734 101),Z7295,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R Z4815 u8 8),Z933,Z933⟩,⟨Z1812,(R Z6264 u104 104),Z1812,Z1812⟩,⟨Z2792,Z7341,Z2792,Z2792⟩⟩,⟨⟨(R Z322 u8 8),Z3934,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u70 Z1140 70),(R Z5069 u56 56),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2117,(R Z6492 u128 128),Z2117,Z2117⟩,⟨(R u121 Z2974 121),(R Z7516 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4292,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u10 Z1321 10),Z5443,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2367,Z6767,Z2367,Z2367⟩,⟨(R u47 Z3225 47),(R Z7805 u104 104),(R u47 Z3225 47),(R u47 Z3225 47)⟩⟩,⟨⟨(R Z773 u111 111),Z4604,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1513,(R Z5848 u56 56),Z1513,Z1513⟩,⟨Z2613,(R Z7071 u94 94),Z2613,Z2613⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,(R Z4858 u8 8),Z992,Z992⟩,⟨(R u37 Z1881 37),Z6315,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2831 u56 56),Z7385,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u70 Z382 70),(R Z4040 u8 8),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1182,(R Z5123 u56 56),Z1182,Z1182⟩,⟨(R Z2222 u111 111),(R (R Z6532 u94 94) u128 128),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7564,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z647,Z4384,Z647,Z647⟩,⟨(R u91 Z1387 91),Z5508,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2394 47),(R Z6792 u128 128),(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3280⟩,⟨⟨Z807,Z4668,Z807,Z807⟩,⟨(R u27 Z1564 27),Z5981,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2677 116),Z7109,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨(R u116 Z1028 116),(R Z4901 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1939 101),Z6366,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u116 Z2892 116),Z7432,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u10 Z463 10),Z4124,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1222 u8 8),Z5209,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2268 108),(R (R Z6625 u104 104) u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),(R Z7665 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4468,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1403 27),(R Z5634 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2449,(R Z6830 u94 94),Z2449,Z2449⟩,Z3359⟩,⟨⟨Z825,Z4732,Z825,Z825⟩,⟨Z1614,Z6019,Z1614,Z1614⟩,⟨(R u116 Z2695 116),(R Z7144 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3595⟩⟩,⟨⟨⟨Z192,Z3860,Z192,Z192⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4980,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z2000 101),(R Z6450 u94 94),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2941 121),(R (R Z7467 u104 104) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4212,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1245,Z5316,Z1245,Z1245⟩,⟨(R u101 Z2311 101),Z6704,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3181,(R (R (R Z7711 u94 94) u104 104) u128 128),Z3181,Z3181⟩⟩,⟨⟨(R u47 Z731 47),Z4544,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R Z1473 u21 21),Z5736,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u34 Z2547 34),Z6872,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3441⟩,⟨⟨Z888,(R Z4777 u8 8),Z888,Z888⟩,⟨(R Z1657 u128 128),(R Z6137 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7301,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z938 27),(R Z4827 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1817,Z6285,Z1817,Z1817⟩,⟨Z2801,(R Z7347 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z331,(R Z3988 u8 8),Z331,Z331⟩,⟨Z1156,Z5083,Z1156,Z1156⟩,⟨(R u34 (R u10 Z2135 10) 34),(R (R Z6502 u94 94) u104 104),(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,⟨(R u121 Z2978 121),(R Z7531 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z608,Z4312,Z608,Z608⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5460 u56 56),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2374,Z6773,Z2374,Z2374⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7816 u104 104) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z778,Z4620,Z778,Z778⟩,⟨Z1518,(R Z5870 u56 56),Z1518,Z1518⟩,⟨(R Z2619 u52 52),Z7079,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3776,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1003,(R (R Z4864 u8 8) u56 56),Z1003,Z1003⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6326,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2841,(R Z7400 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u70 Z391 70),Z4060,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u85 Z1187 85),Z5139,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2254 108),Z6580,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7635 u94 94) u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z656,(R Z4408 u56 56),Z656,Z656⟩,⟨(R u91 Z1391 91),(R Z5583 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2403 47),(R Z6798 u104 104),(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R Z3289 u56 56)⟩,⟨⟨Z811,Z4684,Z811,Z811⟩,⟨(R u27 Z1571 27),(R Z5985 u94 94),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2682 116),Z7116,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3822,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u116 Z1033 116),Z4908,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1959 37),(R Z6371 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2916 57),(R Z7438 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u10 Z475 10),Z4148,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5218 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2273 108),Z6661,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3155,(R Z7677 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z687,Z4488,Z687,Z687⟩,⟨(R u91 Z1423 91),(R Z5649 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2474 108),(R Z6837 u94 94),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3386⟩,⟨⟨Z829,(R Z4749 u8 8),Z829,Z829⟩,⟨Z1621,Z6023,Z1621,Z1621⟩,⟨(R u116 Z2699 116),(R (R Z7151 u104 104) u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3866,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1108,Z5003,Z1108,Z1108⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6462 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),Z7486,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4232,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1250,Z5371,Z1250,Z1250⟩,⟨Z2329,Z6733,Z2329,Z2329⟩,⟨(R Z3205 u128 128),(R Z7730 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z735,Z4560,Z735,Z735⟩,⟨Z1501,(R Z5749 u56 56),Z1501,Z1501⟩,⟨(R u34 Z2561 34),(R Z6883 u128 128),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3447⟩,⟨⟨Z898,(R Z4783 u8 8),Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6145,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2758,Z7308,Z2758,Z2758⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z909 u2 2),(R (R Z4795 u8 8) u56 56),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u34 (R (R Z1736 u2 2) u33 33) 34),(R Z6166 u128 128),(R u34 (R (R Z1736 u2 2) u33 33) 34),(R u34 (R (R Z1736 u2 2) u33 33) 34)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7317,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),Z3881,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R u85 Z1125 85),(R Z5038 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2086 u33 33),Z6482,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2950 57),(R Z7504 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z566 10),Z4256,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5432,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2351 u38 38),(R Z6740 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7774 u104 104),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z751,(R Z4576 u56 56),Z751,Z751⟩,⟨Z1506,Z5773,Z1506,Z1506⟩,⟨(R u116 Z2578 116),Z7059,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3470⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3746,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z967 91),(R Z4847 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z1831 34),Z6301,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2806,Z7367,Z2806,Z2806⟩⟩,⟨⟨(R Z347 u69 69),(R Z4008 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1169 u21 21),Z5093,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2170,(R Z6521 u94 94),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7540 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,Z4336,Z618,Z618⟩,⟨(R u91 Z1379 91),Z5479,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2380,Z6781,Z2380,Z2380⟩,⟨Z3267,(R Z7852 u128 128),Z3267,Z3267⟩⟩,⟨⟨Z796,Z4644,Z796,Z796⟩,⟨Z1524,Z5967,Z1524,Z1524⟩,⟨(R u116 Z2627 116),Z7086,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,(R Z4886 u8 8),Z1016,Z1016⟩,⟨(R u101 Z1894 101),Z6343,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2854,Z7409,Z2854,Z2854⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4088,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1194,Z5147,Z1194,Z1194⟩,⟨(R u108 Z2261 108),(R Z6608 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3116 57),(R Z7652 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4432,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),Z5601,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2435,(R Z6818 u94 94),Z2435,Z2435⟩,Z3337⟩,⟨⟨Z817,Z4704,Z817,Z817⟩,⟨(R u91 Z1590 91),Z5996,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2688 116),(R Z7125 u94 94),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3577⟩⟩,⟨⟨⟨Z180,Z3835,Z180,Z180⟩,⟨(R u85 Z1072 85),Z4922,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1970 37),Z6380,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2933 121),Z7455,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4168,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1236,Z5261,Z1236,Z1236⟩,⟨(R u37 Z2281 37),Z6666,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3168,(R Z7699 u94 94),Z3168,Z3168⟩⟩,⟨⟨(R u70 Z706 70),Z4516,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1428 91),(R Z5689 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2499 57),Z6854,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3415⟩,⟨⟨(R u65 Z859 65),(R Z4759 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1629,Z6110,Z1629,Z1629⟩,⟨(R u37 Z2714 37),(R Z7171 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,(R Z4807 u8 8),Z930,Z930⟩,⟨(R Z1787 u33 33),Z6246,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2781,(R Z7335 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z3890,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u70 Z1133 70),Z5060,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u121 Z2106 121),(R Z6489 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),(R Z7511 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z577 10),Z4280,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5439 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2358,(R Z6747 u128 128),Z2358,Z2358⟩,⟨(R u47 Z3219 47),(R Z7786 u128 128),(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z764,Z4592,Z764,Z764⟩,⟨Z1510,(R Z5819 u56 56),Z1510,Z1510⟩,⟨(R Z2592 u98 98),Z7066,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3483⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨Z985,(R (R Z4855 u8 8) u56 56),Z985,Z985⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6306 u94 94),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2827 u56 56),(R Z7374 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z352 u69 69),(R Z4028 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1176 85),Z5115,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2194 u44 44),(R Z6525 u94 94),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7554,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z642,Z4360,Z642,Z642⟩,⟨(R u91 Z1383 91),(R Z5503 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2389 47),Z6787,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3274⟩,⟨⟨(R Z802 u8 8),(R Z4657 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1558 27),Z5974,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2646,Z7093,Z2646,Z2646⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1025 116),(R Z4893 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1899 101),(R Z6358 u94 94),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2858,(R Z7426 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1203,Z5192,Z1203,Z1203⟩,⟨(R u108 Z2265 108),(R Z6622 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),(R Z7659 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z674,(R Z4456 u56 56),Z674,Z674⟩,⟨(R u27 Z1400 27),Z5607,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2443 47),Z6826,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3353⟩,⟨⟨Z821,(R Z4720 u56 56),Z821,Z821⟩,⟨(R u91 Z1597 91),Z6008,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2692 116),Z7139,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3591⟩⟩,⟨⟨⟨Z189,Z3854,Z189,Z189⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4946,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z6396,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2937 121),(R Z7462 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4184,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1242,Z5297,Z1242,Z1242⟩,⟨(R u47 (R u37 Z2291 37) 47),(R Z6672 u128 128),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3175,(R (R Z7706 u94 94) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z726,Z4532,Z726,Z726⟩,⟨Z1457,(R Z5713 u56 56),Z1457,Z1457⟩,⟨(R u121 Z2529 121),(R Z6861 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3432⟩,⟨⟨Z883,(R Z4773 u8 8),Z883,Z883⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6126 u94 94),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7296 u94 94),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,(R Z4818 u8 8),Z934,Z934⟩,⟨Z1813,Z6270,Z1813,Z1813⟩,⟨Z2794,(R Z7342 u128 128),Z2794,Z2794⟩⟩,⟨⟨(R Z323 u8 8),(R Z3976 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨(R u34 Z2122 34),(R Z6498 u94 94),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2975 121),(R Z7519 u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z596,(R Z4300 u56 56),Z596,Z596⟩,⟨(R u10 Z1324 10),Z5452,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2368,(R Z6768 u94 94),Z2368,Z2368⟩,⟨(R u47 Z3227 47),(R Z7806 u104 104),(R u47 Z3227 47),(R u47 Z3227 47)⟩⟩,⟨⟨(R Z774 u111 111),(R Z4608 u56 56),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1514,(R Z5849 u56 56),Z1514,Z1514⟩,⟨(R Z2615 u52 52),Z7073,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3757,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z995,(R Z4859 u8 8),Z995,Z995⟩,⟨(R u37 Z1885 37),Z6316,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2837,Z7386,Z2837,Z2837⟩⟩,⟨⟨Z384,(R Z4044 u8 8),Z384,Z384⟩,⟨Z1183,Z5126,Z1183,Z1183⟩,⟨(R u108 Z2250 108),(R Z6570 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,(R Z7565 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z648,Z4388,Z648,Z648⟩,⟨(R u91 Z1388 91),Z5529,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2395 47),Z6794,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3283⟩,⟨⟨Z808,Z4672,Z808,Z808⟩,⟨(R u27 Z1565 27),Z5982,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2678 116),(R Z7110 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3551⟩⟩,⟨⟨⟨Z149,Z3817,Z149,Z149⟩,⟨Z1029,(R Z4902 u8 8),Z1029,Z1029⟩,⟨(R u101 (R u70 Z1940 70) 101),Z6367,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨(R u116 Z2898 116),(R Z7433 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u10 Z465 10),Z4128,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5211,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2269 108),(R (R Z6626 u104 104) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3144 121),(R (R Z7666 u104 104) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z681,Z4472,Z681,Z681⟩,⟨(R u27 Z1404 27),Z5636,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2450,(R (R Z6831 u94 94) u104 104),Z2450,Z2450⟩,Z3382⟩,⟨⟨Z826,(R Z4734 u8 8),Z826,Z826⟩,⟨Z1615,Z6020,Z1615,Z1615⟩,⟨(R u116 Z2696 116),(R Z7146 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3598⟩⟩,⟨⟨⟨Z193,Z3861,Z193,Z193⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4981,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z2009 u104 104) u111 111),(R Z6451 u94 94),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R u121 Z2942 121),Z7476,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4220,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1246,Z5318,Z1246,Z1246⟩,⟨(R u101 Z2320 101),(R Z6706 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3183,(R Z7720 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z732,Z4548,Z732,Z732⟩,⟨(R u85 Z1487 85),Z5737,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u34 Z2551 34),(R Z6873 u128 128),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3443⟩,⟨⟨Z892,(R Z4778 u8 8),Z892,Z892⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6138 u104 104),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7304,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),(R Z4828 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,Z6293,Z1818,Z1818⟩,⟨Z2802,(R Z7350 u94 94),Z2802,Z2802⟩⟩,⟨⟨Z332,(R Z3992 u8 8),Z332,Z332⟩,⟨Z1157,Z5089,Z1157,Z1157⟩,⟨(R u34 (R u10 Z2137 10) 34),(R (R Z6503 u94 94) u104 104),(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,⟨(R u121 Z2979 121),Z7533,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4320,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1357 u74 74),Z5462,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2376,Z6776,Z2376,Z2376⟩,⟨(R Z3259 u128 128),(R (R Z7817 u104 104) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z780,Z4624,Z780,Z780⟩,⟨Z1519,(R Z5871 u56 56),Z1519,Z1519⟩,⟨Z2620,Z7080,Z2620,Z2620⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3780,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1006,(R Z4866 u8 8),Z1006,Z1006⟩,⟨(R u101 Z1889 101),Z6338,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2842,Z7402,Z2842,Z2842⟩⟩,⟨⟨(R u70 Z393 70),Z4064,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u85 Z1188 85),Z5141,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2255 108),Z6590,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7637 u94 94),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z660,Z4412,Z660,Z660⟩,⟨(R u91 Z1392 91),Z5587,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2404 47),Z6800,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3317⟩,⟨⟨Z812,Z4688,Z812,Z812⟩,⟨(R u91 Z1580 91),(R Z5986 u94 94),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2684 116),(R Z7117 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3823,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u116 Z1034 116),Z4910,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z6372 u104 104),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u57 Z2928 57),(R Z7441 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u10 Z478 10),Z4152,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1229,(R Z5231 u56 56),Z1229,Z1229⟩,⟨(R u108 Z2274 108),Z6662,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3158,Z7685,Z3158,Z3158⟩⟩,⟨⟨(R u10 Z690 10),Z4492,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1424 91),Z5656,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R Z6838 u94 94) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,Z3388⟩,⟨⟨Z830,(R Z4751 u8 8),Z830,Z830⟩,⟨Z1622,Z6024,Z1622,Z1622⟩,⟨Z2700,Z7160,Z2700,Z2700⟩,Z3604⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3868,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1110,(R Z5008 u56 56),Z1110,Z1110⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6464 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2946,(R Z7487 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z555 91),(R Z4240 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1251,Z5376,Z1251,Z1251⟩,⟨Z2332,Z6734,Z2332,Z2332⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7731 u94 94) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z738,Z4561,Z738,Z738⟩,⟨Z1502,Z5760,Z1502,Z1502⟩,⟨(R Z2563 u52 52),Z7053,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3449⟩,⟨⟨Z901,(R Z4784 u8 8),Z901,Z901⟩,⟨(R u34 Z1726 34),Z6147,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2760,(R Z7309 u94 94),Z2760,Z2760⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z920,(R Z4800 u8 8),Z920,Z920⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6233,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7318,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u70 (R Z295 u69 69) 70),Z3882,(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨(R u85 (R u70 Z1127 70) 85),(R Z5053 u56 56),(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨(R u121 Z2093 121),Z6484,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),Z7506,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4264,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5433,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2353 u38 38),Z6742,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,(R (R Z7775 u104 104) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z752,Z4580,Z752,Z752⟩,⟨Z1507,(R Z5784 u56 56),Z1507,Z1507⟩,⟨(R u116 Z2580 116),(R Z7060 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3747,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z971 91),(R Z4849 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6302,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2819,Z7368,Z2819,Z2819⟩⟩,⟨⟨(R Z348 u69 69),(R Z4012 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1170 u21 21),Z5096,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u47 Z2181 47),(R Z6522 u94 94),(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7543 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,Z4344,Z621,Z621⟩,⟨(R u91 Z1380 91),(R Z5490 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2381,(R Z6782 u94 94),Z2381,Z2381⟩,Z3268⟩,⟨⟨(R Z798 u8 8),Z4648,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1526,Z5970,Z1526,Z1526⟩,⟨(R u116 Z2630 116),(R Z7087 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3791,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,(R Z4887 u8 8),Z1018,Z1018⟩,⟨(R u101 Z1895 101),Z6344,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2855,(R Z7410 u128 128),Z2855,Z2855⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4096,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1199,Z5154,Z1199,Z1199⟩,⟨(R u108 Z2262 108),(R Z6618 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3117 57),Z7654,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4436,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),Z5602,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2437 47),Z6820,(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3341⟩,⟨⟨Z818,Z4708,Z818,Z818⟩,⟨(R u91 Z1591 91),(R Z5998 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2689 116),(R Z7126 u94 94),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3578⟩⟩,⟨⟨⟨Z184,Z3837,Z184,Z184⟩,⟨(R u85 Z1073 85),Z4924,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1971 37),Z6390,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2934 121),Z7458,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z512,(R Z4173 u56 56),Z512,Z512⟩,⟨Z1237,(R Z5264 u56 56),Z1237,Z1237⟩,⟨(R u37 Z2285 37),Z6667,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3172,(R Z7702 u94 94),Z3172,Z3172⟩⟩,⟨⟨(R u70 Z712 70),Z4520,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1429 91),(R Z5694 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2503 57),(R Z6855 u128 128),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3417⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4762 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1640,Z6112,Z1640,Z1640⟩,⟨(R u101 Z2729 101),(R Z7172 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3694,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨Z931,(R (R Z4809 u8 8) u56 56),Z931,Z931⟩,⟨(R Z1788 u33 33),Z6258,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2788,Z7337,Z2788,Z2788⟩⟩,⟨⟨Z300,Z3891,Z300,Z300⟩,⟨Z1134,Z5062,Z1134,Z1134⟩,⟨(R u121 Z2109 121),(R Z6490 u128 128),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2955 57),(R Z7513 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z579 10),Z4284,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5441,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,Z6764,Z2361,Z2361⟩,⟨Z3220,(R Z7795 u128 128),Z3220,Z3220⟩⟩,⟨⟨Z771,Z4596,Z771,Z771⟩,⟨Z1511,Z5829,Z1511,Z1511⟩,⟨Z2594,Z7068,Z2594,Z2594⟩,Z3486⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3754,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,(R Z4856 u8 8),Z989,Z989⟩,⟨(R u37 Z1879 37),Z6313,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2829 u56 56),(R Z7375 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4032 u8 8),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u85 Z1177 85),Z5116,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2198 108),(R Z6526 u94 94),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7555,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z643,Z4364,Z643,Z643⟩,⟨(R u91 Z1384 91),(R Z5504 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2391 47),Z6790,(R u47 Z2391 47),(R u47 Z2391 47)⟩,Z3276⟩,⟨⟨(R Z803 u8 8),(R Z4660 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1559 27),Z5975,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2674 116),(R Z7094 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1026,(R Z4896 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1901 101),(R Z6360 u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2886 116),Z7428,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,(R Z5204 u56 56),Z1206,Z1206⟩,⟨(R u108 Z2266 108),(R Z6623 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),(R Z7661 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z675,Z4460,Z675,Z675⟩,⟨(R u27 Z1401 27),Z5615,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2444 47),Z6827,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3355⟩,⟨⟨Z822,Z4724,Z822,Z822⟩,⟨(R u91 Z1598 91),Z6017,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2693 116),Z7142,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3593⟩⟩,⟨⟨⟨Z190,Z3858,Z190,Z190⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4953,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1996 101),(R Z6398 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2939 121),(R Z7465 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z534,Z4188,Z534,Z534⟩,⟨Z1243,(R Z5309 u56 56),Z1243,Z1243⟩,⟨(R u101 Z2307 101),Z6701,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3178,(R (R Z7709 u94 94) u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u47 Z728 47),Z4536,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1469 u21 21),Z5733,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2537,(R (R Z6862 u104 104) u128 128),Z2537,Z2537⟩,Z3436⟩,⟨⟨Z885,(R Z4774 u8 8),Z885,Z885⟩,⟨(R (R Z1655 u94 94) u128 128),Z6134,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u101 Z2738 101),Z7298,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4822 u8 8) u56 56),Z935,Z935⟩,⟨Z1814,Z6272,Z1814,Z1814⟩,⟨Z2797,(R Z7344 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R Z324 u8 8),(R Z3980 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1154,Z5073,Z1154,Z1154⟩,⟨(R u34 (R u10 Z2126 10) 34),(R Z6500 u94 94),(R u34 (R u10 Z2126 10) 34),(R u34 (R u10 Z2126 10) 34)⟩,⟨(R u121 Z2976 121),(R Z7520 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4304,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1329,Z5454,Z1329,Z1329⟩,⟨Z2369,Z6770,Z2369,Z2369⟩,⟨(R u47 Z3231 47),(R (R Z7807 u104 104) u128 128),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R Z775 u111 111),Z4612,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1515,(R Z5858 u56 56),Z1515,Z1515⟩,⟨(R Z2616 u52 52),(R Z7074 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1000,(R Z4861 u8 8),Z1000,Z1000⟩,⟨(R u37 Z1886 37),(R Z6318 u104 104),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2839,(R Z7397 u128 128),Z2839,Z2839⟩⟩,⟨⟨Z387,(R Z4048 u8 8),Z387,Z387⟩,⟨Z1184,Z5127,Z1184,Z1184⟩,⟨(R u108 Z2251 108),(R Z6572 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3074 u52 52),(R Z7566 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z650,Z4396,Z650,Z650⟩,⟨(R u91 Z1389 91),(R Z5538 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2398 47),(R Z6795 u94 94),(R u47 Z2398 47),(R u47 Z2398 47)⟩,(R Z3285 u56 56)⟩,⟨⟨Z809,Z4676,Z809,Z809⟩,⟨(R u27 Z1566 27),Z5983,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2679 116),Z7112,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3563⟩⟩,⟨⟨⟨Z161,Z3818,Z161,Z161⟩,⟨(R u116 Z1030 116),(R Z4903 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R u70 Z1941 70) 101),Z6368,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7435 u94 94),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z471 10),Z4129,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5212,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),(R (R Z6627 u104 104) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3149 121),Z7675,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4476,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1421 91),(R Z5639 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,(R Z6833 u94 94),Z2451,Z2451⟩,Z3384⟩,⟨⟨Z827,(R Z4737 u8 8),Z827,Z827⟩,⟨Z1618,Z6021,Z1618,Z1618⟩,⟨(R u116 Z2697 116),(R Z7149 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3599⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3862,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6452 u94 94),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2943 121),Z7477,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4224,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1247,Z5341,Z1247,Z1247⟩,⟨(R u101 Z2322 101),(R Z6710 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3192,(R Z7721 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u47 Z733 47),Z4552,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u85 Z1493 85),(R Z5747 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u34 Z2558 34),Z6881,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3445⟩,⟨⟨Z894,(R (R Z4780 u8 8) u56 56),Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6139 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7305,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),(R Z4832 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u34 Z1819 34),Z6294,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2803,(R Z7351 u94 94),Z2803,Z2803⟩⟩,⟨⟨Z334,(R Z3996 u8 8),Z334,Z334⟩,⟨Z1158,Z5090,Z1158,Z1158⟩,⟨(R u108 Z2144 108),(R (R Z6504 u94 94) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2980 121),Z7536,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4324,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1358 u74 74) u94 94),Z5463,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2377,Z6777,Z2377,Z2377⟩,⟨(R (R Z3260 u111 111) u128 128),Z7840,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z783,Z4628,Z783,Z783⟩,⟨Z1520,Z5958,Z1520,Z1520⟩,⟨(R u116 Z2621 116),(R Z7081 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3784,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1011 u52 52),(R Z4867 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1890 101),Z6340,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2850,(R Z7403 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z396,Z4072,Z396,Z396⟩,⟨(R u85 Z1189 85),Z5142,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2256 108),Z6592,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,(R Z7640 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z665 u69 69),Z4416,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),Z5596,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2406 47),Z6803,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3319⟩,⟨⟨Z813,Z4692,Z813,Z813⟩,⟨(R u91 Z1584 91),(R Z5987 u94 94),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2685 116),(R Z7119 u94 94),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3824,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u116 Z1035 116),Z4911,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1961 37),Z6377,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2929 57),(R Z7442 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4156,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1232,Z5236,Z1232,Z1232⟩,⟨(R u108 Z2275 108),Z6663,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3160,(R Z7686 u128 128),Z3160,Z3160⟩⟩,⟨⟨(R Z695 u6 6),(R Z4500 u56 56),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u91 Z1425 91),Z5657,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R Z6848 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3390⟩,⟨⟨(R u1 Z833 1),(R Z4753 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1625,(R Z6025 u128 128),Z1625,Z1625⟩,⟨(R u37 Z2703 37),Z7161,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3874,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1113,(R Z5017 u56 56),Z1113,Z1113⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6469,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),(R Z7488 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4244,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1252,Z5418,Z1252,Z1252⟩,⟨Z2345,Z6736,Z2345,Z2345⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7732 u94 94) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u47 Z739 47),Z4564,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1503,Z5767,Z1503,Z1503⟩,⟨(R u116 Z2568 116),Z7054,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3454⟩,⟨⟨(R Z904 u2 2),(R Z4786 u8 8),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z6157,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨Z2762,Z7311,Z2762,Z2762⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z924,(R Z4802 u8 8),Z924,Z924⟩,⟨Z1765,Z6235,Z1765,Z1765⟩,⟨(R Z2778 u38 38),(R Z7332 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u70 (R Z296 u69 69) 70),Z3883,(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨(R u85 Z1128 85),Z5058,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2100 121),Z6485,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),Z7509,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z570,Z4272,Z570,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5436,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2354 u38 38),Z6745,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3213,Z7784,Z3213,Z3213⟩⟩,⟨⟨Z755,Z4584,Z755,Z755⟩,⟨Z1508,(R Z5785 u56 56),Z1508,Z1508⟩,⟨(R u116 Z2582 116),Z7062,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),(R Z4852 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1853 108),Z6303,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2821,(R Z7369 u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z349 u69 69),(R Z4016 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1173,Z5100,Z1173,Z1173⟩,⟨Z2185,(R Z6523 u94 94),Z2185,Z2185⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7544 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z639,Z4348,Z639,Z639⟩,⟨(R u91 Z1381 91),Z5492,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2385 47),Z6784,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3270⟩,⟨⟨(R Z799 u8 8),Z4652,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1553,Z5972,Z1553,Z1553⟩,⟨Z2632,Z7089,Z2632,Z2632⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1019 116),(R Z4891 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1896 101),Z6354,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2856,(R Z7423 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4100,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1201,Z5156,Z1201,Z1201⟩,⟨(R u108 Z2263 108),(R Z6620 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),Z7657,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,Z4444,Z671,Z671⟩,⟨(R u27 Z1398 27),(R Z5604 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2438 47),(R Z6821 u104 104),(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3351⟩,⟨⟨Z819,(R Z4712 u56 56),Z819,Z819⟩,⟨(R u91 Z1592 91),(R Z6000 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2690 116),(R (R Z7127 u94 94) u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3579⟩⟩,⟨⟨⟨Z185,Z3839,Z185,Z185⟩,⟨(R u85 Z1077 85),Z4925,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6393,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u121 Z2935 121),Z7459,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4176 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1238,Z5276,Z1238,Z1238⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6668,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨Z3173,(R Z7703 u94 94),Z3173,Z3173⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4524,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1447,Z5709,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R Z6857 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3420⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4770 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1649,Z6114,Z1649,Z1649⟩,⟨(R u101 Z2732 101),Z7293,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z4811 u8 8),Z932,Z932⟩,⟨Z1799,(R Z6262 u104 104),Z1799,Z1799⟩,⟨Z2790,Z7340,Z2790,Z2790⟩⟩,⟨⟨(R Z321 u8 8),(R Z3894 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u70 Z1137 70),Z5063,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2112,(R Z6491 u128 128),Z2112,Z2112⟩,⟨(R u121 Z2973 121),(R (R Z7514 u94 94) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z582,Z4288,Z582,Z582⟩,⟨Z1307,Z5442,Z1307,Z1307⟩,⟨Z2365,Z6765,Z2365,Z2365⟩,⟨(R u47 Z3221 47),(R Z7796 u128 128),(R u47 Z3221 47),(R u47 Z3221 47)⟩⟩,⟨⟨(R Z772 u111 111),Z4600,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1512,(R Z5847 u56 56),Z1512,Z1512⟩,⟨Z2606,Z7070,Z2606,Z2606⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3755,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z990,(R Z4857 u8 8),Z990,Z990⟩,⟨(R u37 Z1880 37),Z6314,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2830 u56 56),(R (R Z7376 u104 104) u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u70 Z381 70),(R (R Z4036 u8 8) u56 56),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u85 Z1178 85),Z5117,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2205 108),(R (R Z6530 u94 94) u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7556 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z645,Z4380,Z645,Z645⟩,⟨(R u91 Z1385 91),(R Z5505 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 Z2392 47),Z6791,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3277⟩,⟨⟨Z805,Z4664,Z805,Z805⟩,⟨(R u27 Z1560 27),Z5976,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2675 116),(R Z7107 u94 94),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3547⟩⟩,⟨⟨⟨Z139,Z3814,Z139,Z139⟩,⟨Z1027,(R (R Z4899 u8 8) u56 56),Z1027,Z1027⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6365,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2889,Z7431,Z2889,Z2889⟩⟩,⟨⟨(R Z455 u74 74),Z4120,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1212,Z5208,Z1212,Z1212⟩,⟨(R u108 Z2267 108),(R Z6624 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3142 121),(R Z7664 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4464,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1402 27),Z5616,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2445 47),(R Z6828 u128 128),(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3357⟩,⟨⟨Z823,Z4728,Z823,Z823⟩,⟨Z1606,Z6018,Z1606,Z1606⟩,⟨(R u116 Z2694 116),Z7143,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3594⟩⟩,⟨⟨⟨Z191,Z3859,Z191,Z191⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4956,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1997 101),(R Z6449 u94 94),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2940 121),(R Z7466 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4192,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1244,Z5314,Z1244,Z1244⟩,⟨(R u101 Z2310 101),Z6702,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3180,(R (R Z7710 u94 94) u104 104),Z3180,Z3180⟩⟩,⟨⟨Z729,(R Z4540 u56 56),Z729,Z729⟩,⟨Z1470,(R Z5734 u56 56),Z1470,Z1470⟩,⟨Z2541,Z6871,Z2541,Z2541⟩,Z3437⟩,⟨⟨Z887,(R Z4776 u8 8),Z887,Z887⟩,⟨(R (R Z1656 u94 94) u128 128),Z6136,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u101 Z2740 101),(R Z7299 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R Z4826 u8 8),Z936,Z936⟩,⟨Z1815,Z6282,Z1815,Z1815⟩,⟨Z2800,(R (R Z7345 u94 94) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z326,(R Z3984 u8 8),Z326,Z326⟩,⟨Z1155,Z5077,Z1155,Z1155⟩,⟨(R u34 Z2134 34),(R (R Z6501 u94 94) u104 104),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2977 121),(R (R Z7521 u94 94) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4308,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1354 u74 74) u94 94),Z5457,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2371,(R Z6771 u104 104),Z2371,Z2371⟩,⟨Z3233,(R Z7815 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z777,Z4616,Z777,Z777⟩,⟨Z1517,(R Z5869 u56 56),Z1517,Z1517⟩,⟨(R Z2618 u52 52),Z7076,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3775,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,(R Z4862 u8 8),Z1001,Z1001⟩,⟨(R u37 Z1887 37),(R Z6320 u104 104),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2840,Z7399,Z2840,Z2840⟩⟩,⟨⟨(R u70 Z390 70),Z4052,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u85 Z1186 85),Z5138,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2252 108),Z6578,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7634 u94 94),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z654,Z4400,Z654,Z654⟩,⟨(R u91 Z1390 91),(R Z5568 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2401 47),Z6797,(R u47 Z2401 47),(R u47 Z2401 47)⟩,(R Z3288 u56 56)⟩,⟨⟨Z810,(R Z4680 u56 56),Z810,Z810⟩,⟨(R u27 Z1570 27),Z5984,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2680 116),Z7115,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3820,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u116 Z1031 116),Z4904,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1958,(R Z6370 u104 104),Z1958,Z1958⟩,⟨(R u57 Z2915 57),(R (R Z7436 u94 94) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z472 10),Z4140,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5215,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2272 108),(R (R Z6628 u104 104) u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3150 121),Z7676,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4480,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1422 91),Z5641,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2455,(R Z6836 u94 94),Z2455,Z2455⟩,Z3385⟩,⟨⟨Z828,(R Z4738 u8 8),Z828,Z828⟩,⟨Z1620,Z6022,Z1620,Z1620⟩,⟨(R u116 Z2698 116),(R Z7150 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3864,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1106,(R Z4987 u56 56),Z1106,Z1106⟩,⟨(R (R Z2033 u8 8) u38 38),Z6458,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2944 121),(R Z7478 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4228,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1249,Z5352,Z1249,Z1249⟩,⟨(R Z2325 u111 111),Z6732,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3201,(R (R Z7722 u94 94) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u47 Z734 47),Z4556,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R Z1496 u94 94),(R Z5748 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u34 Z2560 34),(R Z6882 u128 128),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3446⟩,⟨⟨Z896,(R Z4782 u8 8),Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6140 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2753,(R Z7306 u128 128),Z2753,Z2753⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z951 27),(R Z4836 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u34 Z1822 34),Z6295,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2804,(R (R Z7352 u94 94) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z335,(R Z4000 u8 8),Z335,Z335⟩,⟨Z1167,Z5091,Z1167,Z1167⟩,⟨(R u108 Z2155 108),(R Z6510 u94 94),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2981 121),Z7537,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4328,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1377 27),Z5467,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2378,(R Z6778 u128 128),Z2378,Z2378⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7841 u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z784,(R Z4636 u56 56),Z784,Z784⟩,⟨Z1521,Z5965,Z1521,Z1521⟩,⟨(R u116 Z2623 116),Z7083,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3786,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1013 u52 52),(R Z4869 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1891 101),Z6341,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2852,Z7405,Z2852,Z2852⟩⟩,⟨⟨(R Z404 u104 104),Z4080,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1190 85),(R Z5144 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2259 108),(R Z6600 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3106 57),(R Z7641 u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4424,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,Z5598,Z1394,Z1394⟩,⟨(R u47 Z2407 47),Z6804,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3321⟩,⟨⟨Z814,(R Z4696 u56 56),Z814,Z814⟩,⟨(R u91 Z1585 91),Z5993,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2686 116),(R (R Z7120 u94 94) u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3574⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,⟨Z1036,(R Z4917 u56 56),Z1036,Z1036⟩,⟨(R u37 Z1962 37),Z6378,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2930 121),(R (R Z7443 u94 94) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4164,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1233,Z5245,Z1233,Z1233⟩,⟨Z2276,Z6664,Z2276,Z2276⟩,⟨Z3166,(R Z7687 u128 128),Z3166,Z3166⟩⟩,⟨⟨(R u70 Z699 70),Z4504,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u91 Z1426 91),(R Z5659 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2493 57),Z6850,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3412⟩,⟨⟨(R u1 Z840 1),(R Z4754 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1626,(R Z6026 u128 128),Z1626,Z1626⟩,⟨(R u37 Z2708 37),(R Z7162 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3614⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3875,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u85 Z1122 85),Z5020,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u57 Z2067 57),Z6470,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),(R Z7501 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4248,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5420,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2348,(R Z6737 u94 94),Z2348,Z2348⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7770 u104 104),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u47 Z742 47),Z4568,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1504,Z5769,Z1504,Z1504⟩,⟨(R u116 Z2571 116),Z7056,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3456⟩,⟨⟨(R Z906 u2 2),(R Z4787 u8 8),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),Z6158,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,⟨Z2771,(R Z7312 u104 104),Z2771,Z2771⟩,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38836 ok38836)
